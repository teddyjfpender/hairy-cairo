"""Local content-addressed cache, checkpoints and opt-in scheduling hints."""

import hashlib
import json
import os
import re
import sqlite3
import tempfile
import time
import zlib
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def encoded(obj):
    return json.dumps(
        obj, sort_keys=True, separators=(",", ":"), allow_nan=False
    ).encode()


def digest(obj):
    return hashlib.sha256(obj if isinstance(obj, bytes) else encoded(obj)).hexdigest()


def atomic(path, obj):
    data = (
        obj
        if isinstance(obj, bytes)
        else json.dumps(obj, indent=2, allow_nan=False).encode() + b"\n"
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        try:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
            os.replace(f.name, path)
        finally:
            Path(f.name).unlink(missing_ok=True)


class Store:
    """One transaction per immutable entry. A partial writer never becomes a hit."""

    def __init__(self, folder, limit=None):
        require(limit is None or limit >= 0, "negative cache limit")
        self.limit = limit
        folder.mkdir(mode=0o700, parents=True, exist_ok=True)
        self.path = folder / "campaign.sqlite3"
        self.db = sqlite3.connect(self.path, timeout=30)
        self.db.execute("pragma journal_mode=WAL")
        self.db.execute(
            "create table if not exists records(kind text,k text,sha text,content blob,created integer,primary key(kind,k))"
        )
        self.hits = {}
        self.misses = {}
        if limit is not None:
            with self.db:
                self._trim(limit)

    def put(self, kind, key, data):
        with self.db:
            self.db.execute(
                "insert or replace into records values(?,?,?,?,?)",
                (
                    kind,
                    digest(key),
                    digest(data),
                    zlib.compress(encoded(data)),
                    time.time_ns(),
                ),
            )

            if self.limit is not None and kind != "hint":
                self._trim(self.limit)

    def get(self, kind, key):
        row = self.db.execute(
            "select sha,content from records where kind=? and k=?", (kind, digest(key))
        ).fetchone()
        if row:
            try:
                data = json.loads(zlib.decompress(row[1]))
                if digest(data) == row[0]:
                    self.hits[kind] = self.hits.get(kind, 0) + 1
                    return data
            except (ValueError, zlib.error):
                pass
        self.misses[kind] = self.misses.get(kind, 0) + 1
        return None

    def stats(self):
        return {
            k: {"records": n, "compressed_bytes": b}
            for k, n, b in self.db.execute(
                "select kind,count(*),sum(length(content)) from records group by kind"
            )
        }

    def _trim(self, limit):
        total = self.db.execute(
            "select coalesce(sum(length(content)),0) from records where kind!='hint'"
        ).fetchone()[0]
        if total <= limit:
            return
        for row, n in self.db.execute(
            "select rowid,length(content) from records where kind!='hint' order by created,rowid"
        ).fetchall():
            if total <= limit:
                break
            self.db.execute("delete from records where rowid=?", (row,))
            total -= n

    def clean(self, limit):
        require(limit >= 0, "negative cleanup budget")
        with self.db:
            self._trim(limit)
        self.db.execute("vacuum")

    def hints(self):
        out = []
        for sha, data in self.db.execute(
            "select sha,content from records where kind='hint' order by k"
        ):
            try:
                obj = json.loads(zlib.decompress(data))
                if digest(obj) == sha:
                    out.append(obj)
            except (ValueError, zlib.error):
                pass
        return out

    def share(self):
        # Explicit allowlist. No names, paths, inputs, code, patch digests or exact costs.
        return [public(h) for h in self.hints()]

    def learn(self, record):
        public(record)
        self.put("hint", record, record)

    def import_hints(self, records):
        # Preserve repeated observations within one export. Re-import is idempotent.
        counts = {}
        for h in [public(r) for r in records]:
            key = digest(h)
            counts[key] = counts.get(key, 0) + 1
            self.put("hint", ["import-v1", key, counts[key]], h)

    def clear_hints(self):
        with self.db:
            self.db.execute("delete from records where kind='hint'")


def public(h):
    result = {k: h[k] for k in ["rule", "shape", "version", "result"]}
    require(
        all(
            isinstance(x, str) and re.fullmatch(r"[a-zA-Z0-9_.:-]{1,100}", x)
            for x in result.values()
        ),
        "invalid hint",
    )
    require(
        result["result"] in ("won", "smaller", "lost", "rejected"), "invalid outcome"
    )
    if "features" in h:
        require(re.fullmatch(r"[0-4][01]{4}", h["features"]), "invalid feature buckets")
        result["features"] = h["features"]
    return result


def features(change, body):
    """Coarse operation categories. Never retain identifiers, literals or spans."""
    return str(min(len(change["parts"]).bit_length(), 4)) + "".join(
        str(int(bool(re.search(pattern, body))))
        for pattern in (
            r"(?<!&)&(?!&)|(?<![|])[|](?![|])|\^",
            r"[/%]",
            r"\.(?:read|write|get|set)\(",
            r"\b(?:while|loop|for)\b",
        )
    )


def prioritize(plan, hints, version):
    # Transfer a ranking prior only. Even strongly negative hints never prune a site.
    scores = {}
    profiles = {}
    for h in hints:
        if h["version"] != version:
            continue
        pair = h["rule"], h["shape"]
        if "features" in h:
            profiles.setdefault(pair, []).append(h)
        n, w = scores.get(pair, (0, 0))
        scores[pair] = (
            n + 1,
            w + {"won": 2, "smaller": 0.25, "lost": -1, "rejected": -1}[h["result"]],
        )

    def rank(c):
        n, w = scores.get((c["rule"], c["shape"]), (0, 0))
        prior = w / (n + 2)
        profile = c.get("features")
        if not profile:
            return -prior
        local = 0
        mass = 0
        for h in profiles.get((c["rule"], c["shape"]), []):
            # A close match gets more influence, with shrinkage toward the
            # original rule prior when only dissimilar observations exist.
            other = h["features"]
            distance = abs(int(profile[0]) - int(other[0])) + sum(
                a != b for a, b in zip(profile[1:], other[1:], strict=True)
            )
            weight = 2.0 ** (-distance)
            mass += weight
            local += (
                weight
                * {"won": 2, "smaller": 0.25, "lost": -1, "rejected": -1}[h["result"]]
            )
        return -(2 * prior + local) / (2 + mass)

    return sorted(plan, key=rank)


def frontier(rows):
    axes = ("weighted", "worst", "words", "bytes", "felts")

    def point(r):
        return tuple(r[k] for k in axes)

    def dominates(x, y):
        return all(a <= b for a, b in zip(point(x), point(y))) and point(x) != point(y)

    kept = []
    for r in sorted(rows, key=lambda r: (point(r), len(r["edits"]), r["sha"])):
        if not any(
            dominates(k, r) or (k["sha"] == r["sha"] and point(k) == point(r))
            for k in kept
        ):
            kept.append(r)
    return kept


def choices(rows):
    if not rows:
        return {}
    axes = ("weighted", "worst", "words", "bytes", "felts")

    def bounds(k):
        values = [r[k] for r in rows]
        return min(values), max(values) - min(values)

    spans = {k: bounds(k) for k in axes}

    def balanced(r):
        return sum((r[k] - lo) / (width or 1) for k, (lo, width) in spans.items())

    return {
        name: min(
            rows, key=lambda r: (fn(r), r["weighted"], r["worst"], r["words"], r["sha"])
        )["sha"]
        for name, fn in (
            ("fastest", lambda r: r["weighted"]),
            ("compact", lambda r: r["words"]),
            ("balanced", balanced),
        )
    }
