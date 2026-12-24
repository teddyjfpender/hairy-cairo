"""Run a test script whole, or only some of its groups.

A script names its groups in a dict from the name to the function. Without `--only` all of them run, and that
is what the gate does. With `--only` the last line starts with PARTIAL and names the groups that did not run.
tools/lint_structure.py refuses a rule of the Makefile that uses `--only`, except for `make quick`.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from fnmatch import fnmatchcase
import os
from pathlib import Path
import shlex
import sys
import threading
import time
import traceback


def jobs(default: int = 2) -> int:
    """How many programs may run at the same time. `make` sets the variable."""
    return max(1, int(os.environ.get("HC_CHECK_JOBS", default)))


class Selection:
    """The groups that this run has to do."""

    def __init__(self, parser: argparse.ArgumentParser, groups: list[str], areas: dict[str, list[str]] | None = None):
        self.parser, self.groups, self.areas = parser, list(groups), areas or {}
        self.chosen = self.groups
        self.partial = False
        # A short form such as `--onl` would get past the lint.
        parser.allow_abbrev = False
        for area, patterns in self.areas.items():
            for pattern in patterns:
                if not self.matching(pattern):
                    raise ValueError(f"the area {area} names no group with {pattern}")
        parser.add_argument("--only", action="append", metavar="GROUP",
                            help="run only these groups, for work on one part. Commas and * are allowed. The gate runs all")
        parser.add_argument("--list", action=self.listing(), nargs=0, help="list the groups and stop")

    def matching(self, pattern: str) -> list[str]:
        return [group for group in self.groups if fnmatchcase(group, pattern)]

    def listing(self):
        selection = self

        class List(argparse.Action):
            def __call__(self, parser, *_):
                print("\n".join(selection.groups))
                for area, patterns in selection.areas.items():
                    print(f"{area} = {' '.join(patterns)}")
                parser.exit()
        return List

    def read(self, only: list[str] | None) -> None:
        """Take the value of `--only`. A name without a group is an error, so that a typo runs nothing by accident."""
        if only is None:
            return
        self.partial, chosen = True, set()
        for name in ",".join(only).split(","):
            patterns = self.areas.get(name, [name])
            found = [group for pattern in patterns for group in self.matching(pattern)]
            if not found:
                self.parser.error(f"no group {name!r}. The groups are: {', '.join([*self.groups, *self.areas])}")
            chosen.update(found)
        self.chosen = [group for group in self.groups if group in chosen]

    def __contains__(self, group: str) -> bool:
        if group not in self.groups:
            raise ValueError(f"unknown group {group}")
        return group in self.chosen

    def summary(self, text: str) -> None:
        """The last line. Only a whole run may print `text`."""
        if not self.partial:
            print(text)
            return
        left = [group for group in self.groups if group not in self.chosen]
        print(f"PARTIAL, not a result of {Path(sys.argv[0]).name}: {len(self.chosen)} of {len(self.groups)} groups passed: "
              f"{', '.join(self.chosen)}. Not run: {', '.join(left) or 'none, but only a run without --only counts'}.")


class Pool:
    """Run tasks at the same time. A task can add others. Every failure is printed, with the name of its group."""

    def __init__(self, workers: int | None = None):
        self.workers = workers or jobs()
        self.executor = ThreadPoolExecutor(max_workers=self.workers)
        self.lock, self.futures, self.times, self.counts = threading.Lock(), {}, {}, Counter()

    def count(self, **amounts: int) -> None:
        """Add to the numbers of the summary."""
        with self.lock:
            self.counts.update(amounts)

    def map(self, action, items) -> list:
        """The results of `action` for all items, in order. The calling task works too and free workers help it, so a
        task can use this without blocking the pool. After a failure no new item starts, and the failure is raised."""
        items = list(items)
        results, errors, changed = [None] * len(items), [], threading.Condition()
        left, running = iter(enumerate(items)), 0

        def work() -> None:
            nonlocal running
            while True:
                with changed:
                    n, item = (None, None) if errors else next(left, (None, None))
                    if n is None:
                        return
                    running += 1
                try:
                    results[n] = action(item)
                except BaseException as error:  # noqa: BLE001  The calling task raises it.
                    errors.append(error)
                with changed:
                    running -= 1
                    changed.notify_all()

        for _ in range(min(self.workers, len(items)) - 1):
            self.executor.submit(work)
        work()
        with changed:
            changed.wait_for(lambda: running == 0)
        if errors:
            raise errors[0]
        return results

    def submit(self, group: str, action, *args, **options) -> None:
        with self.lock:
            self.futures[self.executor.submit(self.timed, group, action, args, options)] = group

    def timed(self, group, action, args, options):
        start = time.monotonic()
        try:
            return action(*args, **options)
        finally:
            with self.lock:
                self.times[group] = self.times.get(group, 0) + time.monotonic() - start

    def finish(self) -> None:
        """Wait for all tasks. Then raise if one failed."""
        waiting = True
        try:
            while waiting:
                with self.lock:
                    waiting = [future for future in self.futures if not future.done()]
                wait(waiting, return_when=FIRST_COMPLETED)
        except BaseException:
            self.executor.shutdown(cancel_futures=True)
            raise
        self.executor.shutdown()
        failed = [(future, group) for future, group in self.futures.items() if future.exception()]
        for future, group in failed:
            print(f"--- {group}", file=sys.stderr)
            traceback.print_exception(future.exception(), limit=-3)
        if failed:
            names = list(dict.fromkeys(group for _, group in failed))
            words = [word for before, word in zip(["", *sys.argv], sys.argv) if "--only" not in (word, before)]
            words = [word for word in words if not word.startswith("--only=")]
            raise SystemExit(f"{len(failed)} of {len(self.futures)} tasks failed, in {', '.join(names)}. Repeat only these with\n"
                             f"  python3 -I {shlex.join(words)} --only {','.join(names)}")

    def slowest(self, count: int = 5) -> str:
        """The time of each group, added up over the workers."""
        rows = sorted(self.times.items(), key=lambda row: -row[1])[:count]
        return ", ".join(f"{name} {seconds:.0f} s" for name, seconds in rows)
