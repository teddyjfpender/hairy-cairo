"""Verify the OpenZeppelin Cairo Falcon-512 SHAKE public benchmark vectors.

The account uses its own felt packing and a transformed public key. Its
submission-algorithm message format is distinct from FN-DSA. This reference
has no compiler, VM, source-tree or third-party package dependencies.
"""
from __future__ import annotations

from functools import cache
from hashlib import shake_256
import re
from struct import iter_unpack

_P = (1 << 251) + 17 * (1 << 192) + 1
_Q = 12289
_N = 512
_BOUND = 34_034_726
_HALF = (1 << 128) - 1
_INV_TWO = (_Q + 1) // 2
_HEX = re.compile(r"0[xX][0-9a-fA-F]{1,64}")
_BIT_REVERSED = tuple(int(f"{i:09b}"[::-1], 2) for i in range(_N))


def _felts(words: list[str], length: int, label: str) -> list[int]:
    if type(words) is not list or len(words) != length:
        raise ValueError(f"{label} must contain exactly {length} felts")
    values = []
    for i, word in enumerate(words):
        if type(word) is not str or not _HEX.fullmatch(word):
            raise ValueError(f"invalid {label} hex word at index {i}")
        value = int(word, 16)
        if value >= _P:
            raise ValueError(f"{label} word {i} is outside the Stark field")
        values.append(value)
    return values


def _decode(words: list[int]) -> list[int]:
    """Each u128 limb encodes nine base-q digits, least significant first."""
    if len(words) != 29:
        raise ValueError("expected 29 packed polynomial words")
    coefficients = []

    def limb(value: int, count: int) -> None:
        if not 0 <= value < _Q ** count:
            raise ValueError("noncanonical base-q limb")
        for _ in range(count):
            value, digit = divmod(value, _Q)
            coefficients.append(digit)

    for word in words[:-1]:
        limb(word & _HALF, 9)
        limb(word >> 128, 9)
    # Checking the full word also rejects nonzero padding in the high half.
    limb(words[-1], 8)
    return coefficients


def _point(message: int, salts: list[int]) -> tuple[list[int], int]:
    if len(salts) != 2 or any(not 0 <= limb < 1 << 160 for limb in salts):
        raise ValueError("salt limbs must fit in 20 bytes each")
    salt = b"".join(limb.to_bytes(20, "little") for limb in salts)
    stream = shake_256(salt + message.to_bytes(32, "little"))
    point = []
    offset = 0
    size = 9 * 136
    # hashlib returns the requested prefix on each digest call. Continue
    # after the previous prefix if rejection sampling needs another block.
    while True:
        for (word,) in iter_unpack(">H", stream.digest(size)[offset:]):
            offset += 2
            if word < 5 * _Q:
                point.append(word % _Q)
                if len(point) == _N:
                    return point, offset
        size += 136


@cache
def _layers() -> tuple[tuple[tuple[int, int], ...], ...]:
    """Fixed nine-stage Falcon layout, using the smaller square root first."""
    smaller = {x * x % _Q: x for x in range(1, (_Q + 1) // 2)}
    previous = (_Q - 1,)
    layers = []
    for _ in range(9):
        roots = tuple(smaller[value] for value in previous)
        layers.append(tuple((r, pow(r, -1, _Q)) for r in roots))
        previous = tuple(y for r in roots for y in (r, _Q - r))
    return tuple(layers)


def _transform(values: list[int], *, inverse: bool = False) -> list[int]:
    """Standard radix-two butterflies for the preset's negacyclic NTT."""
    if len(values) != _N:
        raise ValueError("expected 512 coefficients")
    work = values if inverse else [values[i] for i in _BIT_REVERSED]
    layers = _layers()
    for layer in (reversed(layers) if inverse else layers):
        half = len(layer)
        out = [0] * _N
        for start in range(0, _N, 2 * half):
            for j, (root, reciprocal) in enumerate(layer):
                left = start + j
                right = left + half
                pair = start + 2 * j
                if inverse:
                    a, b = work[pair], work[pair + 1]
                    out[left] = (a + b) * _INV_TWO % _Q
                    out[right] = (a - b) * reciprocal * _INV_TWO % _Q
                else:
                    a, b = work[left], work[right] * root
                    out[pair] = (a + b) % _Q
                    out[pair + 1] = (a - b) % _Q
        work = out
    return [work[i] for i in _BIT_REVERSED] if inverse else work


def _square(residue: int) -> int:
    centered = (residue + _Q // 2) % _Q - _Q // 2
    return centered * centered


def diagnostics(message: int, key: list[str], signature: list[str], direct: bool) -> dict:
    """Report acceptance, sampling length and norm, or a malformed-input reason."""
    try:
        if type(message) is not int or not 0 <= message < _P:
            raise ValueError("message must be a Stark field element")
        if type(direct) is not bool:
            raise ValueError("direct must be a boolean")
        public_key = _decode(_felts(key, 29, "public key"))
        if not any(public_key):
            raise ValueError("account initialization forbids a zero public key")
        sig = _felts(signature, 31 if direct else 60, "signature")
        signed = _decode(sig[:29])
        hint = None if direct else _decode(sig[31:])
        point, consumed = _point(message, sig[29:31])
        transformed = [
            a * b % _Q for a, b in zip(_transform(signed), public_key, strict=True)
        ]
        if hint is None:
            product = _transform(transformed, inverse=True)
        elif _transform(hint) == transformed:
            product = hint
        else:
            raise ValueError("product hint disagrees with the public key and signature")
    except ValueError as error:
        return {"valid": False, "reason": str(error)}

    signed_squared = sum(map(_square, signed))
    residual_squared = sum(_square(x - y) for x, y in zip(point, product, strict=True))
    norm = signed_squared + residual_squared
    return {
        "valid": norm <= _BOUND,
        "mode": "direct" if direct else "hint",
        "shake_bytes_consumed": consumed,
        "signature_squared": signed_squared,
        "residual_squared": residual_squared,
        "norm_squared": norm,
        "norm_bound": _BOUND,
    }


def verify(message: int, key: list[str], signature: list[str], direct: bool) -> bool:
    """Accept exactly 31 signature felts for direct mode or 60 for hint mode."""
    return diagnostics(message, key, signature, direct)["valid"]


def check_vector(message: int, key: list[str], signature: list[str]) -> dict:
    """Check both presets and the negative controls from one full public fixture."""
    results = {}
    for mode, direct in (("hint", False), ("direct", True)):
        sig = signature[:31] if direct else signature
        report = diagnostics(message, key, sig, direct)
        if not report["valid"]:
            raise ValueError(f"{mode} fixture rejected ({report})")
        controls = {
            "different-message": (message + 1, sig),
            "short": (message, sig[:-1]),
            "long": (message, [*sig, "0x0"]),
            "oversized-salt": (message, [*sig[:29], hex(1 << 160), *sig[30:]]),
        }
        if not direct:
            controls["changed-hint"] = (message, [*sig[:-1], hex(int(sig[-1], 16) ^ 1)])
        for case, (msg, data) in controls.items():
            if verify(msg, key, data, direct):
                raise ValueError(f"{mode} accepted the {case} control")
        results[mode] = report | {"rejected": list(controls)}
    if results["hint"]["norm_squared"] != results["direct"]["norm_squared"]:
        raise ValueError("different norms for the same public fixture")
    return results
