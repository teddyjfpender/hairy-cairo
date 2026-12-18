"""Claim every statement the checker's registry can certify, then check.

The producers (`hc-oracle cert`, `hc-hs compile --cert-v1`) claim statements by their own copy of
the registry table (docs/spec/04-certificates.md §4.2.1). When the checker's registry grows, their
certificates stay valid (a `partial` certificate may leave a certifiable statement uncertified),
but they no longer exercise the new entries. This script rewrites a producer's certificate to claim
the statements of the generic libfuncs in NEW_CLAIMS, adds the hint citations those claims need,
and runs `hc-check sierra-casm` on the result: a genuine program must be accepted with the new
claims. It is the test that the new registry entries reproduce upstream's code and references on
real programs.

Usage:
    python3 -I checker/test/claim_registry.py <hc-check> <hc-oracle> <corpus-dir> <scratch-dir>

Exit status 0 iff every program is accepted. Prints, per program, the newly claimed statements and
the checker's summary, then totals.
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

# Generic libfunc id -> the certificate's `impl` name (checker/HairyCairoChecker/SierraCasm/Glue.lean
# `Impl.certName`) and the lemma its hints cite (Registry.lean `Impl.lemmaName`).
PASSTHROUGH = (
    "upcast unwrap_non_zero bounded_int_wrap_non_zero u8_to_felt252 u16_to_felt252 u32_to_felt252 "
    "u64_to_felt252 u128_to_felt252 i8_to_felt252 i16_to_felt252 i32_to_felt252 i64_to_felt252 "
    "i128_to_felt252 bool_to_felt252 bytes31_to_felt252 contract_address_to_felt252 "
    "class_hash_to_felt252 storage_address_to_felt252 storage_address_from_base "
    "into_u96_guarantee qm31_from_m31 box_forward_snapshot nullable_forward_snapshot "
    "nullable_from_box squashed_felt252_dict_entries sha256_state_handle_init "
    "sha256_state_handle_digest sha512_state_handle_init sha512_state_handle_digest "
    "disable_ap_tracking enable_ap_tracking"
).split()
LEMMA = "HairyCairoSpec.Refine.{}"
NEW_CLAIMS: dict[str, tuple[str, str]] = {g: ("passthrough", "passthroughImpl_sound") for g in PASSTHROUGH}
NEW_CLAIMS.update({
    "revoke_ap_tracking": ("revoke_ap_tracking", "passthroughImpl_sound"),
    "snapshot_take": ("dup", "dupImpl_sound"),
    "get_available_gas": ("dup", "dupImpl_sound"),
    "u8_is_zero": ("felt252_is_zero", "felt252IsZeroImpl_sound"),
    "u16_is_zero": ("felt252_is_zero", "felt252IsZeroImpl_sound"),
    "u32_is_zero": ("felt252_is_zero", "felt252IsZeroImpl_sound"),
    "u64_is_zero": ("felt252_is_zero", "felt252IsZeroImpl_sound"),
    "u128_is_zero": ("felt252_is_zero", "felt252IsZeroImpl_sound"),
    "struct_construct": ("struct_construct", "structConstructImpl_sound"),
    "struct_deconstruct": ("struct_deconstruct", "structDeconstructImpl_sound"),
    "struct_snapshot_deconstruct": ("struct_deconstruct", "structDeconstructImpl_sound"),
    "alloc_local": ("alloc_local", "allocLocalImpl_sound"),
    "store_local": ("store_local", "storeLocalImpl_sound"),
    "finalize_locals": ("finalize_locals", "finalizeLocalsImpl_sound"),
    "redeposit_gas": ("redeposit_gas", "redepositGasImpl_sound"),
    "withdraw_gas": ("withdraw_gas", "withdrawGasImpl_sound"),
    "array_new": ("array_new", "arrayNewImpl_sound"),
    "array_append": ("array_append", "arrayAppendImpl_sound"),
    "felt252_div": ("felt252_div", "felt252DivImpl_sound"),
    **{f"u{n}_wide_mul": ("uint_wide_mul", "uintWideMulImpl_sound") for n in (8, 16, 32, 64)},
    **{f"bounded_int_{op}": ("felt252_binop", "felt252BinOpImpl_sound") for op in ("add", "sub", "mul")},
    **{f"u{n}_safe_divmod": ("uint_safe_divmod", "uintSafeDivmodImpl_sound") for n in (8, 16, 32, 64)},
})


def generic_of_statements(sierra: dict) -> list[str | None]:
    prog = sierra.get("sierra_program", sierra)
    generic = {d["id"]["id"]: d["long_id"]["generic_id"] for d in prog["libfunc_declarations"]}
    out: list[str | None] = []
    for st in prog["statements"]:
        inv = st.get("Invocation")
        out.append(generic[inv["libfunc_id"]["id"]] if inv else None)
    return out


def claim(cert: dict, sierra: dict, casm: dict) -> tuple[dict, dict[str, int]]:
    hinted = sorted(i["pc"] for i in casm["instructions"] if i.get("hints"))
    stmts = cert["statements"]
    code_size = cert["code_size"]
    counts: dict[str, int] = {}
    for idx, (st, g) in enumerate(zip(stmts, generic_of_statements(sierra))):
        if st["impl"] != "uncertified" or g not in NEW_CLAIMS:
            continue
        # The registry covers only the gas forms without a cost-table fetch: no code for
        # `redeposit_gas`, an ap change of 2 on both branches of `withdraw_gas`.
        aps = [b["ap_change"] for b in st["branches"]]
        if (g == "redeposit_gas" and aps != [0]) or (g == "withdraw_gas" and aps != [2, 2]):
            continue
        name, lemma = NEW_CLAIMS[g]
        st["impl"] = name
        end = stmts[idx + 1]["pc"] if idx + 1 < len(stmts) else code_size
        st["hints"] = [{"constrained_by": {"lemma": LEMMA.format(lemma)}, "pc": pc}
                       for pc in hinted if st["pc"] <= pc < end]
        counts[g] = counts.get(g, 0) + 1
    return cert, counts


def main() -> int:
    if len(sys.argv) != 5:
        print(__doc__, file=sys.stderr)
        return 2
    hc_check, hc_oracle, corpus, scratch = sys.argv[1:]
    scratch_dir = Path(scratch)
    scratch_dir.mkdir(parents=True, exist_ok=True)
    failures = 0
    totals: dict[str, int] = {}
    programs = sorted(p for p in Path(corpus).iterdir() if (p / "program.sierra.json").exists())
    for case in programs:
        sierra_path, casm_path = case / "program.sierra.json", case / "program.casm.json"
        oracle_cert = scratch_dir / f"{case.name}.oracle.json"
        subprocess.run([hc_oracle, "cert", str(sierra_path), "-o", str(oracle_cert)], check=True)
        cert, counts = claim(json.loads(oracle_cert.read_text()), json.loads(sierra_path.read_text()),
                             json.loads(casm_path.read_text()))
        claimed = scratch_dir / f"{case.name}.claimed.json"
        claimed.write_text(json.dumps(cert, sort_keys=True, separators=(",", ":")))
        # Gas amounts are upstream's metadata, an input of the checker (never the certificate's).
        meta = scratch_dir / f"{case.name}.gas-meta.json"
        subprocess.run([hc_oracle, "gas-meta", str(sierra_path), "-o", str(meta)], check=True)
        r = subprocess.run([hc_check, "sierra-casm", str(sierra_path), str(casm_path), str(claimed),
                            "--meta", str(meta)], capture_output=True, text=True)
        ok = r.returncode == 0
        failures += not ok
        for g, n in counts.items():
            totals[g] = totals.get(g, 0) + n
        msg = (r.stdout.strip() or r.stderr.strip()).splitlines()[-1] if (r.stdout or r.stderr) else ""
        print(f"{'ok ' if ok else 'BAD'} {case.name}: +{sum(counts.values())} claimed; {msg}")
    print(f"newly claimed statements by libfunc: {json.dumps(totals, sort_keys=True)}")
    print(f"{len(programs)} programs, {sum(totals.values())} newly claimed statements, "
          f"{failures} failure(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
