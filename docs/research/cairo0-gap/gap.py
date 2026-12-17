"""Join the Cairo 0 baseline suite with the per-class census of the same modern programs.

Usage: python3 -I gap.py <bench/cairo0/results.json> <bench-census.json> <shapes.json> > gap.json

Measured fields come straight from the inputs. Fields under "estimate" are arithmetic on measured
class totals with the removal fractions in ASSUMED_FRACTIONS; they are assumptions, not
measurements, and are labelled ESTIMATE wherever they are quoted.
"""

import json
import math
import sys

CLASSES = ["gas", "range_check", "panic", "copies_align", "frame", "u256_limbs", "array_box",
           "bounds_check", "enum_encoding", "bounded_int", "useful"]

# Mechanism -> (classes it acts on, low fraction, high fraction removed). ESTIMATES.
# loop_native acts only on the loop_recursion subclass of frame (call + ret per iteration).
ASSUMED_FRACTIONS = {
    "loop_native": (["frame.loop_recursion"], 1.0, 1.0),
    "global_layout": (["copies_align"], 0.25, 0.75),
    "fact_domain": (["range_check", "bounded_int", "bounds_check"], 0.25, 0.75),
    "panic_outlining": (["panic"], 0.0, 1.0),
    "limb_fusion": (["u256_limbs"], 0.0, 0.3),
}
SHAPES = {"fib": "fib_unroll8", "felt_loop": "felt_loop_unroll8"}


def rc(rec):
    return rec.get("builtins", {}).get("range_check_builtin", 0)


def main():
    results = json.load(open(sys.argv[1]))
    census = json.load(open(sys.argv[2]))["programs"]
    shapes = json.load(open(sys.argv[3]))
    out = {"schema": "hairy-cairo/cairo0-gap/v1", "assumed_fractions": ASSUMED_FRACTIONS,
           "rows": []}
    lo_r, hi_r, up_r, fk_r = [], [], [], []
    for row in results["rows"]:
        w = row["workload"]
        c0 = row["cairo0"][row["cairo0_best_variant"]]
        up, fk, upg = row["upstream"], row["fork"], row["upstream_gas"]
        cen = census[w]
        ng = cen["no_auto_gas"]
        assert ng["steps"] == up["steps"], (w, ng["steps"], up["steps"])
        assert cen["steps"] == upg["steps"], (w, cen["steps"], upg["steps"])
        by = ng["steps_by_class"]
        loop_rec = cen["steps_by_subclass"].get("frame", {}).get("loop_recursion", 0)
        assert cen["steps_by_class"]["frame"] == by["frame"], w
        pools = dict(by)
        pools["frame.loop_recursion"] = loop_rec
        removed = {}
        for mech, (cls, lo, hi) in ASSUMED_FRACTIONS.items():
            pool = sum(pools[c] for c in cls)
            removed[mech] = {"pool": pool, "low": round(pool * lo), "high": round(pool * hi)}
        proj_hi = up["steps"] - sum(r["low"] for r in removed.values())   # worst case
        proj_lo = up["steps"] - sum(r["high"] for r in removed.values())  # best case
        rec = {
            "workload": w,
            "cairo0_variant": row["cairo0_best_variant"],
            "cairo0": {"steps": c0["steps"], "range_checks": rc(c0), "holes": c0["memory_holes"],
                       "bytecode": c0["bytecode_len"], "builtins": c0["builtins"]},
            "upstream": {"steps": up["steps"], "range_checks": rc(up), "holes": up["memory_holes"],
                         "bytecode": up["bytecode_len"]},
            "fork": {"steps": fk["steps"], "range_checks": rc(fk), "holes": fk["memory_holes"],
                     "bytecode": fk["bytecode_len"]},
            "upstream_gas": {"steps": upg["steps"], "range_checks": rc(upg)},
            "gap_steps_upstream": up["steps"] - c0["steps"],
            "gap_steps_fork": fk["steps"] - c0["steps"],
            "ratio_upstream": round(up["steps"] / c0["steps"], 3),
            "ratio_fork": round(fk["steps"] / c0["steps"], 3),
            "upstream_no_gas_steps_by_class": by,
            "frame_loop_recursion": loop_rec,
            "gas_arm_extra_steps": upg["steps"] - up["steps"],
            "gas_arm_steps_by_class": cen["steps_by_class"],
            "gas_arm_holes_by_class": cen.get("holes_by_class", {}),
            "gas_arm_range_check_cells_by_class": cen.get("range_check_cells_by_class", {}),
            "estimate": {"note": "ESTIMATE: assumed fractions, not measured",
                         "removed": removed,
                         "projected_steps_best": proj_lo, "projected_steps_worst": proj_hi,
                         "projected_ratio_best": round(proj_lo / c0["steps"], 3),
                         "projected_ratio_worst": round(proj_hi / c0["steps"], 3)},
        }
        if w in SHAPES:
            s = shapes[SHAPES[w]]
            assert s["values"] == row["outputs"], (w, s["values"], row["outputs"])
            rec["target_shape"] = {"file": f"shapes/{SHAPES[w]}.cairo", "steps": s["steps"],
                                   "holes": s["memory_holes"], "bytecode": s["bytecode_len"],
                                   "ratio_vs_cairo0": round(s["steps"] / c0["steps"], 3)}
        out["rows"].append(rec)
        up_r.append(rec["ratio_upstream"]); fk_r.append(rec["ratio_fork"])
        lo_r.append(proj_lo / c0["steps"]); hi_r.append(proj_hi / c0["steps"])
    g = lambda xs: round(math.exp(sum(map(math.log, xs)) / len(xs)), 3)
    out["geomean"] = {"upstream": g(up_r), "fork": g(fk_r),
                      "projected_best_ESTIMATE": g(lo_r), "projected_worst_ESTIMATE": g(hi_r)}
    json.dump(out, sys.stdout, indent=1, sort_keys=True)
    print()


if __name__ == "__main__":
    main()
