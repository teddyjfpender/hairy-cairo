"""Compile and run one Cairo 0 file with runtime inputs on the Python cairo-lang VM; print JSON.

As bench/cairo0/c0_run.py (non-proof mode, layout starknet_with_keccak; steps = every instruction
of main including its ret; holes and builtin instances from get_execution_resources()), plus
runtime inputs: each `--input name=value` is visible to hints as `program_input['name']`, the way
cairo-run's --program_input file is. Inputs are opaque to the Cairo 0 compiler, as the modern
runner's arguments are to the modern compiler (ADR 0009 decision 3).

Run with the isolated venv interpreter, e.g.
  $VENV/bin/python -I c0_run.py cairo0/fib_ap3.cairo --input n=1000
"""

import json
import sys

from starkware.cairo.lang.cairo_constants import DEFAULT_PRIME
from starkware.cairo.lang.compiler.cairo_compile import compile_cairo_files
from starkware.cairo.lang.instances import LAYOUTS
from starkware.cairo.lang.vm.cairo_runner import CairoRunner


def main(argv):
    path = argv[0]
    inputs = {}
    rest = argv[1:]
    while rest:
        if rest[0] != "--input" or len(rest) < 2:
            raise SystemExit("usage: c0_run.py <file.cairo> [--input name=value]...")
        name, value = rest[1].split("=", 1)
        inputs[name] = int(value)
        rest = rest[2:]
    program = compile_cairo_files([path], prime=DEFAULT_PRIME, debug_info=True)
    runner = CairoRunner(program=program, layout=LAYOUTS["starknet_with_keccak"], proof_mode=False)
    runner.initialize_segments()
    end = runner.initialize_main_entrypoint()
    runner.initialize_zero_segment()
    runner.initialize_vm(hint_locals={"program_input": inputs})
    runner.run_until_pc(end)
    runner.end_run()
    runner.read_return_values()
    resources = runner.get_execution_resources()
    outputs = []
    if "output_builtin" in runner.builtin_runners:
        out = runner.builtin_runners["output_builtin"]
        _, size = out.get_used_cells_and_allocated_size(runner)
        outputs = [str(runner.vm_memory[out.base + i] % DEFAULT_PRIME) for i in range(size)]
    builtins = {
        name: count
        for name, count in resources.builtin_instance_counter.items()
        if count > 0 and name != "output_builtin"
    }
    print(
        json.dumps(
            {
                "compiler": "cairo-lang 0.14.0.1 (Cairo 0)",
                "status": "success",
                "values": outputs,
                "steps": resources.n_steps,
                "memory_holes": resources.n_memory_holes,
                "builtins": builtins,
                "bytecode_len": len(program.data),
            }
        )
    )


if __name__ == "__main__":
    main(sys.argv[1:])
