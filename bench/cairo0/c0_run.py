"""Compile and run one Cairo 0 file with the Python cairo-lang VM; print resources as JSON.

Run with the isolated venv interpreter (see README), e.g.
  $VENV/bin/python -I c0_run.py cairo0/fib.cairo

Mirrors starkware/cairo/lang/vm/cairo_run.py (non-proof mode, layout starknet_with_keccak):
steps = vm.current_step (every instruction of main, including its final ret), memory holes and
builtin instances from CairoRunner.get_execution_resources(). Outputs are read from the output
builtin segment as integers in [0, P).
"""

import json
import sys

from starkware.cairo.lang.cairo_constants import DEFAULT_PRIME
from starkware.cairo.lang.compiler.cairo_compile import compile_cairo_files
from starkware.cairo.lang.instances import LAYOUTS
from starkware.cairo.lang.vm.cairo_runner import CairoRunner


def main(path):
    program = compile_cairo_files(
        [path], prime=DEFAULT_PRIME, debug_info=True
    )
    runner = CairoRunner(program=program, layout=LAYOUTS["starknet_with_keccak"], proof_mode=False)
    runner.initialize_segments()
    end = runner.initialize_main_entrypoint()
    runner.initialize_zero_segment()
    runner.initialize_vm(hint_locals={})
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
    main(sys.argv[1])
