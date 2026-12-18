"""Compile and run one Cairo 0 file with runtime inputs on the Python cairo-lang VM; print JSON.

As bench/cairo0/c0_run.py (non-proof mode, layout starknet_with_keccak; steps = every instruction
of main including its ret; holes and builtin instances from get_execution_resources()), plus
runtime inputs: each `--input name=value` is visible to hints as `program_input['name']`, the way
cairo-run's --program_input file is. Inputs are opaque to the Cairo 0 compiler, as the modern
runner's arguments are to the modern compiler (ADR 0009 decision 3).

Output I/O (review 4, finding 3): every Cairo 0 main ends with `serialize_word(r)` so the value
can be compared, while the modern arm returns its value to the runner and its step count excludes
the runner's header and footer. So the program runs twice: as written (its outputs are the
`values`, its steps `steps_with_io`) and with each `serialize_word(x);` replaced by
`tempvar _io_free_k = x;` (its `steps`, holes and builtins are the reported cost). `--with-io`
reports the program as written instead.

Run with the isolated venv interpreter, e.g.
  $VENV/bin/python -I c0_run.py cairo0/fib_ap3.cairo --input n=1000
"""

import json
import os
import re
import sys
import tempfile

from starkware.cairo.lang.cairo_constants import DEFAULT_PRIME
from starkware.cairo.lang.compiler.cairo_compile import compile_cairo_files
from starkware.cairo.lang.instances import LAYOUTS
from starkware.cairo.lang.vm.cairo_runner import CairoRunner


IO_CALL = re.compile(r"serialize_word\(([^;]*)\);")


def io_free(src):
    """The source with each serialize_word(x); replaced by a tempvar of x (one step, no output)."""
    count = iter(range(1 << 30))
    out, n = IO_CALL.subn(lambda m: f"tempvar _io_free_{next(count)} = {m.group(1)};", src)
    if n == 0:
        raise SystemExit("c0_run.py: no serialize_word call to remove (use --with-io)")
    return out


def execute(path, inputs):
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
    return {
        "values": outputs,
        "steps": resources.n_steps,
        "memory_holes": resources.n_memory_holes,
        "builtins": builtins,
        "bytecode_len": len(program.data),
    }


def main(argv):
    path = argv[0]
    inputs = {}
    with_io = False
    rest = argv[1:]
    while rest:
        if rest[0] == "--with-io":
            with_io = True
            rest = rest[1:]
            continue
        if rest[0] != "--input" or len(rest) < 2:
            raise SystemExit("usage: c0_run.py <file.cairo> [--input name=value]... [--with-io]")
        name, value = rest[1].split("=", 1)
        inputs[name] = int(value)
        rest = rest[2:]
    written = execute(path, inputs)
    result = {"compiler": "cairo-lang 0.14.0.1 (Cairo 0)", "status": "success", "values": written["values"]}
    if with_io:
        result |= {k: written[k] for k in ("steps", "memory_holes", "builtins", "bytecode_len")} | {"output_io": "included"}
    else:
        with open(path) as f:
            src = io_free(f.read())
        # same directory, so relative imports and the compiler's search path are unchanged
        fd, tmp = tempfile.mkstemp(suffix=".cairo", dir=os.path.dirname(os.path.abspath(path)))
        try:
            with os.fdopen(fd, "w") as f:
                f.write(src)
            free = execute(tmp, inputs)
        finally:
            os.unlink(tmp)
        if free["values"]:
            raise SystemExit("c0_run.py: the output-free variant still writes output")
        result |= {k: free[k] for k in ("steps", "memory_holes", "builtins", "bytecode_len")}
        result |= {"output_io": "excluded", "steps_with_io": written["steps"]}
    print(json.dumps(result))


if __name__ == "__main__":
    main(sys.argv[1:])
