// Review 4 variant: serialize_word(r) replaced by a tempvar, so main does no output I/O (the
// modern arm returns its value to the runner and pays no serialization). Otherwise unchanged.
// x <- (65537 * x + 23) mod 12289, n times from 17, as a jmp loop (no call per iteration).
%builtins output range_check
from starkware.cairo.common.serialize import serialize_word

func run{range_check_ptr}(x: felt, n: felt) -> felt {
    jmp start if [fp - 3] != 0;
    [ap] = [fp - 5], ap++;
    [ap] = [fp - 4], ap++;
    ret;
    start:
    [ap] = [fp - 4], ap++;  // x
    [ap] = [fp - 3], ap++;  // n
    [ap] = [fp - 5], ap++;  // rc
    body:
    %{
        q, r = divmod(memory[ap - 3] * 65537 + 23, 12289)
        memory[ap] = q
        memory[ap + 5] = r
    %}
    [ap] = [[ap - 1] + 2], ap++;              // q, range checked
    [ap] = [ap - 4] * 65537, ap++;            // t = 65537 x
    [ap] = [ap - 2] * 12289, ap++;            // 12289 q
    [ap] = [ap + 2] + (2 ** 128 - 12289), ap++;  // r + 2^128 - 12289
    [ap - 1] = [[ap - 5] + 1];                // range checked: r < 12289
    [ap] = [ap + 1] + (-23), ap++;            // r - 23
    [ap] = [[ap - 6]], ap++;                  // r, range checked
    [ap - 5] = [ap - 4] + [ap - 2];           // 65537 x = 12289 q + r - 23
    [ap] = [ap - 8] + (-1), ap++;             // n - 1
    [ap] = [ap - 8] + 3, ap++;                // rc + 3
    jmp body if [ap - 2] != 0;
    [ap] = [ap - 1], ap++;  // rc
    [ap] = [ap - 4], ap++;  // x
    ret;
}

func main{output_ptr: felt*, range_check_ptr}() {
    alloc_locals;
    local n;
    %{ ids.n = program_input['n'] %}
    let x = run(17, n);
    tempvar keep = x;
    return ();
}
