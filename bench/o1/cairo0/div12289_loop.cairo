// div12289 as a jmp loop (no call per iteration), the same 7 range checks per iteration as
// div12289_expert (u32 checks on m = 16777213 * i and x = m + 12345, the 3-cell divmod, the
// u32 checks on both sums). The loop carries x (x' = x + 16777213, so m = x - 12345) and the
// sums shifted by SHIFT_32 (s + SHIFT_32 < 2**128 <=> s < 2**32), so each sum's check reads the
// pushed cell itself. Added for review 3 finding 3 (the recursive variant was not the strongest).
%builtins output range_check
from starkware.cairo.common.serialize import serialize_word

const SHIFT_32 = 2 ** 128 - 2 ** 32;

func run{range_check_ptr}(n: felt) -> (felt, felt) {
    jmp start if [fp - 3] != 0;
    [ap] = [fp - 4], ap++;
    [ap] = 0, ap++;
    [ap] = 0, ap++;
    ret;
    start:
    [ap] = SHIFT_32, ap++;   // sq + SHIFT_32
    [ap] = SHIFT_32, ap++;   // sr + SHIFT_32
    [ap] = 12345, ap++;      // x
    [ap] = [fp - 3], ap++;   // trips left
    [ap] = [fp - 4], ap++;   // rc
    body:
    %{
        q, r = divmod(memory[ap - 3], 12289)
        memory[ap + 2] = q
        memory[ap + 3] = r
    %}
    [ap] = [ap - 3] + (SHIFT_32 - 12345), ap++;  // m + SHIFT_32
    [ap - 1] = [[ap - 2]];
    [ap] = [ap - 4] + SHIFT_32, ap++;            // x + SHIFT_32
    [ap - 1] = [[ap - 3] + 1];
    [ap] = [[ap - 3] + 2], ap++;                 // q, range checked
    [ap] = [[ap - 4] + 3], ap++;                 // r, range checked
    [ap] = [ap - 1] + (2 ** 128 - 12289), ap++;  // r < 12289
    [ap - 1] = [[ap - 6] + 4];
    [ap] = [ap - 3] * 12289, ap++;
    [ap - 9] = [ap - 1] + [ap - 3];              // x = 12289 q + r
    [ap] = [ap - 11] + [ap - 4], ap++;           // sq' + SHIFT_32
    [ap] = [ap - 11] + [ap - 4], ap++;           // sr' + SHIFT_32
    [ap] = [ap - 11] + 16777213, ap++;           // x'
    [ap] = [ap - 11] + (-1), ap++;               // trips left
    [ap] = [ap - 11] + 7, ap++;                  // rc
    [ap - 5] = [[ap - 12] + 5];                  // sq' < 2**32
    [ap - 4] = [[ap - 12] + 6];                  // sr' < 2**32
    jmp body if [ap - 2] != 0;
    [ap] = [ap - 1], ap++;
    [ap] = [ap - 6] + (-SHIFT_32), ap++;
    [ap] = [ap - 6] + (-SHIFT_32), ap++;
    ret;
}

func main{output_ptr: felt*, range_check_ptr}() {
    alloc_locals;
    local n;
    %{ ids.n = program_input['n'] %}
    let (sq, sr) = run(n);
    serialize_word(sq);
    serialize_word(sr);
    return ();
}
