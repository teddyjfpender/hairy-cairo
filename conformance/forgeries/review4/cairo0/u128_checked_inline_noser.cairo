// Review 4 variant: serialize_word(r) replaced by a tempvar, so main does no output I/O (the
// modern arm returns its value to the runner and pays no serialization). Otherwise unchanged.
// u128_checked as a jmp loop with the kernel inlined by hand (review 4): same checks and range
// checks as bench/o1/cairo0/u128_checked_loop.cairo, no call per iteration.
%builtins output range_check
from starkware.cairo.common.serialize import serialize_word

const SHIFT_64 = 2 ** 128 - 2 ** 64;

func run{range_check_ptr}(n: felt) -> felt {
    if (n == 0) {
        return 0;
    }
    tempvar range_check_ptr = range_check_ptr;
    tempvar acc = 0;
    tempvar i = 0;
    body:
    let range_check_ptr = [ap - 3];
    let acc = [ap - 2];
    let i = [ap - 1];
    tempvar m = 1000 * i;
    assert [range_check_ptr] = m + SHIFT_64;
    tempvar x = m + 5;
    assert [range_check_ptr + 1] = x + SHIFT_64;
    tempvar sq = x * x;
    assert [range_check_ptr + 2] = sq + SHIFT_64;
    tempvar t = sq + 7;
    assert [range_check_ptr + 3] = t + SHIFT_64;
    tempvar p = t * 1000003;
    assert [range_check_ptr + 4] = p;
    tempvar d2 = n - i - 1;
    tempvar range_check_ptr = range_check_ptr + 6;
    tempvar s = acc + p;
    assert [range_check_ptr - 1] = s;
    tempvar i2 = i + 1;
    jmp body if d2 != 0;
    return s;
}

func main{output_ptr: felt*, range_check_ptr}() {
    alloc_locals;
    local n;
    %{ ids.n = program_input['n'] %}
    let acc = run(n);
    tempvar keep = acc;
    return ();
}
