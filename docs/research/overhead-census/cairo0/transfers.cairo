// Cairo 0 counterpart of programs/transfers: 16 accounts, 200 checked transfers on a dict, squashed.
%builtins range_check
from starkware.cairo.common.dict import dict_read, dict_write
from starkware.cairo.common.default_dict import default_dict_new, default_dict_finalize
from starkware.cairo.common.dict_access import DictAccess
from starkware.cairo.common.math import assert_le, unsigned_div_rem

func transfer{range_check_ptr, dict_ptr: DictAccess*}(from_: felt, to: felt, amount: felt) {
    let (fb) = dict_read(from_);
    assert_le(amount, fb);
    dict_write(from_, fb - amount);
    let (tb) = dict_read(to);
    dict_write(to, tb + amount);
    return ();
}

func fund{dict_ptr: DictAccess*}(k: felt) {
    if (k == 16) {
        return ();
    }
    dict_write(k, 1000000);
    return fund(k + 1);
}

func run{range_check_ptr, dict_ptr: DictAccess*}(i: felt) {
    if (i == 200) {
        return ();
    }
    let (_, from_) = unsigned_div_rem(i, 16);
    let (_, to) = unsigned_div_rem(i * 7 + 3, 16);
    transfer(from_, to, i + 1);
    return run(i + 1);
}

func main{range_check_ptr}() {
    alloc_locals;
    let (local start) = default_dict_new(default_value=0);
    let dict_ptr = start;
    with dict_ptr {
        fund(0);
        run(0);
        let (b0) = dict_read(0);
        let (b5) = dict_read(5);
    }
    let (squashed_start, squashed_end) = default_dict_finalize(start, dict_ptr, 0);
    assert b0 + b5 = 1999849;
    return ();
}
