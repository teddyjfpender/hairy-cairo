// Balance transfers through a default dict: 8 accounts start at 100; 64 transfers
// (8 rounds x 8 accounts): from = k, to = 7 - k, amount = 10 * round + k + 1, applied only
// if the sender can afford it. Output (total, checksum sum((k + 1) * balance[k]), applied).
// The dict is squashed and finalized (default_dict_finalize), the Cairo 0 counterpart of the
// squash a Felt252Dict performs when destructed. One range-check cell guards the u128 add.
%builtins output range_check
from starkware.cairo.common.default_dict import default_dict_new, default_dict_finalize
from starkware.cairo.common.dict import dict_read, dict_write
from starkware.cairo.common.dict_access import DictAccess
from starkware.cairo.common.serialize import serialize_word

// 1 if a > b else 0, for a, b < 2**128.
func is_gt{range_check_ptr}(a: felt, b: felt) -> felt {
    alloc_locals;
    local res;
    %{ ids.res = 1 if ids.a > ids.b else 0 %}
    if (res == 0) {
        assert [range_check_ptr] = b - a;
        let range_check_ptr = range_check_ptr + 1;
        return 0;
    }
    assert [range_check_ptr] = a - b - 1;
    let range_check_ptr = range_check_ptr + 1;
    return 1;
}

func transfer{range_check_ptr, dict_ptr: DictAccess*}(from_: felt, to: felt, amount: felt) -> felt {
    alloc_locals;
    let (local from_balance) = dict_read(key=from_);
    let gt = is_gt(amount, from_balance);
    if (gt != 0) {
        return 0;
    }
    dict_write(key=from_, new_value=from_balance - amount);
    let (to_balance) = dict_read(key=to);
    local new_to = to_balance + amount;
    assert [range_check_ptr] = new_to;
    let range_check_ptr = range_check_ptr + 1;
    dict_write(key=to, new_value=new_to);
    return 1;
}

func init{dict_ptr: DictAccess*}(k: felt) {
    if (k == 8) {
        return ();
    }
    dict_write(key=k, new_value=100);
    return init(k + 1);
}

func accounts{range_check_ptr, dict_ptr: DictAccess*}(round: felt, k: felt, applied: felt) -> felt {
    if (k == 8) {
        return applied;
    }
    let ok = transfer(k, 7 - k, 10 * round + k + 1);
    return accounts(round, k + 1, applied + ok);
}

func rounds{range_check_ptr, dict_ptr: DictAccess*}(round: felt, applied: felt) -> felt {
    if (round == 8) {
        return applied;
    }
    let applied2 = accounts(round, 0, applied);
    return rounds(round + 1, applied2);
}

func totals{dict_ptr: DictAccess*}(k: felt, total: felt, check: felt) -> (felt, felt) {
    if (k == 8) {
        return (total, check);
    }
    let (b) = dict_read(key=k);
    return totals(k + 1, total + b, check + (k + 1) * b);
}

func main{output_ptr: felt*, range_check_ptr}() {
    alloc_locals;
    let (local start: DictAccess*) = default_dict_new(default_value=0);
    let dict_ptr = start;
    init{dict_ptr=dict_ptr}(0);
    let applied = rounds{dict_ptr=dict_ptr}(0, 0);
    local applied_saved = applied;
    let (total, check) = totals{dict_ptr=dict_ptr}(0, 0, 0);
    local total_saved = total;
    local check_saved = check;
    default_dict_finalize(dict_accesses_start=start, dict_accesses_end=dict_ptr, default_value=0);
    serialize_word(total_saved);
    serialize_word(check_saved);
    serialize_word(applied_saved);
    return ();
}
