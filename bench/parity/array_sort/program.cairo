// bench/cairo0/modern/array_sort.cairo with its constant as a run-time input (REQ-EFF-3):
// fill an Array<u32> with v_i = i * (n - i) for i in [0, n), sum it (checked u32 adds),
// bubble-sort it (one pass rebuilds the array; repeat until no swap), and return
// (sum, sorted[0], sorted[n - 1], felt checksum sum((i + 1) * sorted[i])).
fn one_pass(values: Span<u32>) -> (Array<u32>, bool) {
    let mut out: Array<u32> = array![];
    let mut swapped = false;
    let mut carry = *values[0];
    for next in values.slice(1, values.len() - 1) {
        let next = *next;
        if carry > next {
            out.append(next);
            swapped = true;
        } else {
            out.append(carry);
            carry = next;
        }
    }
    out.append(carry);
    (out, swapped)
}

fn main(n: u32) -> (u32, u32, u32, felt252) {
    let mut values: Array<u32> = array![];
    for i in 0..n {
        values.append(i * (n - i));
    }
    let mut sum: u32 = 0;
    for v in values.span() {
        sum += *v;
    }
    loop {
        let (next, swapped) = one_pass(values.span());
        values = next;
        if !swapped {
            break;
        }
    }
    let mut check: felt252 = 0;
    let mut i: felt252 = 1;
    for v in values.span() {
        check += i * (*v).into();
        i += 1;
    }
    (sum, *values[0], *values[n - 1], check)
}
