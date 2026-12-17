// Bubble sort of 96 pseudo-random u32 values: array reads, writes (by rebuilding) and comparisons.
#[inline(never)]
fn lcg_values(n: u32) -> Array<u32> {
    let mut out: Array<u32> = array![];
    let mut x: u64 = 12345;
    let mut i: u32 = 0;
    while i != n {
        x = (x * 1103515245 + 12345) % 0x80000000;
        out.append((x % 10000).try_into().unwrap());
        i += 1;
    }
    out
}

fn one_pass(values: Span<u32>) -> (Array<u32>, bool) {
    let mut out: Array<u32> = array![];
    let mut swapped = false;
    let mut carry = *values.at(0);
    let mut i: u32 = 1;
    while i != values.len() {
        let next = *values.at(i);
        if carry > next {
            out.append(next);
            swapped = true;
        } else {
            out.append(carry);
            carry = next;
        }
        i += 1;
    }
    out.append(carry);
    (out, swapped)
}

fn main() -> u32 {
    let mut values = lcg_values(96);
    loop {
        let (next, swapped) = one_pass(values.span());
        values = next;
        if !swapped {
            break;
        }
    };
    *values.at(0) + *values.at(95)
}
