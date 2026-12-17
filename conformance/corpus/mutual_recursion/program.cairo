// Mutually recursive functions: calls, returns and ap tracking across calls.
#[inline(never)]
fn is_even(n: u32) -> bool {
    if n == 0 { true } else { is_odd(n - 1) }
}

#[inline(never)]
fn is_odd(n: u32) -> bool {
    if n == 0 { false } else { is_even(n - 1) }
}

fn main() -> u32 {
    let mut count = 0;
    let mut i = 0;
    while i != 30 {
        if is_even(i) {
            count += i;
        }
        i += 1;
    }
    count
}
