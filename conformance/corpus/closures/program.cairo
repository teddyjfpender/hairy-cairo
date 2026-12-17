// Closures capturing values, called in a loop and composed.
#[inline(never)]
fn run(k: u32, n: u32) -> u32 {
    let scale = |x: u32| x * k + 1;
    let shift = |x: u32| x + k;
    let mut acc = 0;
    let mut i = 0;
    while i != n {
        acc += shift(scale(i));
        i += 1;
    }
    acc
}

fn main() -> u32 {
    run(7, 20)
}
