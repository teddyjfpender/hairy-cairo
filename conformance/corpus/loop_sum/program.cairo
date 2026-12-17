// A while loop accumulating into a u64.
fn main() -> u64 {
    let mut i: u64 = 0;
    let mut acc: u64 = 0;
    while i != 200 {
        acc += i * i;
        i += 1;
    }
    acc
}
