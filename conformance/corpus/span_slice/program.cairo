// Spans: slicing, pop_front and pop_back over snapshots.
#[inline(never)]
fn weigh(mut s: Span<u64>) -> u64 {
    let mut total = 0;
    while let Some(x) = s.pop_front() {
        total = total * 3 + *x;
        if let Some(y) = s.pop_back() {
            total += *y;
        }
    }
    total
}

fn main() -> u64 {
    let a = array![1_u64, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
    weigh(a.span().slice(2, 8))
}
