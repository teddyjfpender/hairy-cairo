// Arrays of arrays: the trace of a small matrix product.
#[inline(never)]
fn trace_of_product(a: @Array<Array<u32>>, b: @Array<Array<u32>>, n: usize) -> u32 {
    let mut trace = 0;
    let mut i = 0;
    while i != n {
        let mut k = 0;
        while k != n {
            trace += *a.at(i).at(k) * *b.at(k).at(i);
            k += 1;
        }
        i += 1;
    }
    trace
}

fn main() -> u32 {
    let a = array![array![1, 2, 3], array![4, 5, 6], array![7, 8, 9]];
    let b = array![array![9, 8, 7], array![6, 5, 4], array![3, 2, 1]];
    trace_of_product(@a, @b, 3)
}
