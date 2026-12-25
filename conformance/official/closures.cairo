// Closures and iterators, with the result in a text.
fn main() -> u32 {
    let limit = 4;
    let small = array![1_u32, 9, 3].into_iter().filter(|x| *x < limit).map(|x| x * x);
    let mut sum = 0;
    for x in small {
        sum += x;
    }
    println!("sum of squares: {sum}");
    sum
}
