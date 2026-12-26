// Stops with a message that has a value in it.
fn half(x: u32) -> u32 {
    if x % 2 != 0 {
        panic!("{} is odd", x);
    }
    x / 2
}

fn main() -> u32 {
    let x = half(42);
    assert!(x == 21, "half of 42 is not {}", x);
    println!("half of 42 is {x}");
    x
}
