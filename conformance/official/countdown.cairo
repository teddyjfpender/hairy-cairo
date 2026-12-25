// Prints in a loop, with values in the text.
fn main() {
    let mut left: u8 = 3;
    while left != 0 {
        println!("{left} seconds left, {} percent", left * 100 / 3);
        left -= 1;
    }
    println!("Start");
}
