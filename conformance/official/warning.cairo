// The official compiler only warns about the unused variable.
fn main() -> u32 {
    let width = 3;
    let height = 4;
    let area = width * height;
    println!("{}", width + height);
    width + height
}
