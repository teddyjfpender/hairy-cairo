// Builds a text and returns its length.
fn greeting(name: ByteArray, year: u32) -> ByteArray {
    format!("Dear {}, welcome to {}", name, year)
}

fn main() -> usize {
    let mut text = greeting("Ada", 1843);
    text.append(@"!");
    println!("{}", text);
    text.len()
}
