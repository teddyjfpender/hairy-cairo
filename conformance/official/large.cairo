// Prints numbers of several types.
fn main() {
    let small: i8 = -7;
    let large: u256 = 0x100000000000000000000000000000000;
    let field: felt252 = 'text';
    println!("{small} {large} {field} {}", small == -7);
}
