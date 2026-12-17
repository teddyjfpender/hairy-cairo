// A run that panics: the oracle reports status `panic` and the panic data.
fn checked_div(a: u32, b: u32) -> u32 {
    assert(b != 0, 'division by zero');
    a / b
}

fn main() -> u32 {
    checked_div(10, 2) + checked_div(1, 0)
}
