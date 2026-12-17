// A panic carrying a formatted ByteArray message (status `panic`).
#[inline(never)]
fn withdraw(balance: u64, amount: u64) -> u64 {
    if amount > balance {
        panic!("insufficient balance: {} < {}", balance, amount);
    }
    balance - amount
}

fn main() -> u64 {
    let after = withdraw(100, 30);
    withdraw(after, 90)
}
