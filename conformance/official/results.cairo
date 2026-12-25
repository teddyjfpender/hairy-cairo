// Returns errors with `?`, and prints the result.
#[derive(Drop, Debug)]
enum OrderError {
    Empty,
    TooMany: u32,
}

fn check(amount: u32) -> Result<u32, OrderError> {
    match amount {
        0 => Err(OrderError::Empty),
        _ => if amount > 10 {
            Err(OrderError::TooMany(amount))
        } else {
            Ok(amount)
        },
    }
}

fn price(amount: u32) -> Result<u32, OrderError> {
    let checked = check(amount)?;
    Ok(checked * 7)
}

fn main() {
    println!("{:?} {:?} {:?}", price(0), price(3), price(11));
}
