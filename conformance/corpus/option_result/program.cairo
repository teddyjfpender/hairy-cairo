// Option and Result chains with the ? operator and an error path.
#[inline(never)]
fn parse_digit(c: u8) -> Result<u32, felt252> {
    if c >= '0' && c <= '9' {
        Ok((c - '0').into())
    } else {
        Err('not a digit')
    }
}

#[inline(never)]
fn parse(s: Span<u8>) -> Result<u32, felt252> {
    let mut value = 0;
    for c in s {
        value = value * 10 + parse_digit(*c)?;
    }
    Ok(value)
}

fn main() -> u32 {
    let good = parse(array!['4', '2', '7'].span()).unwrap_or(0);
    let bad = parse(array!['4', 'x'].span()).unwrap_or(1000);
    good + bad
}
