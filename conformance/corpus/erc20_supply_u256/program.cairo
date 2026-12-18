// ERC20 mint / burn bookkeeping on u256 total supply and balances, with the
// overflow and underflow checks a token makes.
use core::num::traits::{CheckedAdd, CheckedSub};

#[derive(Copy, Drop)]
struct Token {
    total_supply: u256,
    treasury: u256,
}

#[inline(never)]
fn mint(token: Token, amount: u256) -> Option<Token> {
    let total_supply = token.total_supply.checked_add(amount)?;
    let treasury = token.treasury.checked_add(amount)?;
    Option::Some(Token { total_supply, treasury })
}

#[inline(never)]
fn burn(token: Token, amount: u256) -> Option<Token> {
    let treasury = token.treasury.checked_sub(amount)?;
    let total_supply = token.total_supply.checked_sub(amount)?;
    Option::Some(Token { total_supply, treasury })
}

fn main() -> (u256, u256, u32) {
    let mut token = Token { total_supply: 0, treasury: 0 };
    let mut rejected: u32 = 0;
    let max = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff_u256;
    let ops = array![
        (true, 1_000_000_000_000_000_000_000_u256),
        (false, 250_000_000_000_000_000_000),
        (true, max),
        (false, 2_000_000_000_000_000_000_000),
        (true, 0x1_00000000000000000000000000000000),
    ];
    for (is_mint, amount) in ops {
        let next = if is_mint { mint(token, amount) } else { burn(token, amount) };
        match next {
            Option::Some(t) => { token = t; },
            Option::None => { rejected += 1; },
        }
    };
    (token.total_supply, token.treasury, rejected)
}
