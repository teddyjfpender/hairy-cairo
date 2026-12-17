// Call-free: felt252 arithmetic, a u32 subtraction with both branches, and an enum match.
#[feature("corelib-internal-use")]
fn main(a: felt252, b: felt252, x: u32, y: u32) -> (felt252, u32) {
    let s = a * b + a - 7;
    let d = match core::integer::u32_overflowing_sub(x, y) {
        Result::Ok(v) => v,
        Result::Err(w) => w,
    };
    (s, d)
}
