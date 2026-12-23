// Integer constants through the `<type>_const` libfuncs (declared here: corelib reaches them only
// through `const_as_immediate`), and the felt252 operations with a constant operand.
#[allow(extern_outside_corelib)]
extern fn u8_const<const value: u8>() -> u8 nopanic;
#[allow(extern_outside_corelib)]
extern fn u16_const<const value: u16>() -> u16 nopanic;
#[allow(extern_outside_corelib)]
extern fn u32_const<const value: u32>() -> u32 nopanic;
#[allow(extern_outside_corelib)]
extern fn u64_const<const value: u64>() -> u64 nopanic;
#[allow(extern_outside_corelib)]
extern fn u128_const<const value: u128>() -> u128 nopanic;
#[allow(extern_outside_corelib)]
extern fn i8_const<const value: i8>() -> i8 nopanic;
#[allow(extern_outside_corelib)]
extern fn i16_const<const value: i16>() -> i16 nopanic;
#[allow(extern_outside_corelib)]
extern fn i32_const<const value: i32>() -> i32 nopanic;
#[allow(extern_outside_corelib)]
extern fn i64_const<const value: i64>() -> i64 nopanic;
#[allow(extern_outside_corelib)]
extern fn i128_const<const value: i128>() -> i128 nopanic;
#[allow(extern_outside_corelib)]
extern fn felt252_add_const<const c: felt252>(a: felt252) -> felt252 nopanic;
#[allow(extern_outside_corelib)]
extern fn felt252_sub_const<const c: felt252>(a: felt252) -> felt252 nopanic;
#[allow(extern_outside_corelib)]
extern fn felt252_mul_const<const c: felt252>(a: felt252) -> felt252 nopanic;
#[allow(extern_outside_corelib)]
extern fn felt252_div_const<const c: felt252>(a: felt252) -> felt252 nopanic;

#[inline(never)]
fn unsigned_sum() -> felt252 {
    let a: felt252 = u8_const::<255>().into();
    let b: felt252 = u16_const::<65535>().into();
    let c: felt252 = u32_const::<4000000000>().into();
    let d: felt252 = u64_const::<18000000000000000000>().into();
    let e: felt252 = u128_const::<340282366920938463463374607431768211455>().into();
    a + b + c + d + e
}

#[inline(never)]
fn signed_sum() -> felt252 {
    let a: felt252 = i8_const::<-128>().into();
    let b: felt252 = i16_const::<32767>().into();
    let c: felt252 = i32_const::<-2147483648>().into();
    let d: felt252 = i64_const::<-5>().into();
    let e: felt252 = i128_const::<-170141183460469231731687303715884105728>().into();
    a + b + c + d + e
}

#[inline(never)]
fn with_consts(x: felt252) -> felt252 {
    let a = felt252_add_const::<7>(x);
    let b = felt252_sub_const::<-3>(a);
    let c = felt252_mul_const::<1000003>(b);
    let d = felt252_div_const::<5>(c);
    let e = felt252_sub_const::<0>(d);
    felt252_add_const::<0>(felt252_mul_const::<-1>(e))
}

fn main() -> (felt252, felt252, felt252) {
    (unsigned_sum(), signed_sum(), with_consts(12345))
}
