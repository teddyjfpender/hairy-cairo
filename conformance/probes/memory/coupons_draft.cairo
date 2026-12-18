extern fn local_into_box<T>(value: T) -> Box<T> nopanic;
extern fn coupon_buy<T>() -> T nopanic;

#[inline(never)]
fn boxit<T>(value: T) -> Box<T> {
    local_into_box(value)
}

#[derive(Drop, Copy)]
enum E { A: felt252, B: (felt252, felt252), C }

#[inline(never)]
fn mk(x: felt252) -> Box<(felt252, felt252, u128)> {
    BoxTrait::new((x, x + 1, 7))
}

#[inline(never)]
fn second(b: Box<(felt252, felt252, u128)>) -> Box<felt252> {
    BoxTrait::new(b.unbox().1)
}

#[inline(never)]
fn snapmatch(e: @E) -> felt252 {
    match e { E::A(x) => *x, E::B((a, b)) => *a + *b, E::C => 3 }
}

#[inline(never)]
fn fixed() -> Span<felt252> {
    [1, 2, 3, 4].span()
}

#[inline(never)]
fn tup(s: Span<felt252>) -> Option<@Box<[felt252; 4]>> {
    s.try_into()
}

#[inline(never)]
fn back(mut s: Span<felt252>) -> felt252 {
    match s.multi_pop_back::<2>() { Some(b) => { let [x, y] = b.unbox(); x + y }, None => 0 }
}

#[inline(never)]
fn consume(a: Array<felt252>) -> felt252 {
    let mut t = 0;
    for x in a { t += x; };
    t
}

#[inline(never)]
fn b31() -> bytes31 {
    let b: bytes31 = 'hello'.try_into().unwrap();
    b
}

#[feature("corelib-internal-use")]
fn arr_sum(arr: Array<(u128, arr_sum::Coupon)>) -> u128 nopanic {
    match arr.pop_front_consume() {
        Some((rem, (elm, coupon))) => core::integer::u128_wrapping_add(elm, arr_sum(rem, __coupon__: coupon)),
        None => 0,
    }
}

fn main() -> felt252 {
    let bx = boxit((1, 2_u256, 3));
    let (a, _, _) = bx.unbox();
    let s = second(mk(a));
    let e = E::B((5, 6));
    let mut arr: Array<(u128, arr_sum::Coupon)> = array![];
    arr.append((3, coupon_buy()));
    arr.append((4, coupon_buy()));
    let r = arr_sum(arr);
    let g = core::testing::get_unspent_gas();
    s.unbox() + snapmatch(@e) + back(fixed()) + consume(array![1,2]) + r.into() + g.into() + match tup(fixed()) { Some(_) => 1, None => 0 } + b31().into()
}
