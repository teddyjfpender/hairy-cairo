use core::bytes31_const;

#[derive(Drop)]
enum E { A: Array<felt252>, B: felt252, C }

#[inline(never)]
fn snapmatch(e: @E) -> felt252 {
    match e { E::A(a) => a.len().into(), E::B(b) => *b, E::C => 3 }
}

#[inline(never)]
fn boxed(x: felt252, y: u128) -> Box<(felt252, u128)> {
    BoxTrait::new((x, y))
}

#[inline(never)]
fn consume(a: Array<felt252>) -> felt252 {
    match a.pop_front_consume() { Some((_, x)) => x, None => 0 }
}

#[inline(never)]
fn b31() -> bytes31 {
    bytes31_const::<0x68656c6c6f>()
}

#[inline(never)]
fn boxmatch(b: Box<Option<felt252>>) -> felt252 {
    match b.unbox() { Some(x) => x, None => 0 }
}

fn main() -> felt252 {
    let e = E::A(array![1]);
    let b = boxed(1, 2);
    let (x, _) = b.unbox();
    snapmatch(@e) + x + consume(array![4]) + b31().into() + boxmatch(BoxTrait::new(Some(x)))
}
