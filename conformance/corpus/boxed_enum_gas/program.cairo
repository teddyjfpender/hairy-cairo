use core::gas::{gas_reserve_create, gas_reserve_utilize};

#[derive(Drop)]
enum E { A: felt252, B: (felt252, u128), C }

enum BoxedE { A: Box<felt252>, B: Box<(felt252, u128)>, C: Box<()> }

#[allow(extern_outside_corelib)]
extern fn enum_boxed_match<T>(b: Box<T>) -> BoxedE nopanic;

#[inline(never)]
fn bm(b: Box<E>) -> felt252 {
    match enum_boxed_match(b) {
        BoxedE::A(x) => x.unbox(),
        BoxedE::B(p) => { let (a, _) = p.unbox(); a },
        BoxedE::C(_) => 7,
    }
}

#[inline(never)]
fn reserve(amount: u128) -> felt252 {
    match gas_reserve_create(amount) {
        Some(r) => { gas_reserve_utilize(r); 1 },
        None => 0,
    }
}

fn main() -> felt252 {
    bm(BoxTrait::new(E::B((3, 4)))) + reserve(100)
}
