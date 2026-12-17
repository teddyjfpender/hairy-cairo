// Review counterexample base: a function whose results are (felt252, EcPoint, felt252); the
// checker's type table does not know EcPoint's size, so it cannot pin how the result cells split.
use core::ec::{EcPoint, EcPointTrait};

#[inline(never)]
fn bump(ref a: felt252, ref p: EcPoint) -> felt252 {
    a = a + 1;
    a
}

fn main() -> felt252 {
    let mut p: EcPoint = EcPointTrait::new_nz(
        0x1ef15c18599971b7beced415a40f0c7deacfd9b0d1819e03d723d8bc943cfca,
        0x5668060aa49730b7be4801df46ec62de53ecd11abe43a32873000c36e8dc1f,
    )
        .unwrap()
        .into();
    let mut a = 20;
    let r = bump(ref a, ref p);
    a + r
}
