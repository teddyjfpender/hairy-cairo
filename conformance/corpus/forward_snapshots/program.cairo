use core::nullable::{Nullable, NullableTrait};

#[inline(never)]
fn sizes(b: @Box<Array<u32>>, n: @Nullable<Array<u32>>) -> (u32, u32) {
    (b.as_snapshot().unbox().len(), n.as_snapshot().deref().len())
}

fn main() -> (u32, u32) {
    let b = BoxTrait::new(array![1, 2, 3, 4]);
    let n = NullableTrait::new(array![11, 12, 13]);
    sizes(@b, @n)
}
