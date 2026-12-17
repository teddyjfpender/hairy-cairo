// Box and Nullable: allocation, unboxing and null checks.
use core::nullable::{FromNullableResult, match_nullable};

#[inline(never)]
fn sum(items: Span<Nullable<u32>>) -> u32 {
    let mut total = 0;
    for item in items {
        total += match match_nullable(*item) {
            FromNullableResult::Null => 100,
            FromNullableResult::NotNull(value) => value.unbox(),
        };
    }
    total
}

fn main() -> u32 {
    let items = array![NullableTrait::new(1_u32), Default::default(), NullableTrait::new(41_u32)];
    let boxed = BoxTrait::new(sum(items.span()));
    boxed.unbox()
}
