#[derive(Drop, Copy)]
struct S {
    a: u8,
    b: u8,
}

// Equality ignores `b`.
impl SPartialEq of PartialEq<S> {
    fn eq(lhs: @S, rhs: @S) -> bool {
        lhs.a == rhs.a
    }
}

const SNAP_EQ: bool = @S { a: 1, b: 2 } == @S { a: 1, b: 3 };
const TUPLE_EQ: bool = (S { a: 1, b: 2 },) == (S { a: 1, b: 3 },);
const OPTION_NE: bool = Some(S { a: 1, b: 2 }) != Some(S { a: 1, b: 3 });

fn main() -> (bool, bool, bool, bool, bool, bool) {
    (
        SNAP_EQ, @S { a: 1, b: 2 } == @S { a: 1, b: 3 },
        TUPLE_EQ, (S { a: 1, b: 2 },) == (S { a: 1, b: 3 },),
        OPTION_NE, Some(S { a: 1, b: 2 }) != Some(S { a: 1, b: 3 }),
    )
}
