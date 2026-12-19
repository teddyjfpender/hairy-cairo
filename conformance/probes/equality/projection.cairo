#[derive(Copy, Drop)]
struct Parcel { old: u64, current: u64, tag: u64 }

impl HasMoved of PartialEq<Parcel> {
    fn eq(lhs: @Parcel, rhs: @Parcel) -> bool { lhs.current == rhs.old }
}

const FOUND: bool = @Parcel { current: 33, tag: 5, old: 8 } == @Parcel { tag: 17, current: 34, old: 33 };

fn main() -> (bool, bool) {
    (FOUND, @Parcel { old: 8, current: 33, tag: 5 } == @Parcel { old: 33, current: 34, tag: 17 })
}
