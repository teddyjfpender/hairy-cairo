#[derive(Copy, Drop)]
struct Item { key: u16 }

impl ByKey of PartialEq<Item> {
    const fn eq(lhs: @Item, rhs: @Item) -> bool { lhs.key == rhs.key }
}

const DIFFERENT: bool = Item { key: 9 } != Item { key: 5 };

fn main() -> bool { DIFFERENT }
