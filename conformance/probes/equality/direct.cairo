#[derive(Copy, Drop)]
struct Item { key: u16 }

impl ByKey of PartialEq<Item> {
    fn eq(lhs: @Item, rhs: @Item) -> bool { lhs.key == rhs.key }
}

const SAME: bool = Item { key: 9 } == Item { key: 9 };

fn main() -> bool { SAME }
