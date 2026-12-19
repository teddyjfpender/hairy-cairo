#[derive(Copy, Drop)]
struct Book {
    id: u8,
    edition: u8,
}

impl BookEquality of PartialEq<Book> {
    const fn eq(lhs: @Book, rhs: @Book) -> bool {
        lhs.id == rhs.id
    }
}

const SAME: bool = PartialEq::eq(@Book { id: 7, edition: 1 }, @Book { id: 7, edition: 2 });
const DIFFERENT: bool = BookEquality::eq(@Book { id: 7, edition: 1 }, @Book { id: 8, edition: 1 });

fn main() -> (bool, bool) {
    (SAME, DIFFERENT)
}
