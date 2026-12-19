#[derive(Copy, Drop)]
struct Book {
    id: u8,
    edition: u8,
}

impl BookEquality of PartialEq<Book> {
    fn eq(lhs: @Book, rhs: @Book) -> bool {
        lhs.id == rhs.id
    }
}

const SAME_BOOK: bool = @Book { id: 7, edition: 1 } == @Book { id: 7, edition: 2 };

fn main() -> (bool, bool) {
    (SAME_BOOK, @Book { id: 7, edition: 1 } == @Book { id: 7, edition: 2 })
}
