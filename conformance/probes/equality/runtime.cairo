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

fn main() -> (bool, bool) {
    (
        @Book { id: 7, edition: 1 } == @Book { id: 7, edition: 2 },
        @Book { id: 7, edition: 1 } == @Book { id: 8, edition: 1 },
    )
}
