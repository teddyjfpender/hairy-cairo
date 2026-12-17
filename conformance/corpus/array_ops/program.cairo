// Array construction, span iteration and indexing.
fn main() -> u32 {
    let mut values: Array<u32> = array![];
    let mut i: u32 = 0;
    while i != 32 {
        values.append(i * 3 + 1);
        i += 1;
    }
    let mut total: u32 = 0;
    for v in values.span() {
        total += *v;
    };
    total + *values.at(7)
}
