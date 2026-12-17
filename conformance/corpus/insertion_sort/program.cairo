// Insertion sort into fresh arrays (append and span iteration heavy).
#[inline(never)]
fn sort(input: Span<u32>) -> Array<u32> {
    let mut sorted: Array<u32> = array![];
    for x in input {
        let mut next: Array<u32> = array![];
        let mut placed = false;
        for y in sorted.span() {
            if !placed && *x < *y {
                next.append(*x);
                placed = true;
            }
            next.append(*y);
        }
        if !placed {
            next.append(*x);
        }
        sorted = next;
    }
    sorted
}

fn main() -> u32 {
    let s = sort(array![9, 3, 7, 1, 8, 2, 6, 4, 5, 0].span());
    *s.at(0) + *s.at(4) * 10 + *s.at(9) * 100
}
