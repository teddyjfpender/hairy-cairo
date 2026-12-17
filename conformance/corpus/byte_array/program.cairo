// ByteArray: appending bytes to a literal, length and indexing.
#[inline(never)]
fn build(n: u32) -> ByteArray {
    let mut s: ByteArray = "hairy-cairo";
    let mut i = 0;
    while i != n {
        let byte: u8 = (i % 26).try_into().unwrap();
        s.append_byte(0x41 + byte);
        i += 1;
    }
    s
}

fn main() -> u32 {
    let s = build(40);
    s.len() * 256 + s.at(20).unwrap().into()
}
