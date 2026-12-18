// n: 0,1,2,7,40
fn main(n: u64) -> (u64, felt252) {
    let mut s: u64 = 0;
    let mut acc: felt252 = 0;
    for i in 0..n {
        s = s + i * 3;
        acc = acc * 2 + s.into();
    }
    (s, acc)
}
