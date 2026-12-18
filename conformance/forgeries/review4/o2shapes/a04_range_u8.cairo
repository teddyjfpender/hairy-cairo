// n: 0,1,2,7,40,255
fn main(n: u8) -> felt252 {
    let mut acc: felt252 = 1;
    for i in 0..n {
        let f: felt252 = i.into();
        acc = acc + f * f;
    }
    acc
}
