// n: 0,1,2,3,5,9,40
fn main(n: u32) -> felt252 {
    let mut acc: felt252 = 7;
    for i in 3..n {
        let f: felt252 = i.into();
        acc = acc * 3 + f;
    }
    acc
}
