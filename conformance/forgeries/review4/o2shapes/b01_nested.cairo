// n: 0,1,2,3,7,12
fn main(n: u32) -> felt252 {
    let mut acc: felt252 = 1;
    for i in 0..n {
        for j in 0..i {
            let f: felt252 = j.into();
            acc = acc * 3 + f;
        }
        acc = acc + 1;
    }
    acc
}
