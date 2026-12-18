// n: 0,1,2,3,7,40
fn main(n: u32) -> (u32, felt252) {
    let mut arr: Array<felt252> = array![];
    for i in 0..n {
        arr.append(i.into() * 3);
    }
    let mut s: felt252 = 0;
    let mut sp = arr.span();
    while let Option::Some(v) = sp.pop_front() {
        s = s * 2 + *v;
    }
    (arr.len(), s)
}
