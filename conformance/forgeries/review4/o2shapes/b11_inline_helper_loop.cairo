// n: 0,1,2,3,7,40
#[inline(never)]
fn mix(a: felt252, b: felt252) -> felt252 {
    a * 3 + b
}
fn main(n: u32) -> (felt252, felt252) {
    let mut a: felt252 = 1;
    let mut b: felt252 = 2;
    for i in 0..n {
        let f: felt252 = i.into();
        a = mix(a, f);
        b = mix(b, a);
    }
    (a, b)
}
