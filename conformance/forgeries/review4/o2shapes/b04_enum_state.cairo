// n: 0,1,2,3,7,40
#[derive(Drop, Copy)]
enum S { A: felt252, B: felt252, C }
fn main(n: u32) -> felt252 {
    let mut s = S::A(1);
    let mut acc: felt252 = 0;
    for _ in 0..n {
        s = match s {
            S::A(x) => { acc = acc + x; S::B(x * 2) },
            S::B(x) => { acc = acc * 3 + x; if x == 8 { S::C } else { S::A(x + 1) } },
            S::C => { acc = acc + 100; S::A(2) },
        };
    }
    acc
}
