// n: 0,1,2,3,7,40,1000
fn main(n: felt252) -> (felt252, felt252) {
    let mut i: felt252 = 0;
    let mut x: felt252 = 1;
    loop {
        if i == n { break; }
        x = x * 2 + i;
        if x == 247 { break; }
        i += 1;
    };
    (i, x)
}
