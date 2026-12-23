#[allow(extern_outside_corelib)]
extern fn trace<const FLAG: felt252>() nopanic;
#[allow(extern_outside_corelib)]
extern fn print(message: Array<felt252>) nopanic;

#[inline(never)]
fn audit(x: felt252) -> felt252 {
    if x == 0 {
        trace::<17>();
        print(array![x]);
        0
    } else {
        x + 5
    }
}

fn main() -> felt252 {
    audit(3)
}
