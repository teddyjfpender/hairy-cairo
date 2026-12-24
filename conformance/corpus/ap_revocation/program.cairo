#[allow(extern_outside_corelib)]
extern fn revoke_ap_tracking() nopanic;

#[inline(never)]
fn preserve(x: felt252, y: felt252) -> felt252 {
    let s = x * y;
    revoke_ap_tracking();
    s + x
}

fn main() -> felt252 {
    preserve(14, 6)
}
