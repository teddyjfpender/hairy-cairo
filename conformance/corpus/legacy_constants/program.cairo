extern fn felt252_const<const VAL: felt252>() -> felt252 nopanic;
extern fn bytes31_const<const VAL: felt252>() -> bytes31 nopanic;

fn main() -> (felt252, bytes31) {
    (felt252_const::<-11>(), bytes31_const::<0x89abcdef>())
}
