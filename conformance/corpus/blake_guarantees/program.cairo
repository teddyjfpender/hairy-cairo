#[allow(extern_outside_corelib)]
extern type BoundedIntGuarantee<const MIN: felt252, const MAX: felt252>;
type Word = BoundedIntGuarantee<0, 0xffffffff>;
type Block = Box<[Word; 16]>;
type State = Box<[u32; 8]>;
#[allow(extern_outside_corelib)]
extern fn u128_to_u32_guarantees(value: u128) -> (Word, Word, Word, Word) nopanic;
#[allow(extern_outside_corelib)]
extern fn blake2s_compress_guarantees(state: State, count: u32, msg: Block) -> State nopanic;
#[allow(extern_outside_corelib)]
extern fn blake2s_finalize_guarantees(state: State, count: u32, msg: Block) -> State nopanic;

#[inline(never)]
fn message(seed: u128) -> Block {
    let (a, b, c, d) = u128_to_u32_guarantees(seed);
    let (e, f, g, h) = u128_to_u32_guarantees(seed);
    let (i, j, k, l) = u128_to_u32_guarantees(seed);
    let (m, n, o, p) = u128_to_u32_guarantees(seed);
    BoxTrait::new([a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p])
}

fn main() -> u32 {
    let state = BoxTrait::new([5, 6, 7, 8, 13, 14, 15, 16]);
    let middle = blake2s_compress_guarantees(state, 64, message(0x123456789abcdef));
    let end = blake2s_finalize_guarantees(middle, 128, message(13));
    let [_, _, a, _, _, b, _, _] = end.unbox();
    a ^ b
}
