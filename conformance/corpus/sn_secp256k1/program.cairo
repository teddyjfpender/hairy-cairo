// secp256k1 syscalls: point construction, addition, scalar multiplication, x recovery.
use starknet::SyscallResultTrait;
use starknet::secp256_trait::{Secp256PointTrait, Secp256Trait};
use starknet::secp256k1::Secp256k1Point;

#[inline(never)]
fn run(k: u256) -> u256 {
    let g = Secp256Trait::<Secp256k1Point>::get_generator_point();
    let p = g.mul(k).unwrap_syscall();
    let q = p.add(g).unwrap_syscall();
    let (x, _y) = q.get_coordinates().unwrap_syscall();
    let r: Secp256k1Point = Secp256Trait::secp256_ec_get_point_from_x_syscall(x, true)
        .unwrap_syscall()
        .unwrap();
    let s: Secp256k1Point = Secp256Trait::secp256_ec_new_syscall(x, _y).unwrap_syscall().unwrap();
    let (rx, ry) = r.get_coordinates().unwrap_syscall();
    let (sx, _sy) = s.get_coordinates().unwrap_syscall();
    rx + (ry & 1) + (sx & 0xff)
}

fn main() -> u256 {
    run(7)
}
