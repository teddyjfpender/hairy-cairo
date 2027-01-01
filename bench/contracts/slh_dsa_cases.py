"""Print eight public account tests. Requires the pinned provably.fast evaluator on PYTHONPATH."""
import argparse
from hashlib import shake_256

from slhdsa_eval import slhdsa128s as slh

HARNESS = """use snforge_std::{declare, DeclareResultTrait, ContractClassTrait};
use starknet::SyscallResultTrait;

fn check(key: Array<felt252>, hash: felt252, sig: Array<felt252>) {
    let class = declare("SlhDsa128sAccount").unwrap().contract_class();
    let mut init = array![];
    key.serialize(ref init);
    let (addr, _) = class.deploy(@init).unwrap();
    let mut args = array![hash];
    sig.serialize(ref args);
    let result = starknet::syscalls::call_contract_syscall(
        addr, selector!("is_valid_signature"), args.span(),
    ).unwrap_syscall();
    assert!(*result.at(0) == starknet::VALIDATED);
}
"""


def array(values):
    return "array![" + ", ".join(map(hex, values)) + "]"


def render(split):
    # These deterministic seeds are public and exclusively for local benchmarks.
    print(HARNESS)
    for i in range(8):
        data = shake_256(f"hc-{split}-test-{i}".encode()).digest(95)
        sk, pk = slh.keygen_internal(data[:16], data[16:32], data[32:48])
        message = int.from_bytes(data[64:], "big")
        sig = slh.sign(slh.message_bytes(message), sk, addrnd=data[48:64])
        key, signature = slh.pack_felts(pk), slh.pack_felts(sig)
        if not slh.verify_felts(message, key, signature).valid:
            raise ValueError(f"reference rejected {split} {i}")
        name = "public" if split == "public" else "eval"
        print(f"#[test]\nfn {name}_{i}() {{")
        print(f"    check({array(key)}, {hex(message)}, {array(signature)});")
        print("}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("split", choices=["public", "evaluation"])
    render(parser.parse_args().split)
