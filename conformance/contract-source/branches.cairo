//! Numbers whose type comes from another branch, or from text that no run reaches. Each of them is a `u8`, so the sums can overflow. If a number were a
//! `felt252`, they could not.
#[starknet::interface]
trait IBranches<T> {
    fn set(ref self: T, on: bool, b: u8);
    fn operand(self: @T) -> bool;
    fn wrapped(self: @T) -> bool;
    fn pair(self: @T) -> bool;
    fn through(self: @T, x: u8) -> bool;
    fn nested(self: @T, x: u8) -> bool;
    fn written(ref self: T, x: u8) -> bool;
    fn product(self: @T, x: u8) -> felt252;
    fn block(self: @T, x: u8) -> bool;
    fn either(self: @T, x: u8) -> bool;
    fn guarded(self: @T, x: u8) -> bool;
    fn unreached(ref self: T, x: u8) -> bool;
    fn returned(ref self: T, x: u8) -> bool;
}

#[starknet::contract]
mod branches {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};

    #[storage]
    struct Storage {
        on: bool,
        b: u8,
        w: felt252,
    }

    #[generate_trait]
    impl Helpers of HelpersTrait {
        fn put(ref self: ContractState, x: u8) {
            self.b.write(x);
        }

        fn early(ref self: ContractState, x: u8) -> u8 {
            if x == 3 {
                return 1;
            }
            self.b.write(x);
            2
        }
    }

    #[abi(embed_v0)]
    impl Branches of super::IBranches<ContractState> {
        fn set(ref self: ContractState, on: bool, b: u8) {
            self.on.write(on);
            self.b.write(b);
        }

        fn operand(self: @ContractState) -> bool {
            (if self.on.read() { 200 } else { self.b.read() }) + 100 == 44
        }

        fn wrapped(self: @ContractState) -> bool {
            let y = Some(if self.on.read() { 200 } else { self.b.read() });
            match y {
                Some(v) => v + 100 == 44,
                None => false,
            }
        }

        fn pair(self: @ContractState) -> bool {
            let y = if self.on.read() { (200, 1) } else { (self.b.read(), self.w.read()) };
            let (q, _r) = y;
            q + 100 == 44
        }

        // The first number gets its type only inside the second choice.
        fn through(self: @ContractState, x: u8) -> bool {
            let y = if x == 1 { 200 } else { 100 };
            let _z = if self.on.read() { y } else { self.b.read() };
            y + 100 == 44
        }

        fn nested(self: @ContractState, x: u8) -> bool {
            let z = if self.on.read() { 200 } else if x == 3 { self.b.read() } else { 100 };
            z - 101 == 44
        }

        fn written(ref self: ContractState, x: u8) -> bool {
            let z = if self.on.read() { self.put(4); 200 } else { x };
            z + 100 == 44
        }

        fn product(self: @ContractState, x: u8) -> felt252 {
            let z = if self.on.read() { 2 } else { x };
            if z * 200 == 144 { 1 } else { 0 }
        }

        fn block(self: @ContractState, x: u8) -> bool {
            let z = { if self.on.read() { 200 } else { x } };
            let mut y = z;
            y += 100;
            y == 44
        }

        fn either(self: @ContractState, x: u8) -> bool {
            self.on.read() || { let q = x + 100; q == 44 }
        }

        fn guarded(self: @ContractState, x: u8) -> bool {
            let z = if self.on.read() { 200 } else { return true; };
            z + x == 44
        }

        // Only the last write says that `z` is a `u8`, and no run gets there.
        fn unreached(ref self: ContractState, x: u8) -> bool {
            let z = 200;
            let w = if x == 1 { z + 100 } else { 0 };
            self.w.write(1);
            { return w == 44; }
            self.put(z);
            false
        }

        fn returned(ref self: ContractState, x: u8) -> bool {
            let z = 200;
            let v = self.early(if x == 3 { x } else { z });
            if v == 1 { z + 100 == 44 } else { false }
        }
    }
}
