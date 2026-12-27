//! Which variable a storage address belongs to.
//!
//! The address of a variable is the hash of its name. An entry of a map is a Pedersen hash of the
//! address of the map and of the key, once for each felt of the key. A run computes these hashes with
//! the Pedersen builtin, so its memory says exactly which map and which keys an address has.

use std::collections::BTreeMap;

use cairo_vm::Felt252;
use cairo_vm::types::builtin_name::BuiltinName;
use cairo_vm::types::relocatable::Relocatable;
use cairo_vm::vm::vm_core::VirtualMachine;
use serde_json::{Value, json};

use super::{felts, hex};

/// The largest distance between the first felt of a value in storage and another one.
const WIDTH: u8 = 255;
/// Felts of a key, of all maps around a value.
const KEYS: usize = 32;

/// The hashes that runs have made: the two inputs by result.
#[derive(Clone, Debug, Default)]
pub(super) struct Hashes {
    made: BTreeMap<Felt252, (Felt252, Felt252)>,
    /// Cells of the builtin that were read already.
    read: usize,
}

/// The address that the network makes of a hash: the remainder by 2^251 - 256.
fn address(hash: Felt252) -> Felt252 {
    let end = (num_bigint::BigUint::from(1u8) << 251) - 256u32;
    Felt252::from(hash.to_biguint() % end)
}

impl Hashes {
    /// Reads the new hashes from the memory of a run.
    pub(super) fn read(&mut self, vm: &VirtualMachine) {
        let runners = vm.get_builtin_runners();
        let Some(runner) = runners.iter().find(|r| r.name() == BuiltinName::pedersen) else {
            return;
        };
        let Ok(segment) = isize::try_from(runner.base()) else { return };
        let cell = |offset| {
            vm.get_integer(Relocatable { segment_index: segment, offset }).ok().map(|v| *v)
        };
        while let (Some(x), Some(y), Some(hash)) =
            (cell(self.read), cell(self.read + 1), cell(self.read + 2))
        {
            self.made.insert(hash, (x, y));
            self.read += 3;
        }
    }

    /// Those of two runs.
    pub(super) fn with(mut self, other: Self) -> Self {
        self.made.extend(other.made);
        self
    }

    /// The map, the keys and the position in the value of an address. Nothing if no hash made it.
    fn place(&self, at: &Felt252) -> Option<Value> {
        let near = |hash: &&Felt252| {
            let base = address(**hash);
            base <= *at && *at - base <= Felt252::from(WIDTH)
        };
        let mut root = *self.made.keys().filter(near).max_by_key(|hash| address(**hash))?;
        let offset = *at - address(root);
        let mut keys = Vec::new();
        while let Some((map, key)) = self.made.get(&root)
            && keys.len() < KEYS
        {
            keys.push(*key);
            root = *map;
        }
        keys.reverse();
        Some(json!({ "root": hex(&root), "keys": felts(&keys), "offset": hex(&offset) }))
    }

    /// The places of these addresses, for those that a hash made.
    pub(super) fn places<'a>(&self, addresses: impl Iterator<Item = &'a Felt252>) -> Value {
        let rows = addresses.filter_map(|at| Some((hex(at), self.place(at)?)));
        Value::Object(rows.collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_address_has_its_map_its_keys_and_its_position() {
        let felt = |n: u64| Felt252::from(n);
        let made = [(felt(5000), (felt(77), felt(1))), (felt(9000), (felt(5000), felt(2)))];
        let hashes = Hashes { made: made.into(), read: 0 };
        let place = |at| hashes.place(&felt(at));
        assert_eq!(place(5000), Some(json!({ "root": "0x4d", "keys": ["0x1"], "offset": "0x0" })));
        assert_eq!(
            place(9003),
            Some(json!({ "root": "0x4d", "keys": ["0x1", "0x2"], "offset": "0x3" }))
        );
        assert_eq!((place(4999), place(9256), place(77)), (None, None, None));
        // Addresses are smaller than hashes.
        let end = Felt252::from((num_bigint::BigUint::from(1u8) << 251) - 256u32);
        let hashes = Hashes { made: [(end + felt(9), (felt(3), felt(4)))].into(), read: 0 };
        assert_eq!(hashes.place(&felt(9)).map(|row| row["root"].clone()), Some(json!("0x3")));
    }
}
