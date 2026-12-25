//! The hash by which Starknet knows the machine code of a class.
//!
//! The network runs a compiled class, and its state has one hash of it for each class hash. The
//! official library computes the two versions of this hash: with Blake2s, and with Poseidon as
//! Starknet did before version 0.14.1. Both cover the bytecode with its segments and the entry points
//! in their order, and neither covers the hints.

use anyhow::{Context, Result, ensure};
use cairo_lang_starknet_classes::casm_contract_class::CasmContractClass;
use cairo_vm::Felt252;
use serde::Serialize;
use serde_json::{Value, json};

/// Both versions of the hash of a compiled class.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CompiledHash {
    /// Since Starknet 0.14.1.
    pub blake2s: String,
    /// Before that.
    pub poseidon: String,
}

/// The number of words that the segments have together. A segment can have segments of its own.
fn words(segments: &Value) -> Option<u64> {
    match segments {
        Value::Array(parts) => {
            parts.iter().try_fold(0_u64, |sum, part| sum.checked_add(words(part)?))
        }
        length => length.as_u64(),
    }
}

/// The hashes of a compiled class from Scarb, the official library or a node.
pub fn compiled_class_hash(source: &[u8]) -> Result<CompiledHash> {
    let mut class: Value = serde_json::from_slice(source).context("not valid JSON")?;
    let fields = class.as_object_mut().context("not a compiled class")?;
    // No hash covers the hints, and some nodes write them in a form that the library does not read.
    fields.insert("hints".into(), json!([]));
    fields.remove("pythonic_hints");
    // Without segments the bytecode is one piece.
    let segments = fields.get("bytecode_segment_lengths").filter(|list| !list.is_null());
    let covered = segments.map(words);
    let class: CasmContractClass = serde_json::from_value(class).context("not a compiled class")?;
    ensure!(
        class.prime == Felt252::prime(),
        "its prime is {:#x}, not the one of Starknet",
        class.prime
    );
    // The library ends with a panic for other lengths.
    ensure!(
        covered.is_none_or(|sum| sum == u64::try_from(class.bytecode.len()).ok()),
        "its segment lengths do not add up to its {} words",
        class.bytecode.len()
    );
    let text = |hash: Felt252| format!("{hash:#066x}");
    Ok(CompiledHash {
        blake2s: text(class.compiled_class_hash()),
        poseidon: text(class.legacy_compiled_class_hash()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const PRIME: &str = "0x800000000000011000000000000000000000000000000000000000000000001";

    fn class(prime: &str, segments: &Value, hints: &Value) -> Vec<u8> {
        let points = json!({ "EXTERNAL": [{ "selector": "0x1", "offset": 0, "builtins": ["range_check"] }],
            "L1_HANDLER": [], "CONSTRUCTOR": [] });
        json!({ "prime": prime, "compiler_version": "2.22.0", "bytecode": ["0x1", "0x2", "0x3"],
            "bytecode_segment_lengths": segments, "hints": hints, "entry_points_by_type": points })
        .to_string()
        .into_bytes()
    }

    #[test]
    fn segments_count_and_hints_do_not() -> Result<()> {
        let usual = compiled_class_hash(&class(PRIME, &json!([1, 2]), &json!([])))?;
        assert_ne!(usual.blake2s, usual.poseidon);
        // A node can write a hint that the library does not read.
        let hints = json!([[0, [{ "Unknown": { "x": -1 } }]]]);
        assert_eq!(usual, compiled_class_hash(&class(PRIME, &json!([1, 2]), &hints))?);
        for other in [json!([2, 1]), json!([3]), json!(3)] {
            assert_ne!(usual, compiled_class_hash(&class(PRIME, &other, &json!([])))?);
        }
        Ok(())
    }

    #[test]
    fn a_broken_class_has_no_hash() {
        let refused = |prime: &str, segments: Value| {
            let result = compiled_class_hash(&class(prime, &segments, &json!([])));
            result.expect_err("a hash").to_string()
        };
        assert!(refused("0x65", json!([1, 2])).contains("its prime is 0x65"));
        assert!(refused(PRIME, json!([1, 1])).contains("do not add up to its 3 words"));
        assert!(refused(PRIME, json!([usize::MAX, 4])).contains("do not add up"));
        assert!(compiled_class_hash(b"[]").is_err());
    }
}
