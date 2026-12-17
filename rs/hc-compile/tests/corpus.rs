//! Golden tests against the pinned upstream corpus (`conformance/corpus/`, produced by cairo-lang
//! 2.19.6): every program in the subset compiles to the pinned CASM artifact (every field but
//! `producer`), and every other program is declined naming its first unsupported libfunc, the
//! same one the Haskell compiler names (`hs/hc-compile/test/Main.hs`). `IDENTICAL` is the Rust row
//! of `conformance/expected-support.json`.

use std::path::PathBuf;

use serde_json::Value;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance/corpus")
}

const IDENTICAL: [&str; 42] = [
    "array_ops",
    "bitwise_ops",
    "bitwise_u256",
    "byte_array",
    "bytes31_ops",
    "closures",
    "conversions",
    "div_rem",
    "enum_payloads",
    "felt_arith",
    "felt_compare",
    "felt_div",
    "generics_traits",
    "hash_mix",
    "i128_math",
    "i8_math",
    "insertion_sort",
    "loop_break",
    "loop_sum",
    "match_enum",
    "mutual_recursion",
    "nested_arrays",
    "nullable_box",
    "option_result",
    "panic_message",
    "panic_path",
    "pedersen_hash",
    "poseidon_hash",
    "recursion_fib",
    "shifts_pow2",
    "span_slice",
    "struct_option",
    "tuple_struct",
    "u128_math",
    "u16_math",
    "u256_divmod",
    "u256_math",
    "u32_math",
    "u512_divmod",
    "u64_math",
    "u8_math",
    "wide_mul",
];

/// Programs outside the subset and the first unsupported libfunc each names.
const DECLINED: [(&str, &str); 7] = [
    ("circuit_modmul", "try_into_circuit_modulus"),
    ("dict_entry", "felt252_dict_new"),
    ("dict_felt", "felt252_dict_new"),
    ("ec_ops", "ec_point_try_new_nz"),
    ("integer_sqrt", "u64_sqrt"),
    ("keccak_u256", "keccak_syscall"),
    ("sha256_words", "sha256_state_handle_init"),
];

fn without_producer(mut v: Value) -> Value {
    v.as_object_mut().expect("artifact is an object").remove("producer");
    v
}

#[test]
fn subset_programs_match_the_oracle_and_the_rest_are_declined() {
    let mut identical = Vec::new();
    let mut declined = Vec::new();
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(corpus())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    for dir in dirs {
        let name = dir.file_name().unwrap().to_str().unwrap().to_owned();
        let bytes = std::fs::read(dir.join("program.sierra.json")).unwrap();
        match hc_compile::compile_sierra_json(&bytes) {
            Ok((_, compiled)) => {
                let ours = hc_compile::certificate::casm_artifact(&compiled, "test").unwrap();
                let pinned: Value =
                    serde_json::from_slice(&std::fs::read(dir.join("program.casm.json")).unwrap())
                        .unwrap();
                assert_eq!(without_producer(ours), without_producer(pinned), "{name}");
                identical.push(name);
            }
            Err(e) => {
                assert!(e.is_unsupported(), "{name}: {e}");
                declined.push((name, e.to_string()));
            }
        }
    }
    assert_eq!(identical, IDENTICAL);
    let first: Vec<(&str, &str)> = declined
        .iter()
        .map(|(n, e)| (n.as_str(), e.split(' ').nth(2).unwrap_or_default()))
        .collect();
    assert_eq!(first, DECLINED);
}
