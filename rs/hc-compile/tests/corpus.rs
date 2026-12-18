//! Golden tests against the pinned upstream corpus (`conformance/corpus/`, produced by cairo-lang
//! 2.19.6): every program in the subset compiles to the pinned CASM artifact (every field but
//! `producer`), and every other program is declined naming its first unsupported libfunc, the
//! same one the Haskell compiler names (`hs/hc-compile/test/Main.hs`). The programs that must be
//! identical are the Rust row of `conformance/expected-support.json`.

use std::path::PathBuf;

use serde_json::Value;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance/corpus")
}

/// The Rust row of `conformance/expected-support.json`, sorted.
fn expected_identical() -> Vec<String> {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance/expected-support.json");
    let v: Value = serde_json::from_slice(&std::fs::read(path).expect("expected-support.json"))
        .expect("expected-support.json is JSON");
    let mut names: Vec<String> = v["rust"]
        .as_array()
        .expect("a rust row")
        .iter()
        .map(|n| n.as_str().expect("a program name").to_owned())
        .collect();
    names.sort();
    names
}

/// Programs outside the subset and the first unsupported libfunc each names.
const DECLINED: [(&str, &str); 14] = [
    ("bounded_guarantees", "bounded_int_is_zero"),
    ("circuit_modmul", "try_into_circuit_modulus"),
    ("i128_ops", "i128_try_from_felt252"),
    ("sha512_block", "sha512_state_handle_init"),
    ("sint_ops", "i8_try_from_felt252"),
    ("sn_addresses", "contract_address_try_from_felt252"),
    ("sn_calls", "contract_address_const"),
    ("sn_cheatcode", "into_box"),
    ("sn_events", "emit_event_syscall"),
    ("sn_exec_info", "get_execution_info_syscall"),
    ("sn_secp256k1", "secp256k1_new_syscall"),
    ("sn_secp256r1", "secp256r1_new_syscall"),
    ("sn_storage", "storage_base_address_from_felt252"),
    ("u256_inv_mod", "u256_guarantee_inv_mod_n"),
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
    assert_eq!(identical, expected_identical());
    let first: Vec<(&str, &str)> = declined
        .iter()
        .map(|(n, e)| (n.as_str(), e.split(' ').nth(2).unwrap_or_default()))
        .collect();
    assert_eq!(first, DECLINED);
}

/// Under registry claims, every supported program's certificate equals `hc-oracle cert --claims
/// registry`'s byte for byte (the oracle and `hc-hs` claim from the same generated table,
/// `hc_core::claims`; `hs/hc-cert/test` runs `hc-check` on them). Pending, with a message, when
/// the oracle is not built.
#[test]
fn registry_claims_equal_the_oracles() {
    let oracle = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../target/release/hc-oracle");
    if !oracle.exists() {
        println!("PENDING: {} is not built; registry claims not compared", oracle.display());
        return;
    }
    let scratch = std::env::temp_dir().join(format!("hc-compile-registry-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).unwrap();
    let mut compared = 0;
    for name in expected_identical() {
        let sierra = corpus().join(&name).join("program.sierra.json");
        let (program, compiled) =
            hc_compile::compile_sierra_json(&std::fs::read(&sierra).unwrap()).unwrap();
        let ours = hc_compile::certificate::v1_with(
            &program,
            &compiled,
            hc_compile::certificate::Claims::Registry,
        )
        .unwrap();
        let theirs = scratch.join(format!("{name}.json"));
        let status = std::process::Command::new(&oracle)
            .args(["cert", "--claims", "registry", "-o"])
            .arg(&theirs)
            .arg(&sierra)
            .status()
            .unwrap();
        assert!(status.success(), "{name}: hc-oracle cert failed");
        let theirs = std::fs::read_to_string(&theirs).unwrap();
        assert_eq!(hc_core::to_canonical(&ours).unwrap() + "\n", theirs, "{name}");
        compared += 1;
    }
    std::fs::remove_dir_all(&scratch).ok();
    println!("{compared} registry-claims certificates equal the oracle's");
    assert_eq!(compared, expected_identical().len());
}
