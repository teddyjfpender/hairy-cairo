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
const DECLINED: [(&str, &str); 3] = [
    ("circuit_modmul", "try_into_circuit_modulus"),
    ("dict_entry", "felt252_dict_new"),
    ("dict_felt", "felt252_dict_new"),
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
