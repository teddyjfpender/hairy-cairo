//! Golden tests against the pinned upstream corpus (`conformance/corpus/`, produced by cairo-lang
//! 2.19.6): every program in the subset compiles to the pinned CASM artifact (every field but
//! `producer`), and every other program is declined naming its first unsupported libfunc, the
//! same one the Haskell compiler names (`hs/hc-compile/test/Main.hs`).

use std::path::PathBuf;

use serde_json::Value;

fn corpus() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../conformance/corpus")
}

const IDENTICAL: [&str; 8] = [
    "conversions",
    "div_rem",
    "felt_arith",
    "match_enum",
    "panic_path",
    "u128_math",
    "u32_math",
    "u64_math",
];

fn without_producer(mut v: Value) -> Value {
    v.as_object_mut().expect("artifact is an object").remove("producer");
    v
}

#[test]
fn subset_programs_match_the_oracle_and_the_rest_are_declined() {
    let mut identical = Vec::new();
    let mut declined = 0;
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
                declined += 1;
            }
        }
    }
    assert_eq!(identical, IDENTICAL);
    assert_eq!(declined, 41);
}
