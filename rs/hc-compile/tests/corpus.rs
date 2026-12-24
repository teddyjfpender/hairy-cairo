//! Golden tests against the pinned upstream corpus (`conformance/corpus/`, produced by cairo-lang
//! 2.22.0). All corpus programs must match the oracle (every field but the producer).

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

fn without_producer(mut v: Value) -> Value {
    v.as_object_mut().expect("artifact is an object").remove("producer");
    v
}

#[test]
fn all_programs_match_the_oracle() {
    let mut identical = Vec::new();
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(corpus())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    for dir in dirs {
        let name = dir.file_name().unwrap().to_str().unwrap().to_owned();
        let bytes = std::fs::read(dir.join("program.sierra.json")).unwrap();
        let (_, compiled) =
            hc_compile::compile_sierra_json(&bytes).unwrap_or_else(|e| panic!("{name}: {e}"));
        let ours = hc_compile::certificate::casm_artifact(&compiled, "test").unwrap();
        let pinned: Value =
            serde_json::from_slice(&std::fs::read(dir.join("program.casm.json")).unwrap()).unwrap();
        assert_eq!(without_producer(ours), without_producer(pinned), "{name}");
        identical.push(name);
    }
    assert_eq!(identical, expected_identical());
}

#[test]
fn unknown_generic_is_refused_even_with_a_supported_debug_name() {
    let source = std::fs::read(corpus().join("circuit_modmul/program.sierra.json")).unwrap();
    let mut p: Value = serde_json::from_slice(&source).unwrap();
    let d = p["libfunc_declarations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|d| d["long_id"]["generic_id"] == "try_into_circuit_modulus")
        .unwrap();
    d["long_id"]["generic_id"] = "unknown_test_operation".into();
    let Err(err) = hc_compile::compile_sierra_json(&serde_json::to_vec(&p).unwrap()) else {
        panic!("unsupported operation was compiled")
    };
    assert!(err.is_unsupported());
    assert_eq!(
        err.to_string(),
        "unsupported libfunc unknown_test_operation (first declared as try_into_circuit_modulus)"
    );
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

/// Removing one store from each of two functions gives a fault in both, and the first one is what the
/// compiler reports.
#[test]
fn faults_of_several_functions() {
    let bytes = std::fs::read(corpus().join("amm_swap/program.sierra.json")).unwrap();
    let mut program = hc_sierra::parse_json(&bytes).unwrap();
    let costs = std::collections::BTreeMap::new();
    assert!(hc_compile::faults(&program, &costs).unwrap().is_empty());
    let mut entries: Vec<_> = program.functions.iter().map(|f| f.entry).collect();
    entries.sort_unstable();
    entries.push(program.statements.len());
    let mut broken = 0;
    for f in entries.windows(2) {
        // The values of the first return are no longer in place.
        let Some(at) = (f[0]..f[1])
            .find(|&i| matches!(program.statements[i], hc_sierra::Statement::Return(_)))
        else {
            continue;
        };
        if let hc_sierra::Statement::Return(vars) = &mut program.statements[at] {
            vars.push(hc_sierra::VarId(u64::MAX));
            broken += 1;
        }
    }
    let faults = hc_compile::faults(&program, &costs).unwrap();
    assert!(broken > 1 && faults.len() == broken, "{broken} broken functions, {faults:?}");
    let first = hc_compile::compile_with_entry_costs(&program, &costs).unwrap_err();
    let (row, why) = &faults[0];
    assert_eq!(
        first.to_string(),
        hc_compile::CompileError::Statement(*row, why.clone()).to_string()
    );
}
