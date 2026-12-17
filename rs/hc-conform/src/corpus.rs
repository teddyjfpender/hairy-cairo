//! The pinned upstream corpus: one directory per program under `conformance/corpus/`.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow};
use hc_core::sha256_hex;
use hc_oracle::{casm, compile, corelib, run, sierra};

/// Source file name inside each program directory.
pub const SOURCE: &str = "program.cairo";
/// Sierra JSON artifact.
pub const SIERRA_JSON: &str = "program.sierra.json";
/// Sierra text artifact.
pub const SIERRA_TEXT: &str = "program.sierra";
/// CASM artifact.
pub const CASM_JSON: &str = "program.casm.json";
/// Run report.
pub const RUN_JSON: &str = "run.json";
/// Manifest file at the corpus root.
pub const MANIFEST: &str = "MANIFEST.sha256";
/// Provenance file at the corpus root.
pub const PROVENANCE: &str = "PROVENANCE.json";

/// The pinned files of one program, in manifest order.
const PINNED: [&str; 5] = [SOURCE, SIERRA_JSON, SIERRA_TEXT, CASM_JSON, RUN_JSON];

/// Program directories (those containing `program.cairo`), sorted by name.
pub fn programs(corpus: &Path) -> Result<Vec<PathBuf>> {
    let mut dirs = Vec::new();
    for entry in
        std::fs::read_dir(corpus).with_context(|| format!("reading {}", corpus.display()))?
    {
        let path = entry?.path();
        if path.join(SOURCE).is_file() {
            dirs.push(path);
        }
    }
    dirs.sort();
    Ok(dirs)
}

fn name(dir: &Path) -> Result<String> {
    dir.file_name()
        .and_then(|n| n.to_str())
        .map(str::to_owned)
        .ok_or_else(|| anyhow!("bad program directory {}", dir.display()))
}

/// The oracle's artifacts for one program, as `(file name, contents)`.
pub fn oracle_artifacts(dir: &Path) -> Result<Vec<(&'static str, String)>> {
    let corelib = corelib::resolve(None)?;
    let program = compile::cairo_to_sierra(&dir.join(SOURCE), &corelib)
        .with_context(|| format!("compiling {}", dir.display()))?;
    let artifact = casm::sierra_to_casm(&program)?;
    let report = run::run(&program, "::main", u64::try_from(artifact.bytecode.len())?)?;
    Ok(vec![
        (SIERRA_JSON, sierra::to_json(&program)?),
        (SIERRA_TEXT, program.to_string()),
        (CASM_JSON, serde_json::to_string_pretty(&artifact)? + "\n"),
        (RUN_JSON, serde_json::to_string_pretty(&report)? + "\n"),
    ])
}

/// `sha256  <program>/<file>` for every pinned file, sorted.
fn manifest(corpus: &Path) -> Result<String> {
    let mut out = String::new();
    for dir in programs(corpus)? {
        let name = name(&dir)?;
        for file in PINNED {
            let bytes =
                std::fs::read(dir.join(file)).with_context(|| format!("reading {name}/{file}"))?;
            writeln!(out, "{}  {name}/{file}", sha256_hex(&bytes))?;
        }
    }
    Ok(out)
}

fn provenance() -> Result<String> {
    let value = serde_json::json!({
        "oracle": format!("cairo-lang {}", hc_oracle::UPSTREAM_VERSION),
        "corelib_archive": corelib::CORELIB_ARCHIVE_URL,
        "corelib_archive_sha256": corelib::CORELIB_ARCHIVE_SHA256,
        "entry_point": "::main",
        "available_gas": run::AVAILABLE_GAS,
        "regenerate": "make pin-corpus",
    });
    Ok(serde_json::to_string_pretty(&value)? + "\n")
}

/// Writes every artifact, the manifest and the provenance record.
pub fn pin(corpus: &Path) -> Result<usize> {
    for dir in programs(corpus)? {
        for (file, contents) in oracle_artifacts(&dir)? {
            std::fs::write(dir.join(file), contents)?;
        }
        println!("pinned {}", name(&dir)?);
    }
    std::fs::write(corpus.join(MANIFEST), manifest(corpus)?)?;
    std::fs::write(corpus.join(PROVENANCE), provenance()?)?;
    Ok(0)
}

/// Every instruction word of a CASM artifact must decode and re-encode to itself.
fn check_encoding(name: &str, artifact: &casm::CasmArtifact) -> usize {
    let mut failures = 0;
    for placed in &artifact.instructions {
        let word = artifact.bytecode.get(placed.pc).and_then(|w| w.parse::<u128>().ok());
        let ok = word.is_some_and(|word| {
            hc_casm::decode(word)
                .is_ok_and(|i| hc_casm::encode(&i) == word && usize::from(i.size()) == placed.size)
        });
        if !ok {
            eprintln!(
                "{name}: instruction at pc {} does not round-trip ({})",
                placed.pc, placed.text
            );
            failures += 1;
        }
    }
    failures
}

/// Recomputes and compares everything. Returns the number of failures.
pub fn verify(corpus: &Path) -> Result<usize> {
    let mut failures = 0;
    let programs = programs(corpus)?;
    for dir in &programs {
        let name = name(dir)?;
        for (file, expected) in oracle_artifacts(dir)? {
            let pinned = std::fs::read_to_string(dir.join(file)).unwrap_or_default();
            if pinned != expected {
                eprintln!(
                    "{name}/{file}: differs from the oracle (run `make pin-corpus` and review)"
                );
                failures += 1;
            }
        }
        let artifact: casm::CasmArtifact =
            serde_json::from_str(&std::fs::read_to_string(dir.join(CASM_JSON))?)?;
        failures += check_encoding(&name, &artifact);
        println!("verified {name}: {} instructions", artifact.instructions.len());
    }
    let pinned_manifest = std::fs::read_to_string(corpus.join(MANIFEST)).unwrap_or_default();
    if pinned_manifest != manifest(corpus)? {
        eprintln!("{MANIFEST}: does not match the files on disk");
        failures += 1;
    }
    if std::fs::read_to_string(corpus.join(PROVENANCE)).unwrap_or_default() != provenance()? {
        eprintln!("{PROVENANCE}: stale");
        failures += 1;
    }
    println!("{} programs, {failures} failure(s)", programs.len());
    Ok(failures)
}
