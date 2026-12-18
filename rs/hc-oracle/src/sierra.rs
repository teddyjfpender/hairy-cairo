//! Reading and writing Sierra artifacts in upstream's JSON format.

use std::path::Path;

use anyhow::{Context, Result};
use cairo_lang_sierra::program::{Program, ProgramArtifact, VersionedProgram};

/// Serialises a program as upstream's versioned JSON artifact (no debug info).
pub fn to_json(program: &Program) -> Result<String> {
    let artifact = VersionedProgram::v1(ProgramArtifact::stripped(program.clone()));
    Ok(serde_json::to_string_pretty(&artifact)? + "\n")
}

/// Parses a versioned JSON Sierra artifact.
pub fn from_json_str(text: &str) -> Result<Program> {
    let versioned: VersionedProgram = serde_json::from_str(text).context("parsing Sierra JSON")?;
    Ok(versioned.into_v1()?.program)
}

/// Reads a versioned JSON Sierra artifact.
pub fn read_json(path: &Path) -> Result<Program> {
    let text =
        std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let versioned: VersionedProgram =
        serde_json::from_str(&text).with_context(|| format!("parsing {}", path.display()))?;
    Ok(versioned.into_v1()?.program)
}

/// Read a hand-written Sierra conformance case with the pinned upstream parser.
pub fn from_text(source: &str) -> Result<Program> {
    cairo_lang_sierra::ProgramParser::new()
        .parse(source)
        .map_err(|e| anyhow::anyhow!("parsing Sierra assembly: {e}"))
}
