//! Which files a report is about, and which programs made it. A reader who signs a report needs both.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread::JoinHandle;

use anyhow::{Context, Result, ensure};
use hc_core::sha256_hex;
use serde_json::{Value, json};

use crate::{oracle, process, tool};

/// The commit of the sources, if the build knew it. `make install` sets this variable.
const COMMIT: Option<&str> = option_env!("HC_COMMIT");

/// The commit for a reader.
pub(crate) fn commit() -> &'static str {
    COMMIT.unwrap_or("unknown")
}

/// The hash by which Starknet knows the class in a file with these bytes. A class without an ABI has none.
pub(crate) fn hash(path: &Path, bytes: &[u8]) -> Result<Option<String>> {
    let run = process::output(Command::new(oracle()).arg("class-hash").arg(path))
        .context("cannot run hc-oracle (set HC_ORACLE)")?;
    ensure!(
        run.status.success(),
        "{}: {}",
        path.display(),
        String::from_utf8_lossy(&run.stderr).trim()
    );
    let text = String::from_utf8(run.stdout).context("hc-oracle wrote no class hash")?;
    let hash = Some(text.trim()).filter(|text| *text != "none");
    ensure!(hash.is_none_or(|hash| hash.starts_with("0x")), "hc-oracle wrote no class hash");
    ensure!(std::fs::read(path)? == bytes, "{} changed while it was read", path.display());
    Ok(hash.map(str::to_owned))
}

/// The digest of a class file, and the hash of the class.
pub(crate) fn class(path: &Path, bytes: &[u8]) -> Result<Value> {
    Ok(json!({ "class_hash": hash(path, bytes)?, "file_sha256": sha256_hex(bytes) }))
}

/// The file that the system starts for this command.
fn program(command: PathBuf) -> Option<PathBuf> {
    if command.components().count() > 1 {
        return Some(command);
    }
    let paths = std::env::var_os("PATH")?;
    std::env::split_paths(&paths).map(|dir| dir.join(&command)).find(|path| path.is_file())
}

/// Digests of the programs behind a report, which another thread computes. They are large.
pub(crate) fn tools() -> JoinHandle<Value> {
    std::thread::spawn(|| {
        let files = [
            ("hc", std::env::current_exe().ok()),
            ("hc-check", program(tool("HC_CHECK", "hc-check"))),
            ("hc-oracle", program(oracle())),
        ];
        let digest = |path: Option<PathBuf>| Some(sha256_hex(&std::fs::read(path?).ok()?));
        let mut programs: Vec<Value> = files
            .into_iter()
            .map(|(name, path)| json!({ "name": name, "sha256": digest(path) }))
            .collect();
        // Only this program knows its commit. The digests of the others say what ran.
        programs[0]["version"] = json!(env!("CARGO_PKG_VERSION"));
        programs[0]["commit"] = json!(COMMIT);
        Value::Array(programs)
    })
}

/// The lines about the programs for a reader.
pub(crate) fn text(tools: &Value) -> String {
    let mut out = String::from("Programs that made this report\n");
    for row in tools.as_array().into_iter().flatten() {
        let name = row["name"].as_str().unwrap_or_default();
        let digest = row["sha256"].as_str().unwrap_or("not known");
        let version = row["version"].as_str().map(|version| {
            format!(" (version {version}, commit {})", row["commit"].as_str().unwrap_or("unknown"))
        });
        let version = version.unwrap_or_default();
        let _ = writeln!(out, "  {name:<9} sha256 {digest}{version}");
    }
    out
}
