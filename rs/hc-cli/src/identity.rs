//! Which files a report is about, and which programs made it. A reader who signs a report needs both.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread::JoinHandle;

use anyhow::{Context, Result, ensure};
use hc_core::sha256_hex;
use serde_json::{Value, json};

use crate::summary::{code, plain, table};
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

/// Reject directories and skip non-executable files when searching PATH.
fn executable(path: &Path) -> bool {
    let Ok(metadata) = path.metadata() else { return false };
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if metadata.permissions().mode() & 0o111 == 0 {
            return false;
        }
    }
    metadata.is_file()
}

fn program(command: PathBuf) -> Option<PathBuf> {
    if command.components().count() > 1 {
        return executable(&command).then_some(command);
    }
    let paths = std::env::var_os("PATH")?;
    std::env::split_paths(&paths).map(|dir| dir.join(&command)).find(|path| executable(path))
}

/// Use the same resolution as execution. A diagnostic inventory additionally covers the runner,
/// which takes no part in `certify` and must not appear among the programs making its report.
fn inventory(diagnostic: bool) -> Value {
    let mut files = vec![
        ("hc", std::env::current_exe().ok()),
        ("hc-check", program(tool("HC_CHECK", "hc-check"))),
        ("hc-oracle", program(oracle())),
    ];
    if diagnostic {
        files.push(("o2-run", program(tool("O2_RUN", "o2-run"))));
    }
    let mut programs: Vec<Value> = files
        .into_iter()
        .map(|(name, path)| {
            let bytes = path.as_ref().and_then(|p| std::fs::read(p).ok());
            let sha256 = bytes.as_deref().map(sha256_hex);
            let mut row = json!({ "name": name, "sha256": sha256 });
            if diagnostic {
                row["available"] = json!(path.is_some());
                row["path"] = json!(path.as_deref().and_then(Path::to_str));
            }
            row
        })
        .collect();
    programs[0]["version"] = json!(env!("CARGO_PKG_VERSION"));
    programs[0]["commit"] = json!(COMMIT);
    Value::Array(programs)
}

/// Digests of the programs behind a report, which another thread computes. They are large.
pub(crate) fn tools() -> JoinHandle<Value> {
    std::thread::spawn(|| inventory(false))
}

/// The CLI can attempt a check even when local tools are missing. Discovery issues no receipt.
pub(crate) fn version(include_tools: bool) -> Value {
    let mut result = json!({
        "format": "hc-version/v1",
        "version": env!("CARGO_PKG_VERSION"),
        "commit": COMMIT,
        "cairo": [hc_core::CairoTarget::DEFAULT.version()],
        "certify": crate::certify::capabilities(),
        "error_format": crate::problem::FORMAT,
    });
    if include_tools {
        result["programs"] = inventory(true);
    }
    result
}

/// The class files of a report about two versions, for a summary that other people read. The paths are only
/// in the full report, because they belong to one computer.
pub(crate) fn files(classes: &Value) -> String {
    let mut rows = Vec::new();
    for class in classes.as_array().into_iter().flatten() {
        for side in ["old", "new"] {
            let identity = &class["identity"][side];
            if identity.is_null() {
                continue;
            }
            let name = format!("{side} {}", code(class["name"].as_str().unwrap_or_default()));
            let hash = identity["class_hash"].as_str().map_or_else(|| "not known".to_owned(), code);
            let digest = code(identity["file_sha256"].as_str().unwrap_or("not known"));
            rows.push(vec![name, hash, digest]);
        }
    }
    if rows.is_empty() {
        return String::new();
    }
    table(&["Compared", "Class hash", "SHA-256 of the file"], &rows) + "\n"
}

/// The programs behind a report in one line of such a summary.
pub(crate) fn line(tools: &Value) -> String {
    let programs = tools.as_array().into_iter().flatten().map(|row| {
        let name = plain(row["name"].as_str().unwrap_or_default());
        let digest = code(row["sha256"].as_str().unwrap_or("not known"));
        let made = row["version"].as_str().map_or_else(String::new, |version| {
            let commit = row["commit"].as_str().unwrap_or("unknown");
            format!(" {} (commit {})", plain(version), plain(commit))
        });
        format!("{name}{made} with SHA-256 {digest}")
    });
    format!("Made by {}.\n", programs.collect::<Vec<_>>().join(", "))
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
