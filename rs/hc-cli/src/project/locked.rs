//! Scarb 2.19 and 2.22 resolve offline but update the workspace lock even
//! for metadata. Ask for the workspace without resolving dependencies, then
//! resolve a private copy. No write to the consumer's lock is required.
use std::fs;
use std::path::Path;

use anyhow::{Context, Result, ensure};
use serde_json::Value;

use super::graph::string;
use crate::scratch::Scratch;

fn stage(dir: &Path, out: &Path) -> Result<()> {
    fs::create_dir_all(out)?;
    for entry in fs::read_dir(dir)? {
        let file = entry?;
        let name = file.file_name();
        let path = file.path();
        let destination = out.join(&name);
        let kind = file.file_type()?;
        if kind.is_dir() {
            if !matches!(name.to_str(), Some(".git" | "target" | "node_modules")) {
                stage(&path, &destination)?;
            }
        } else if matches!(name.to_str(), Some("Scarb.toml" | "Scarb.lock" | "config.toml"))
            || path.extension().is_some_and(|ext| ext == "cairo")
        {
            ensure!(kind.is_file(), "unsupported linked input {}", path.display());
            fs::copy(path, destination)?;
        }
    }
    Ok(())
}

// Source IDs (including file URLs) are opaque join keys. Keep them intact
// across all metadata tables. Rebase only the paths opened by the driver.
fn rebase(value: &mut Value, staged: &Path, root: &Path) {
    match value {
        Value::Object(map) => {
            for (key, v) in map {
                if matches!(key.as_str(), "source_path" | "manifest_path" | "root")
                    && let Some(text) = v.as_str()
                    && let Ok(suffix) = Path::new(text).strip_prefix(staged)
                {
                    *v = Value::String(root.join(suffix).to_string_lossy().into_owned());
                } else {
                    rebase(v, staged, root);
                }
            }
        }
        Value::Array(xs) => {
            for x in xs {
                rebase(x, staged, root);
            }
        }
        _ => {}
    }
}

pub(super) fn resolve(
    manifest: &Path,
    no_deps: &Value,
    read: impl FnOnce(&Path) -> Result<Value>,
) -> Result<Value> {
    let root = Path::new(string(&no_deps["workspace"], "root")?).canonicalize()?;
    let relative = manifest.strip_prefix(&root).context("manifest outside locked workspace")?;
    let lock = root.join("Scarb.lock");
    ensure!(
        lock.symlink_metadata().is_ok_and(|meta| meta.is_file()),
        "--locked requires an existing regular Scarb.lock"
    );
    let expected = fs::read(&lock)?;
    let scratch = Scratch::new(&std::env::temp_dir())?;
    let copy = scratch.path("").canonicalize()?.join("workspace");
    ensure!(!copy.starts_with(&root), "scratch directory inside locked workspace");
    stage(&root, &copy)?;
    let copy = copy.canonicalize()?;
    let mut result = read(&copy.join(relative))?;
    ensure!(
        fs::read(copy.join("Scarb.lock"))? == expected && fs::read(lock)? == expected,
        "--locked requires an up-to-date Scarb.lock"
    );
    rebase(&mut result, &copy, &root);
    Ok(result)
}
