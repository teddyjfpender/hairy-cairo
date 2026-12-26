//! Write compiler outputs only after every one has been computed and staged.
//! Each rename replaces a single file. Platforms without multi-file transactions
//! can still observe individual renames if the process is interrupted.

use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::{Context, Result, bail, ensure};

pub(crate) type Artifact = (PathBuf, Vec<u8>);

#[derive(Default)]
struct Inputs {
    names: BTreeSet<PathBuf>,
    #[cfg(unix)]
    files: BTreeSet<(u64, u64)>,
}

impl Inputs {
    /// Remember canonical names as well as device/inode pairs. The latter
    /// detect hard links that canonicalization cannot resolve.
    fn insert(&mut self, path: &Path) -> Result<bool> {
        #[cfg(unix)]
        if path.try_exists()? {
            use std::os::unix::fs::MetadataExt;
            let meta = fs::metadata(path)?;
            if !self.files.insert((meta.dev(), meta.ino())) {
                return Ok(false);
            }
        }
        Ok(self.names.insert(path.to_owned()))
    }
}

fn destination(path: &Path) -> Result<PathBuf> {
    match path.symlink_metadata() {
        Ok(_) => {
            let normalized = path.canonicalize()?;
            let meta = normalized.metadata()?;
            ensure!(meta.is_file(), "expected a regular file");
            ensure!(!meta.permissions().readonly(), "output is read-only");
            Ok(normalized)
        }
        Err(e) if e.kind() == ErrorKind::NotFound => {
            let name = path.file_name().context("missing output name")?;
            let parent = std::path::absolute(path)?
                .parent()
                .context("missing output directory")?
                .canonicalize()?;
            ensure!(parent.is_dir(), "parent is not a directory");
            Ok(parent.join(name))
        }
        Err(e) => Err(e.into()),
    }
}

struct Pending {
    tmp: PathBuf,
    dst: PathBuf,
    published: bool,
    backup: Option<PathBuf>,
}

impl Drop for Pending {
    fn drop(&mut self) {
        if !self.published {
            let _ = fs::remove_file(&self.tmp);
        }
        if let Some(path) = &self.backup {
            let _ = fs::remove_file(path);
        }
    }
}

impl Pending {
    fn stage(dst: PathBuf, data: &[u8]) -> Result<Self> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        for _ in 0..128 {
            let num = SERIAL.fetch_add(1, Ordering::Relaxed);
            let tmp = dst.with_file_name(format!(".hc-{}-{num}.tmp", std::process::id()));
            if tmp == dst {
                continue;
            }
            let mut file = match File::create_new(&tmp) {
                Ok(file) => file,
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e.into()),
            };
            let pending = Self { tmp, dst, published: false, backup: None };
            if pending.dst.try_exists()? {
                file.set_permissions(pending.dst.metadata()?.permissions())?;
            }
            file.write_all(data)?;
            file.flush()?;
            return Ok(pending);
        }
        bail!("unable to reserve a temporary output")
    }

    // Keep the old directory entry available until the last rename succeeds.
    fn save(&mut self) -> Result<()> {
        if self.dst.try_exists()? {
            let backup = self.tmp.with_extension("bak");
            if fs::hard_link(&self.dst, &backup).is_err() {
                let mut old = File::open(&self.dst)?;
                let mut copy = File::create_new(&backup)?;
                self.backup = Some(backup);
                copy.set_permissions(old.metadata()?.permissions())?;
                std::io::copy(&mut old, &mut copy)?;
            } else {
                self.backup = Some(backup);
            }
        }
        Ok(())
    }

    fn restore(&mut self) -> Result<()> {
        if let Some(path) = self.backup.take() {
            // Leave the backup intact if restoring it failed.
            fs::rename(&path, &self.dst).with_context(|| {
                format!("restoring {} from {}", self.dst.display(), path.display())
            })?;
        } else {
            fs::remove_file(&self.dst)
                .with_context(|| format!("removing {}", self.dst.display()))?;
        }
        Ok(())
    }

    fn publish(&mut self) -> Result<()> {
        fs::rename(&self.tmp, &self.dst)
            .with_context(|| format!("publishing {}", self.dst.display()))?;
        self.published = true;
        Ok(())
    }
}

/// Existing source files and project manifests within the input project are protected, because the
/// upstream bridge does not expose its loaded module list.
fn project_input(root: &Path, dst: &Path) -> bool {
    dst.starts_with(root) && is_source(dst)
}

fn is_source(path: &Path) -> bool {
    path.extension().is_some_and(|x| x == "cairo" || x == "lean")
        || matches!(
            path.file_name().and_then(|x| x.to_str()),
            Some("Scarb.toml" | "Scarb.lock" | "cairo_project.toml")
        )
}

/// Write the files of a report. They replace no input and nobody's source: a program can have modules and
/// packages anywhere, and a command that failed early does not know them.
pub(crate) fn reports(inputs: &[PathBuf], files: Vec<Artifact>) -> Result<()> {
    for (path, _) in &files {
        let real = path.canonicalize();
        let source = path.exists() && (is_source(path) || real.is_ok_and(|real| is_source(&real)));
        ensure!(!source, "a report would replace a source file: {}", path.display());
    }
    write(inputs, files, &[])
}

pub(crate) fn write(
    sources: &[PathBuf],
    artifacts: Vec<Artifact>,
    projects: &[&Path],
) -> Result<()> {
    let mut seen = Inputs::default();
    for src in sources {
        let name = src.canonicalize().with_context(|| format!("opening {}", src.display()))?;
        seen.insert(&name)?;
    }
    let roots = projects.iter().map(|dir| dir.canonicalize()).collect::<Result<Vec<_>, _>>()?;
    let mut files = Vec::with_capacity(artifacts.len());
    for (path, data) in artifacts {
        let dst = destination(&path).with_context(|| format!("output {}", path.display()))?;
        ensure!(
            !dst.try_exists()? || !roots.iter().any(|dir| project_input(dir, &dst)),
            "output would replace a project input: {}",
            path.display()
        );
        ensure!(seen.insert(&dst)?, "overlapping input or output: {}", path.display());
        files.push((dst, data));
    }
    let mut pending = Vec::with_capacity(files.len());
    for (dst, bytes) in files {
        let name = dst.display().to_string();
        pending.push(Pending::stage(dst, &bytes).with_context(|| format!("staging {name}"))?);
    }
    install(&mut pending)
}

fn install(pending: &mut [Pending]) -> Result<()> {
    for p in pending.iter_mut().rev().skip(1) {
        p.save().with_context(|| format!("saving {}", p.dst.display()))?;
    }
    for i in 0..pending.len() {
        if let Err(reason) = pending[i].publish() {
            let mut error = reason;
            for earlier in pending[..i].iter_mut().rev() {
                if let Err(rollback) = earlier.restore() {
                    error = error.context(format!("rollback failed: {rollback:#}"));
                }
            }
            return Err(error);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;

    #[test]
    fn a_report_replaces_no_source() -> Result<()> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        for name in
            ["module.cairo", "proof.lean", "Scarb.toml", "Scarb.lock", "input.json", "old.json"]
        {
            fs::write(scratch.path(name), "keep")?;
        }
        std::os::unix::fs::symlink(scratch.path("module.cairo"), scratch.path("link.json"))?;
        let inputs = [scratch.path("input.json")];
        let report = |name: &str| reports(&inputs, vec![(scratch.path(name), b"new".to_vec())]);
        for name in
            ["module.cairo", "proof.lean", "Scarb.toml", "Scarb.lock", "input.json", "link.json"]
        {
            assert!(report(name).is_err(), "{name}");
        }
        for name in ["module.cairo", "proof.lean", "Scarb.toml", "Scarb.lock", "input.json"] {
            assert_eq!(fs::read(scratch.path(name))?, b"keep", "{name}");
        }
        for name in ["old.json", "fresh.json"] {
            report(name)?;
            assert_eq!(fs::read(scratch.path(name))?, b"new", "{name}");
        }
        Ok(())
    }

    #[test]
    fn restore_after_a_late_rename_failure() -> Result<()> {
        let root = std::env::temp_dir().join(format!("hc-publish-test-{}", std::process::id()));
        fs::create_dir(&root)?;
        let old = root.join("existing");
        let new = root.join("fresh");
        let invalid = root.join("late");
        fs::write(&old, b"keep")?;
        {
            let mut outputs = [
                Pending::stage(old.clone(), b"replacement")?,
                Pending::stage(new.clone(), b"created")?,
                Pending::stage(invalid.clone(), b"never")?,
            ];
            fs::create_dir(&invalid)?;
            assert!(install(&mut outputs).is_err());
            assert_eq!(fs::read(&old)?, b"keep");
            assert!(!new.exists());
        }
        fs::remove_dir(invalid)?;
        fs::remove_file(old)?;
        fs::remove_dir(root)?;
        Ok(())
    }
}
