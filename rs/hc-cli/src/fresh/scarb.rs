//! The Scarb that builds a project once more: its compiler, and what it writes into the project.

use std::fs::{self, FileTimes};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

use serde_json::Value;

use super::{PROGRAM, changed};
use crate::{process, tool};

/// Scarb prints its versions at once, but a version manager can come first.
const PATIENCE: Duration = Duration::from_secs(60);

pub(super) fn program() -> PathBuf {
    tool("HC_SCARB", "scarb")
}

/// The program as a word of a command line for a message.
pub(super) fn command() -> String {
    process::word(&program().display().to_string())
}

/// The Cairo version of the Scarb that runs in this project. A version manager can choose one for each
/// directory.
pub(super) fn compiler(root: &Path) -> Option<String> {
    let mut command = Command::new(program());
    let run = process::bounded(command.current_dir(root).arg("--version"), PATIENCE).ok()?;
    named(&String::from_utf8_lossy(&run.stdout))
}

/// The version in the line `cairo: 2.22.0 (...)`. A class has no name of a candidate, such as `-rc.1`.
fn named(text: &str) -> Option<String> {
    let line = text.lines().find_map(|line| line.trim().strip_prefix("cairo:"))?;
    let version = line.split_whitespace().next()?.split(['-', '+']).next()?;
    Some(version.to_owned())
}

/// The Cairo version that a class names.
pub(super) fn made_with(bytes: &[u8]) -> Option<String> {
    let class: Value = serde_json::from_slice(bytes).ok()?;
    let [_, compiler] = hc_sierra::class_versions(class.get(PROGRAM[0])?).ok()?;
    Some(compiler)
}

/// The files `Scarb.lock` of a project. Scarb makes or writes them with each build and has no option against
/// it. This puts them back as they were.
pub(super) struct Locks(Vec<Lock>);

struct Lock {
    path: PathBuf,
    /// Content and time. None if there was no file.
    before: Option<(Vec<u8>, Option<SystemTime>)>,
}

impl Locks {
    /// The project can be a member of a workspace in a directory above.
    pub(super) fn keep(root: &Path) -> Self {
        let projects = root.ancestors().filter(|root| root.join("Scarb.toml").is_file());
        Self(projects.filter_map(|root| Lock::of(root.join("Scarb.lock"))).collect())
    }
}

impl Lock {
    /// Nothing, if there is a file that cannot be read. It could not be put back.
    fn of(path: PathBuf) -> Option<Self> {
        let before = match fs::read(&path) {
            Ok(bytes) => Some((bytes, changed(&path))),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(_) => return None,
        };
        Some(Self { path, before })
    }

    fn restore(&self) -> std::io::Result<()> {
        let now = changed(&self.path);
        let Some((bytes, time)) = &self.before else {
            return if now.is_some() { fs::remove_file(&self.path) } else { Ok(()) };
        };
        if now == *time {
            return Ok(());
        }
        if fs::read(&self.path).ok().as_ref() != Some(bytes) {
            fs::write(&self.path, bytes)?;
        }
        match time {
            Some(time) => fs::File::options()
                .write(true)
                .open(&self.path)?
                .set_times(FileTimes::new().set_modified(*time)),
            None => Ok(()),
        }
    }
}

impl Drop for Locks {
    fn drop(&mut self) {
        for lock in &self.0 {
            if let Err(error) = lock.restore() {
                eprintln!("warning: Scarb changed {}: {error}", lock.path.display());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use anyhow::Result;

    use super::*;
    use crate::scratch::Scratch;

    #[test]
    fn the_compiler_is_in_the_version_text() {
        let text =
            |cairo: &str| format!("scarb 2.99.0 (e6 2026-04-21)\ncairo: {cairo}\nsierra: 1.8.0\n");
        for (cairo, version) in [
            ("2.18.0 (https://crates.io/x)", Some("2.18.0")),
            ("2.12.0-rc.1", Some("2.12.0")),
            ("", None),
        ] {
            assert_eq!(named(&text(cairo)).as_deref(), version);
        }
        let class = br#"{"sierra_program":["0x1","0xa","0x0","0x2","0x16","0x0"]}"#;
        assert_eq!(made_with(class).as_deref(), Some("2.22.0"));
        assert_eq!(made_with(b"{}"), None);
    }

    #[test]
    fn a_build_leaves_the_lock_files_as_they_were() -> Result<()> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let (outer, inner) = (scratch.path("work"), scratch.path("work/member"));
        fs::create_dir_all(&inner)?;
        fs::write(outer.join("Scarb.toml"), "[workspace]\n")?;
        fs::write(inner.join("Scarb.toml"), "[package]\n")?;
        let lock = outer.join("Scarb.lock");
        fs::write(&lock, "version = 1\n")?;
        let old = SystemTime::now() - Duration::from_secs(100);
        fs::File::options().write(true).open(&lock)?.set_modified(old)?;
        let time = changed(&lock);
        for text in ["version = 1\n", "version = 2\n"] {
            let kept = Locks::keep(&inner);
            fs::write(&lock, text)?;
            fs::write(inner.join("Scarb.lock"), text)?;
            drop(kept);
            assert_eq!(fs::read_to_string(&lock)?, "version = 1\n");
            assert_eq!(changed(&lock), time);
            assert!(!inner.join("Scarb.lock").exists());
        }
        Ok(())
    }
}
