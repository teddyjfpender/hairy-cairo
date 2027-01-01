//! `hc gas diff DIR --replace CONTRACT=FILE`: run the tests of a package with another class of a contract.
//!
//! The tests run in a copy of the package. Foundry starts Scarb there through a script, which puts the
//! other class in place of the one that Scarb made. Then the trace must name this file in each call of
//! the contract, so a class that Foundry did not take is an error.

use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::advise::{base, measure};
use super::project::{Call, Filter, Project};
use crate::problem::{Code, Problem};
use crate::scratch::Scratch;
use crate::{class, identity, process};

/// `Market=cheaper.contract_class.json`
#[derive(Clone, Debug)]
pub(super) struct Class {
    pub(super) contract: String,
    pub(super) file: PathBuf,
}

/// The value of `--replace`.
pub(super) fn class(text: &str) -> Result<Class, String> {
    let (contract, file) = text.split_once('=').ok_or("write CONTRACT=FILE")?;
    let plain = |c: char| c.is_ascii_alphanumeric() || c == '_';
    if contract.is_empty() || !contract.chars().all(plain) {
        return Err("write the name of the contract as in `mod`, without its path".into());
    }
    Ok(Class { contract: contract.into(), file: file.into() })
}

/// The program that Foundry starts in place of Scarb.
const SCRIPT: &str = "HC_REAL_SCARB";

/// A copy of a package, and the traces of its tests with the other classes.
pub(super) struct Run {
    /// Removes the copy at the end.
    _scratch: Scratch,
    pub(super) project: Project,
}

/// Foundry refuses a class without names for its debug information, and `class-repack` writes none.
/// Re-serializing a Value would sort object fields inside the ABI and change the
/// class hash. Preserve the bytes of every field except the missing debug names.
fn complete(bytes: &[u8]) -> Result<Vec<u8>> {
    use serde_json::value::RawValue;
    const DEBUG: &str = "sierra_program_debug_info";
    let mut fields: std::collections::BTreeMap<String, &RawValue> = serde_json::from_slice(bytes)?;
    if fields.get(DEBUG).is_some_and(|raw| raw.get() != "null") {
        return Ok(bytes.to_vec());
    }
    let names =
        serde_json::from_str(r#"{"type_names":[],"libfunc_names":[],"user_func_names":[]}"#)?;
    fields.insert(DEBUG.to_owned(), names);
    Ok(serde_json::to_vec(&fields)?)
}

/// The class that Scarb made is kept, so that the versions can be compared.
fn made(copy: &Path) -> PathBuf {
    copy.with_extension("made")
}

fn script(target: &Path, classes: &[(&Class, PathBuf)]) -> String {
    let word = |path: &Path| process::word(&path.display().to_string());
    let target = word(target);
    let mut out = format!("#!/bin/sh\n\"${SCRIPT}\" \"$@\"\nresult=$?\n");
    for (class, copy) in classes {
        // Foundry reads `package_test_Contract.test.contract_class.json`.
        let (name, made, copy) = (&class.contract, word(&made(copy)), word(copy));
        let _ = write!(
            out,
            "find {target} -name '*_{name}.test.contract_class.json' | while IFS= read -r file; do\n  \
             cmp -s \"$file\" {copy} || cp \"$file\" {made}\n  cp {copy} \"$file\"\ndone\n"
        );
    }
    out + "exit $result\n"
}

fn executable(path: &Path, text: &str) -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, text)?;
    Ok(fs::set_permissions(path, fs::Permissions::from_mode(0o700))?)
}

impl Run {
    pub(super) fn new(old: &Project, filter: &Filter, classes: &[Class]) -> Result<Self> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let mut copies = Vec::new();
        for (at, one) in classes.iter().enumerate() {
            let (bytes, _) = class::load(&one.file)?;
            let prepared = complete(&bytes)?;
            let copy = scratch.path(&format!("{at}.contract_class.json"));
            fs::write(&copy, &prepared)?;
            if bytes != prepared {
                ensure!(
                    identity::hash(&one.file, &bytes)? == identity::hash(&copy, &prepared)?,
                    "preparing debug names changed the class hash for {}",
                    one.contract
                );
            }
            copies.push((one, copy));
        }
        let (from, _) = base(old);
        let place = scratch.path("project");
        measure::copy(&from, &place).with_context(|| format!("copying {}", from.display()))?;
        let scarb = scratch.path("scarb");
        executable(&scarb, &script(&place, &copies))?;
        let real = std::env::var_os("SCARB").unwrap_or_else(|| "scarb".into());
        let profiles = old.profiles();
        let filter = Filter {
            run: true,
            release: profiles.iter().any(|name| name == "release"),
            env: vec![("SCARB".into(), scarb.into()), (SCRIPT.into(), real)],
            replaced: classes.iter().map(|one| one.contract.clone()).collect(),
            ..filter.clone()
        };
        let project = Project::read(&place.join(old.root.strip_prefix(&from)?), &filter)
            .context("the version with the class of --replace")?;
        let run = Self { _scratch: scratch, project };
        run.check(&copies)?;
        run.same_build(old, &copies)?;
        Ok(run)
    }

    /// Each call of a named contract ran the other class.
    fn check(&self, copies: &[(&Class, PathBuf)]) -> Result<()> {
        for (one, copy) in copies {
            let bytes = fs::read(copy)?;
            let mut calls = self.project.used();
            calls.retain(|(contract, _)| *contract == one.contract);
            ensure!(
                !calls.is_empty(),
                "no measured call runs a contract with the name {}, so its class did not run",
                one.contract
            );
            ensure!(
                calls.iter().all(|(_, path)| fs::read(path).is_ok_and(|other| other == bytes)),
                "Foundry ran the wrong class for the contract {}, so nothing was compared",
                one.contract
            );
        }
        Ok(())
    }

    /// The saved traces can come from another version of Scarb. Then the change has two reasons.
    fn same_build(&self, old: &Project, copies: &[(&Class, PathBuf)]) -> Result<()> {
        for (contract, path) in old.used() {
            let before = old.classes.get(path).and_then(|class| class.hash.clone());
            let replaced = copies.iter().find(|(one, _)| one.contract == contract);
            let after = if let Some((_, copy)) = replaced {
                identity::hash(&made(copy), &fs::read(made(copy))?)?
            } else {
                let used = self.project.used();
                let path = used.into_iter().find(|(name, _)| *name == contract);
                path.and_then(|(_, path)| self.project.classes.get(path)?.hash.clone())
            };
            if before.is_some() && after.is_some() && before != after {
                let reason = format!(
                    "Scarb made another class of {contract} this time, for example because its version \
                     changed, so --replace would not be the only reason for a change"
                );
                let next =
                    "add --run, which also runs the tests with the class of your source again";
                return Err(Problem::new(Code::StaleTraces, reason, next).into());
            }
        }
        Ok(())
    }

    /// What the report says about the other classes.
    pub(super) fn rows(&self, classes: &[Class], calls: &[Call]) -> Value {
        let row = |one: &Class| {
            let path = calls
                .iter()
                .filter(|call| call.key.contract == one.contract)
                .find_map(|call| call.class.as_ref());
            let hash = path.and_then(|path| self.project.classes.get(path)?.hash.clone());
            json!({"contract": one.contract, "file": one.file, "class_hash": hash})
        };
        classes.iter().map(row).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_a_class_option() {
        let one = class("Market=a b/c=d.json").unwrap();
        assert_eq!((one.contract.as_str(), one.file), ("Market", PathBuf::from("a b/c=d.json")));
        for wrong in ["Market", "=x.json", "lend::Market=x.json", "a'b=x"] {
            assert!(class(wrong).is_err(), "{wrong}");
        }
    }
}

#[cfg(test)]
mod replacement_tests {
    use super::*;
    #[test]
    fn completing_debug_names_preserves_abi_order() {
        let raw=br#"{"abi":[{"type":"impl","name":"book","interface_name":"x"}],"sierra_program_debug_info":null}"#;
        let prepared = complete(raw).unwrap();
        assert!(
            std::str::from_utf8(&prepared)
                .unwrap()
                .contains(r#"[{"type":"impl","name":"book","interface_name":"x"}]"#)
        );
        assert_eq!(complete(&prepared).unwrap(), prepared);
        let class: Value = serde_json::from_slice(&prepared).unwrap();
        assert_eq!(class["sierra_program_debug_info"]["user_func_names"], json!([]));
    }
}
