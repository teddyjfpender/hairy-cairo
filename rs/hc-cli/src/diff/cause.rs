//! Why does everything differ? Two builds of the same source can have no entry point in common, if
//! the compiler or its settings are not the same. The answers are guesses from what the classes show.

use std::collections::BTreeSet;
use std::path::Path;

use hc_sierra::{SierraProgram, Statement};
use serde_json::{Value, json};

use super::class::Class;
use super::report::{difference, list};
use crate::report::Basis;

fn cause(name: &str, evidence: &str, next: &str) -> Value {
    json!({ "cause": name, "basis": Basis::Estimated.word(), "evidence": evidence, "next": next })
}

/// How often a program uses an operation.
fn uses(program: &SierraProgram, operation: &str) -> usize {
    let ids: BTreeSet<_> =
        program.libfuncs.iter().filter(|l| l.long.generic == operation).map(|l| l.id).collect();
    let calls = program.statements.iter().filter(|statement| match statement {
        Statement::Invoke(call) => ids.contains(&call.libfunc),
        Statement::Return(_) => false,
    });
    calls.count()
}

/// The directory that Scarb names after the build profile.
fn profile(path: &Path) -> Option<String> {
    let directory = path.canonicalize().ok()?;
    let directory = directory.parent()?;
    let target = directory.parent()?.file_name()?.to_string_lossy().contains("target");
    target.then(|| directory.file_name().map(|name| name.to_string_lossy().into_owned()))?
}

/// Reasons that lie in the build and not in the source.
fn build(old: &Class, new: &Class) -> Vec<Value> {
    let mut out = vec![];
    let ([_, a], [_, b]) = (&old.versions, &new.versions);
    if a != b {
        out.push(cause(
            "compiler version",
            &format!("the classes name Cairo {a} and {b}"),
            "build both versions with one compiler to see only the changes of the source",
        ));
    }
    let count = |class: &Class| class.program.sierra.functions.len();
    let (few, many) = (count(old).min(count(new)), count(old).max(count(new)));
    let profiles = (profile(&old.path), profile(&new.path));
    let other = profiles.0.is_some() && profiles.1.is_some() && profiles.0 != profiles.1;
    // Release builds put the code of most functions into their callers. Edits rarely do that.
    if other || (many >= 20 && many * 2 >= few * 3) {
        let place = match (other, profiles) {
            (true, (Some(a), Some(b))) => {
                format!(", and the files are in the directories {a} and {b}")
            }
            _ => String::new(),
        };
        let evidence = format!(
            "the old class has {} functions and the new one has {}{place}",
            count(old),
            count(new)
        );
        out.push(cause(
            "build profile",
            &evidence,
            "compare two files from the same profile, and with the same inlining-strategy in Scarb.toml",
        ));
    }
    let gas = |class: &Class| {
        let count = |name| uses(&class.program.sierra, name);
        count("withdraw_gas") + count("withdraw_gas_all") > 0
    };
    if gas(old) != gas(new) {
        let side = if gas(old) { "old" } else { "new" };
        out.push(cause(
            "gas setting",
            &format!("only the {side} class counts gas"),
            "use the same enable-gas in Scarb.toml",
        ));
    }
    out
}

/// Reasons that can explain why most entry points changed.
pub(super) fn all(old: &Class, new: &Class, rows: &[Value], functions: &Value) -> Vec<Value> {
    let one_side = |row: &&Value| matches!(row["result"].as_str(), Some("added" | "removed"));
    let common: Vec<&Value> = rows.iter().filter(|row| !one_side(row)).collect();
    let changed = common.iter().filter(|row| row["result"] == "changed").count();
    if changed * 2 <= common.len() {
        return vec![];
    }
    let mut out = build(old, new);
    if changed < common.len() || changed < 2 {
        return out;
    }
    // A difference that every entry point reaches.
    let shared = list(&common[0]["differences"]).find(|found| {
        common[1..]
            .iter()
            .all(|row| list(&row["differences"]).any(|other| other["new"] == found["new"]))
    });
    if let Some(found) = shared {
        out.push(cause(
            "shared code",
            &format!("all entry points reach {}", difference(found)),
            "look at this place first",
        ));
    }
    let changed = functions["changed"].as_array().map_or(&[][..], Vec::as_slice);
    let packages: BTreeSet<&str> =
        changed.iter().filter_map(|row| row["package"].as_str()).collect();
    if out.is_empty() && !changed.is_empty() && packages.len() == 1 {
        out.push(cause(
            "one package",
            &format!("all changed functions are in {}", packages.first().unwrap_or(&"")),
            "look at this package first, also at its version in Scarb.lock",
        ));
    }
    out
}
