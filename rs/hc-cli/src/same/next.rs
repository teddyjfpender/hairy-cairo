//! The next step after a comparison. A program reads it and nothing else, so it has the command to run
//! if there is one.

use std::fmt::Write;
use std::path::Path;

use serde_json::Value;

use super::{Options, is_empty, settled, signatures};
use crate::fresh;
use crate::process::word;

/// Entry points named in one sentence.
const SHOWN: usize = 3;
/// What a longer search tries, and for how many seconds.
const MORE: (usize, u64) = (100_000, 600);

fn names(rows: &[&Value]) -> Vec<String> {
    let name = |row: &&Value| row["name"].as_str().unwrap_or_default().to_owned();
    let mut names: Vec<String> = rows.iter().map(name).collect();
    names.sort_unstable();
    names.dedup();
    names
}

/// Some names for a sentence.
fn listed(rows: &[&Value]) -> String {
    let names = names(rows);
    let shown = names[..names.len().min(SHOWN)].join(", ");
    if names.len() > SHOWN {
        return format!("{shown} and {} more", names.len() - SHOWN);
    }
    shown
}

/// This command again for some entry points, with more options.
fn again(options: &Options, rows: &[&Value], more: &str) -> String {
    let path = |path: &Path| word(&path.display().to_string());
    let mut command = format!("hc same {} {}", path(&options.old), path(&options.new));
    for name in names(rows) {
        let _ = write!(command, " --entry {}", word(&name));
    }
    if options.ignore_reads {
        command += " --ignore-reads";
    }
    if options.ignore_panic_data {
        command += " --ignore-panic-data";
    }
    if let Some(list) = &options.expect {
        let _ = write!(command, " --expect {}", path(list));
    }
    command + more
}

/// The proof stopped because one version reads something that the other one does not read there.
fn reads(row: &Value) -> bool {
    let reason = row["obstacle"]["reason"].as_str().unwrap_or_default();
    ["storage_read_syscall", "get_execution_info"].iter().any(|read| reason.contains(read))
}

/// The search found nothing but other data in a panic, so the rest can still be the same.
fn only_panics(row: &Value) -> bool {
    let difference = &row["difference"];
    difference["what"] == "the panic data"
        && difference["kinds"].as_array().is_none_or(|k| k.len() < 2)
}

/// The proof stopped because both versions panic with other data.
fn panics(row: &Value) -> bool {
    row["obstacle"]["reason"].as_str().is_some_and(|reason| reason.starts_with("both panic"))
}

/// What to do with the answers for these entry points and classes, or nothing if all are the same.
pub(super) fn step(options: &Options, rows: &[&Value]) -> Option<String> {
    let of = |result: &str| -> Vec<&Value> {
        rows.iter().copied().filter(|row| row["result"] == result).collect()
    };
    let different = of("different");
    if !different.is_empty() {
        if different.iter().all(|row| only_panics(row)) {
            return Some(format!(
                "run `{}` to learn whether the data of a panic is all that differs. If the new data are not \
                 meant, undo the change",
                again(options, &different, " --ignore-panic-data")
            ));
        }
        let chosen = |row: &&Value| row["difference"]["input"]["state"] == "chosen";
        let (chosen, made): (Vec<&Value>, Vec<&Value>) = different.into_iter().partition(chosen);
        return Some(if made.is_empty() {
            format!(
                "read `difference` of {}. The search chose the storage, so check first that the contract \
                 can come into this state. If the change is not meant, undo it",
                listed(&chosen)
            )
        } else {
            format!(
                "read `difference` of {}. The input, with the calls before it, shows the change. If it \
                 is not meant, undo it. If it is, make a test of it",
                listed(&made)
            )
        });
    }
    let (empty, open): (Vec<&Value>, Vec<&Value>) =
        of("not decided").into_iter().partition(|row| is_empty(row));
    if !open.is_empty() {
        let read: Vec<&Value> = open.iter().copied().filter(|row| reads(row)).collect();
        if !options.ignore_reads && !read.is_empty() {
            return Some(format!(
                "run `{}`. It can prove versions that only read storage less often or in another order",
                again(options, &read, " --ignore-reads")
            ));
        }
        let panic: Vec<&Value> = open.iter().copied().filter(|row| panics(row)).collect();
        if !options.ignore_panic_data && !panic.is_empty() {
            return Some(format!(
                "run `{}`. It can prove versions where only the data of a panic differ, such as the text of an \
                 error",
                again(options, &panic, " --ignore-panic-data")
            ));
        }
        let unsigned: Vec<&Value> =
            open.iter().copied().filter(|row| signatures::hopeless(&row["search"])).collect();
        if !unsigned.is_empty() {
            return Some(format!(
                "write a test of {} with a valid signature. The search could not make one, and more inputs \
                 do not change that. Read the code at `obstacle` too",
                listed(&unsigned)
            ));
        }
        if !options.no_search && options.inputs < MORE.0 {
            let more = format!(" --inputs {} --timeout {}", MORE.0, MORE.1);
            return Some(format!(
                "run `{}` to try more inputs, and read the code at `obstacle`. Not decided says nothing \
                 about the behaviour",
                again(options, &open, &more)
            ));
        }
        return Some(format!(
            "nothing is known about {}. Read the code at `obstacle` and test it, or compare after each \
             small edit",
            listed(&open)
        ));
    }
    if !empty.is_empty() {
        return Some(format!(
            "{} has nothing to compare, because it has no entry point. Give the class that you deploy, or use \
             `hc diff` for its ABI",
            listed(&empty)
        ));
    }
    (!rows.iter().all(|row| settled(row)))
        .then(|| "check that the classes and entry points of only one version are meant".to_owned())
}

/// The behaviour is the same, but the ABI gives the data other names or types.
pub(super) fn interface(classes: &[Value]) -> Option<String> {
    let changes = classes.iter().filter_map(|class| class["abi"]["changes"].as_array()).flatten();
    let rows: Vec<&Value> = changes.filter(|row| row["effect"] != "compatible").collect();
    (!rows.is_empty()).then(|| {
        format!(
            "read `abi` of {}. The ABI describes other names or types than before, so a client that uses \
             them can send or read other values, also where the behaviour is the same. If this is not \
             meant, undo it. If it is, tell the users",
            listed(&rows)
        )
    })
}

/// The new classes are the same as the old ones, but nothing shows that they are the source as it is now.
pub(super) fn source(classes: &[Value]) -> Option<String> {
    let class = classes.iter().find(|class| {
        let file = class["new"].as_str().unwrap_or_default();
        fresh::unproved(file, &class["source_check"]["new"]).is_some()
    })?;
    Some(format!(
        "the answer is about the file {}, and nothing shows that it is your source as it is now. If it \
         should be, run `scarb build` and compare the class in the target directory of the project",
        class["new"].as_str()?
    ))
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    fn options() -> Options {
        Options {
            old: "before/a.json".into(),
            new: "my target/a.json".into(),
            entry: vec![],
            json: true,
            report: None,
            ignore_reads: false,
            ignore_panic_data: false,
            no_search: false,
            inputs: 2000,
            timeout: 30,
            seed: 1,
            jobs: None,
            markdown: None,
            allow_unknown: false,
            expect: None,
            fresh: fresh::Stale::default(),
        }
    }

    #[test]
    fn the_next_step_can_be_run() {
        let open = |name: &str, reason: &str| json!({ "result": "not decided", "name": name, "obstacle": { "reason": reason } });
        let read = open("pay", "different operations: storage_read_syscall and return");
        let other = open("sum", "other operands of emit_event_syscall");
        let step = |options: &Options, rows: &[&Value]| step(options, rows).unwrap_or_default();
        let mut options = options();
        let text = step(&options, &[&other, &read]);
        assert!(text.starts_with(
            "run `hc same before/a.json 'my target/a.json' --entry pay --ignore-reads`. "
        ));
        options.ignore_reads = true;
        let text = step(&options, &[&other, &read]);
        assert!(text.contains(
            "--entry pay --entry sum --ignore-reads --inputs 100000 --timeout 600` to try more"
        ));
        options.inputs = 100_000;
        assert!(step(&options, &[&other]).starts_with("nothing is known about sum. "));
        let same = json!({ "result": "same apart from reads", "name": "pay" });
        assert_eq!(super::step(&options, &[&same]), None);
    }

    #[test]
    fn a_chosen_state_is_not_called_a_bug() {
        let row = |name: &str, state: &str| json!({ "result": "different", "name": name, "difference": { "input": { "state": state } } });
        let (chosen, made) = (row("a", "chosen"), row("b", "made by calls"));
        let text = step(&options(), &[&chosen]).unwrap_or_default();
        assert!(text.contains("difference` of a. The search chose the storage"));
        let text = step(&options(), &[&chosen, &made]).unwrap_or_default();
        assert!(text.contains("difference` of b. The input, with the calls before it, shows"));
    }

    #[test]
    fn a_change_of_the_abi_is_named() {
        let class = |effect: &str| json!({ "abi": { "changes": [{ "name": "credit", "effect": effect }] } });
        assert_eq!(
            interface(&[json!({ "abi": { "result": "equal" } }), class("compatible")]),
            None
        );
        let text = interface(&[class("renamed")]).unwrap_or_default();
        assert!(text.starts_with("read `abi` of credit. "));
    }

    #[test]
    fn a_file_without_a_source_is_named() {
        let class = |result: &str| json!({ "new": "x.json", "source_check": { "new": { "result": result, "newer": [], "reason": "r" } } });
        assert!(source(&[class("current")]).is_none());
        assert!(source(&[class("current"), class("unknown")]).is_some());
    }
}
