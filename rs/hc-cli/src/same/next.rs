//! The next step after a comparison. A program reads it and nothing else, so it has the command to run
//! if there is one.

use std::collections::BTreeSet;
use std::fmt::Write;
use std::path::Path;

use serde_json::Value;

use super::{Options, conditions, moved, settled, signatures};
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
fn again(options: &Options, rows: &[&Value], all: &[&Value], more: &str) -> String {
    let path = |path: &Path| word(&path.display().to_string());
    let mut command = format!("hc same {} {}", path(&options.old), path(&options.new));
    // Without a name the command is about all entry points.
    let every = options.entry.is_empty() && names(rows) == names(all);
    for name in names(rows).into_iter().filter(|_| !every) {
        let _ = write!(command, " --entry {}", word(&name));
    }
    if options.ignore_reads {
        command += " --ignore-reads";
    }
    if options.ignore_panic_data {
        command += " --ignore-panic-data";
    }
    if options.ignore_out_of_gas {
        command += " --ignore-out-of-gas";
    }
    if let Some(list) = &options.expect {
        let _ = write!(command, " --expect {}", path(list));
    }
    command + more
}

/// The search found nothing but other data in a panic, so the rest can still be the same.
fn only_panics(row: &Value) -> bool {
    let difference = &row["difference"];
    difference["what"] == "the panic data"
        && difference["kinds"].as_array().is_none_or(|k| k.len() < 2)
}

/// What to do if these entry points are different.
fn changed(options: &Options, different: Vec<&Value>, rows: &[&Value]) -> String {
    if different.iter().all(|row| only_panics(row)) {
        return format!(
            "run `{}` to learn whether the data of a panic is all that differs. If the new data are not \
                 meant, undo the change",
            again(options, &different, rows, " --ignore-panic-data")
        );
    }
    if different.iter().all(|row| moved::is(row)) {
        return format!(
            "test {} with all classes of the version, for example on a fork. Only one version makes a \
                 library call there, and hc same does not run the code behind it",
            listed(&different)
        );
    }
    let chosen = |row: &&Value| row["difference"]["input"]["state"] == "chosen";
    let (chosen, made): (Vec<&Value>, Vec<&Value>) = different.into_iter().partition(chosen);
    if made.is_empty() {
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
    }
}

/// What to do with the answers for these entry points and classes, or nothing if all are the same.
pub(super) fn step(options: &Options, rows: &[&Value]) -> Option<String> {
    let of = |result: &str| -> Vec<&Value> {
        rows.iter().copied().filter(|row| row["result"] == result).collect()
    };
    let different = of("different");
    if !different.is_empty() {
        return Some(changed(options, different, rows));
    }
    let (empty, open): (Vec<&Value>, Vec<&Value>) =
        of("not decided").into_iter().partition(|row| super::is_empty(row));
    if !open.is_empty() {
        // The command was tried, so it gives a proof for these.
        for option in ["--ignore-out-of-gas", "--ignore-reads", "--ignore-panic-data"] {
            let helps = |row: &&Value| row["weaker"]["option"] == option && settled(&row["weaker"]);
            let helped: Vec<&Value> = open.iter().copied().filter(helps).collect();
            if let Some(row) = helped.first() {
                return Some(format!(
                    "run `{}`. It gives the weaker answer `{}`, which is proved. The report then says what it assumes \
                     and leaves out",
                    again(options, &helped, rows, &format!(" {option}")),
                    row["weaker"]["result"].as_str().unwrap_or_default()
                ));
            }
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
        // More inputs seldom find a value that only a condition in the source names.
        let doors: Vec<String> = open
            .iter()
            .flat_map(|row| conditions::added(&row["search"]))
            .map(conditions::place)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        if let [first, rest @ ..] = &doors[..] {
            let more = if rest.is_empty() {
                String::new()
            } else {
                format!(", and {} more that the report names", rest.len())
            };
            return Some(format!(
                "read {first}{more}. No input took one of the two ways there. Find out who or what does, and write a \
                 test of {} that goes this way in both versions",
                listed(&open)
            ));
        }
        if !options.no_search && options.inputs < MORE.0 {
            // One entry point at a time, so that the reader can judge after each one whether it is worth it.
            let more = format!(" --inputs {} --timeout {}", MORE.0, MORE.1);
            let others =
                if open.len() > 1 { ", and then the same for the other entry points" } else { "" };
            return Some(format!(
                "read the code at `obstacle` of {}, and test it. `{}` tries more inputs{others}. It can take {} \
                 minutes for one entry point and end without an answer. Not decided says nothing about the behaviour",
                listed(&open),
                again(options, &open[..1], rows, &more),
                // Once for the proof and once for the search.
                2 * MORE.1 / 60,
            ));
        }
        return Some(format!(
            "nothing is known about {}. Read the code at `obstacle` and test it, or compare after each \
             small edit",
            listed(&open)
        ));
    }
    if !empty.is_empty() {
        return Some(
            "a class without an entry point has nothing to compare. Give the class that you deploy, or \
             use `hc diff` for its ABI"
                .to_owned(),
        );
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
            ignore_out_of_gas: false,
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
        let mut read = open("pay", "different operations: storage_read_syscall and return");
        // Without a weaker proof the option would not help.
        read["weaker"] = json!({ "option": "--ignore-reads", "result": "not decided" });
        assert!(!step(&options(), &[&read]).unwrap_or_default().contains("--ignore-reads"));
        read["weaker"]["result"] = json!("same apart from reads");
        let other = open("sum", "other operands of emit_event_syscall");
        let step = |options: &Options, rows: &[&Value]| step(options, rows).unwrap_or_default();
        let mut options = options();
        let text = step(&options, &[&other, &read]);
        assert!(text.starts_with(
            "run `hc same before/a.json 'my target/a.json' --entry pay --ignore-reads`. "
        ));
        let mut gas = open("sum", "different operations: withdraw_gas_all and a return");
        // The place of the obstacle alone is no reason to offer the option.
        assert!(!step(&options, &[&gas]).contains("--ignore-out-of-gas"));
        gas["weaker"] = json!({ "option": "--ignore-out-of-gas", "result": "same apart from running out of gas" });
        let text = step(&options, &[&read, &gas]);
        assert!(text.starts_with(
            "run `hc same before/a.json 'my target/a.json' --entry sum --ignore-out-of-gas`. "
        ));
        options.ignore_reads = true;
        read["weaker"].take();
        let text = step(&options, &[&other, &read]);
        assert!(text.starts_with("read the code at `obstacle` of pay, sum"), "{text}");
        assert!(
            text.contains("--entry sum --ignore-reads --inputs 100000 --timeout 600` tries more")
        );
        assert!(text.contains("It can take 20 minutes for one entry point"), "{text}");
        // A condition in the source that no input fulfils comes first.
        let mut door = open("pay", "different operations");
        let row =
            json!({ "file": "a.cairo", "line": 7, "text": "if a {", "in_other_version": false });
        door["search"] = json!({ "statements": { "new": { "conditions_one_way": [row] } } });
        let text = step(&options, &[&other, &door]);
        assert!(text.starts_with("read a.cairo:7 `if a {`. No input took"), "{text}");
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
