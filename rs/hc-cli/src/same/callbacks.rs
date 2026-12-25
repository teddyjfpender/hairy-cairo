//! Entry points that are the same but call other contracts.
//!
//! A proof takes the answers of a called contract as given, the same for both versions. The called contract can
//! call this one back. If it calls an entry point that changed, its answer can change, and with it the
//! result of an entry point that is the same. An AMM that locks a core contract works like this.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;

use hc_sierra::json::{GenericArg, SierraProgram, Statement, next_statement};
use serde_json::{Value, json};

use super::claim::{SAME, Scope};
use super::report::{list, text_of};
use crate::summary::code;

/// Operations that run code of another contract or class.
const OUT: [&str; 4] =
    ["call_contract_syscall", "library_call_syscall", "deploy_syscall", "meta_tx_v0_syscall"];
/// Names in one sentence.
const SHOWN: usize = 12;

/// The positions of the functions that can run code of another contract, by themselves or by a call.
pub(super) fn outgoing(program: &SierraProgram) -> BTreeSet<usize> {
    reaching(program, &OUT)
}

/// The same for library calls alone.
pub(super) fn delegating(program: &SierraProgram) -> BTreeSet<usize> {
    reaching(program, &["library_call_syscall"])
}

/// The functions that can come to one of these operations.
fn reaching(program: &SierraProgram, operations: &[&str]) -> BTreeSet<usize> {
    let position: HashMap<_, _> =
        program.functions.iter().enumerate().map(|(at, function)| (function.id, at)).collect();
    let ops: HashMap<_, _> = program.libfuncs.iter().map(|op| (op.id, &op.long)).collect();
    let mut found = BTreeSet::new();
    let mut callers: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (function, body) in program.functions.iter().enumerate() {
        let (mut seen, mut todo) = (HashSet::new(), vec![body.entry]);
        while let Some(at) = todo.pop() {
            let Some(Statement::Invoke(call)) = program.statements.get(at) else { continue };
            if !seen.insert(at) {
                continue;
            }
            todo.extend(call.branches.iter().map(|branch| next_statement(at, branch.target)));
            let Some(op) = ops.get(&call.libfunc) else { continue };
            if operations.contains(&op.generic.as_str()) {
                found.insert(function);
            }
            for arg in &op.args {
                if let GenericArg::UserFunc(id) = arg
                    && let Some(callee) = position.get(id)
                {
                    callers.entry(*callee).or_default().push(function);
                }
            }
        }
    }
    let mut todo: Vec<usize> = found.iter().copied().collect();
    while let Some(callee) = todo.pop() {
        for caller in callers.get(&callee).into_iter().flatten() {
            if found.insert(*caller) {
                todo.push(*caller);
            }
        }
    }
    found
}

/// An entry point with a proof that takes the answers of other contracts as given.
fn trusting(row: &Value) -> bool {
    row["calls_out"] == true && Scope::of(row).is_some()
}

/// What a called contract could notice of the change, for the rows of one class. `left_out` external entry
/// points were not compared. Null if there is nothing to say.
pub(super) fn of(rows: &[Value], left_out: usize) -> Value {
    let callers: Vec<&Value> = rows.iter().filter(|row| trusting(row)).collect();
    // No contract can call a constructor or a handler of L1 messages.
    let open = |row: &&Value| row["kind"] == "external" && Scope::of(row).is_none();
    let changed: Vec<&Value> = rows.iter().filter(open).collect();
    if callers.is_empty() || (changed.is_empty() && left_out == 0) {
        return Value::Null;
    }
    let brief = |row: &&Value| json!({ "kind": row["kind"], "name": row["name"], "selector": row["selector"], "result": row["result"] });
    json!({
        "callers": callers.iter().map(brief).collect::<Vec<_>>(),
        "changed": changed.iter().map(brief).collect::<Vec<_>>(),
        "left_out": left_out,
    })
}

/// Some names for a sentence.
fn names(rows: &Value, show: impl Fn(&Value) -> String) -> String {
    let all: Vec<String> = list(rows).map(show).collect();
    let mut line = all[..all.len().min(SHOWN)].join(", ");
    if all.len() > SHOWN {
        let _ = write!(line, " and {} more", all.len() - SHOWN);
    }
    line
}

/// The entry points that call out. The weaker proof is no proof that they are the same, so it is named.
fn callers(callbacks: &Value, name: impl Fn(&str) -> String) -> String {
    names(&callbacks["callers"], |row| {
        let weaker = Scope::of(row).map(Scope::word).filter(|word| *word != SAME);
        let weaker = weaker.map_or_else(String::new, |word| format!(" ({word})"));
        name(text_of(&row["name"])) + &weaker
    })
}

/// What a called contract can call back, for a sentence.
fn changed(callbacks: &Value, name: impl Fn(&str) -> String) -> String {
    let mut parts = Vec::new();
    if list(&callbacks["changed"]).next().is_some() {
        parts.push(names(&callbacks["changed"], |row| {
            format!("{} ({})", name(text_of(&row["name"])), text_of(&row["result"]))
        }));
    }
    let left_out = callbacks["left_out"].as_u64().unwrap_or(0);
    if left_out > 0 {
        let noun = if left_out == 1 { "entry point" } else { "entry points" };
        parts.push(format!("one of {left_out} {noun} that this run did not compare"));
    }
    parts.join(", or ")
}

/// The lines below the entry points of a class.
pub(super) fn text(class: &Value) -> String {
    let callbacks = &class["callbacks"];
    if callbacks.is_null() {
        return String::new();
    }
    format!(
        "  Callbacks: these are the same, but they call other contracts, and a proof takes the answers as given:\n      \
         {}\n    If a called contract calls this one back, their results can change too. It can call:\n      {}\n",
        callers(callbacks, str::to_owned),
        changed(callbacks, str::to_owned)
    )
}

/// The same for a pull request.
pub(super) fn markdown(report: &Value) -> String {
    let mut out = String::new();
    for class in list(&report["classes"]).filter(|class| !class["callbacks"].is_null()) {
        let callbacks = &class["callbacks"];
        let _ = writeln!(
            out,
            "**Callbacks in {}:** {} the same, but call other contracts, and the proof takes their answers as \
             given. If a called contract calls this one back, their results can change too. It can call {}.\n",
            code(text_of(&class["name"])),
            {
                let callers = callers(callbacks, code);
                let one = list(&callbacks["callers"]).count() == 1;
                format!("{callers} {}", if one { "is" } else { "are" })
            },
            changed(callbacks, code)
        );
    }
    out + &elsewhere(report)
}

/// The same entry points of other classes, which may call a class that changed.
pub(super) fn elsewhere(report: &Value) -> String {
    let moved = |class: &&Value| {
        class["result"] == "no counterpart"
            || list(&class["entry_points"])
                .any(|row| row["kind"] == "external" && Scope::of(row).is_none())
    };
    let others: Vec<&Value> = list(&report["classes"]).filter(moved).collect();
    let calls = |class: &Value| {
        let from = text_of(&class["name"]);
        let to_another = others.iter().any(|other| other["name"] != from);
        let rows = list(&class["entry_points"]).filter(|row| trusting(row)).count();
        if to_another { rows } else { 0 }
    };
    let count: usize = list(&report["classes"]).map(calls).sum();
    if count == 0 {
        return String::new();
    }
    let noun = if count == 1 { "entry point is" } else { "entry points are" };
    let rows = list(&report["classes"]).flat_map(|class| list(&class["entry_points"]));
    let all =
        rows.filter(|row| trusting(row)).filter_map(Scope::of).fold(Scope::default(), Scope::and);
    let weaker =
        if all == Scope::default() { String::new() } else { format!(", or the {},", all.word()) };
    format!(
        "{count} {noun} the same{weaker} but can call a contract of another class. If that class changed here, \
         the results can change too.\n"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(name: &str, kind: &str, result: &str, calls_out: bool) -> Value {
        let basis = match result {
            "same" | "same apart from reads" => json!("proved"),
            "different" => json!("measured"),
            _ => Value::Null,
        };
        json!({ "name": name, "selector": name, "kind": kind, "result": result, "basis": basis,
            "calls_out": calls_out })
    }

    #[test]
    fn a_changed_entry_point_marks_the_ones_that_call_out() {
        let rows = [
            row("run", "external", "same", true),
            row("get", "external", "same", false),
            row("locked", "external", "different", false),
            row("constructor", "constructor", "different", true),
        ];
        let class = json!({ "name": "app_App", "callbacks": of(&rows, 0) });
        let text = text(&class);
        assert!(text.contains("\n      run\n") && text.contains("\n      locked (different)\n"));
        assert!(!text.contains("get") && !text.contains("constructor"));
        let text = markdown(&json!({ "classes": [class] }));
        assert!(text.starts_with("**Callbacks in `app_App`:** `run` is the same, but call"));
        assert!(text.contains("It can call `locked` (different).\n"));
    }

    #[test]
    fn nothing_is_said_without_a_change_or_a_call() {
        let run = row("run", "external", "same", true);
        assert_eq!(of(std::slice::from_ref(&run), 0), Value::Null);
        assert_eq!(
            of(&[run.clone(), row("constructor", "constructor", "different", true)], 0),
            Value::Null
        );
        assert_eq!(
            of(&[row("a", "external", "different", true), row("b", "external", "same", false)], 0),
            Value::Null
        );
        // With --entry the other ones are not known.
        let class = json!({ "callbacks": of(&[run], 2) });
        assert!(text(&class).contains("one of 2 entry points that this run did not compare"));
    }

    #[test]
    fn a_change_of_another_class_counts_too() {
        let class = |name: &str, rows: &[Value]| json!({ "name": name, "entry_points": rows });
        let weaker = [
            row("run", "external", "same apart from reads", true),
            row("pay", "external", "different", false),
        ];
        let weaker = json!({ "callbacks": of(&weaker, 0) });
        assert!(text(&weaker).contains("run (same apart from reads)"));
        let same = class("a", &[row("run", "external", "same", true)]);
        let changed = class("b", &[row("run", "external", "not decided", true)]);
        assert!(
            elsewhere(&json!({ "classes": [same, changed] }))
                .starts_with("1 entry point is the same")
        );
        assert_eq!(elsewhere(&json!({ "classes": [same] })), "");
        assert_eq!(elsewhere(&json!({ "classes": [changed] })), "");
    }

    #[test]
    fn a_call_counts_for_all_callers() {
        let text = "type felt252 = felt252;
             libfunc out = call_contract_syscall; libfunc read = storage_read_syscall;
             libfunc call_a = function_call<user@a>; libfunc call_b = function_call<user@b>;
             out() -> (); return();
             call_a() -> (); return();
             read() -> (); call_b() -> (); return();
             read() -> (); return();
             a@0() -> (); b@2() -> (); c@4() -> (); d@7() -> ();";
        let program = hc_sierra::parse_text(text).expect("a program");
        assert_eq!(outgoing(&program), BTreeSet::from([0, 1, 2]));
    }
}
