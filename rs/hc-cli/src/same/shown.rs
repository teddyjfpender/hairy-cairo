//! A difference as text: values in storage and calls, with their names.

use std::fmt::Write as _;

use serde_json::Value;

use super::report::{felts, list, text_of};

/// Values that a report shows.
const VALUES: usize = 4;

/// An address with its name.
pub(super) fn storage(difference: &Value, at: &str) -> String {
    match difference["names"][at].as_str() {
        Some(name) => format!("{name} (at {at})"),
        None => format!("at {at}"),
    }
}

/// What differs, in a few words.
pub(super) fn what(difference: &Value) -> String {
    let what = text_of(&difference["what"]);
    let name = what.split_once(" at ").and_then(|(_, at)| difference["names"][at].as_str());
    name.map_or_else(|| what.to_owned(), |name| format!("{what} ({name})"))
}

/// The kinds of differences that the search met. The report shows only one of them.
pub(super) fn kinds(difference: &Value) -> Option<String> {
    let rows: Vec<String> = list(&difference["kinds"])
        .map(|row| format!("{} ({}x)", text_of(&row["what"]), row["inputs"]))
        .collect();
    (!rows.is_empty()).then(|| {
        format!("Differences that the search met, by kind: {}. Others can exist", rows.join(", "))
    })
}

/// The search gave two different calls different answers, and there is no difference without that.
pub(super) fn apart(difference: &Value) -> bool {
    difference["first"]["other_answers"] == true
}

/// A call, an event or a message.
pub(super) fn effect(difference: &Value, row: &Value) -> String {
    let (kind, target) = (text_of(&row["kind"]), text_of(&row["target"]));
    let selector = text_of(&row["selector"]);
    let name = difference["names"][selector].as_str().unwrap_or(selector);
    let data = |key: &str| list(&row[key]).map(text_of).collect::<Vec<_>>().join(", ");
    match kind {
        "event" => {
            format!("event with keys {} and data {}", felts(&row["keys"]), felts(&row["data"]))
        }
        "message" => format!("message to {} with {}", text_of(&row["to"]), felts(&row["data"])),
        "call" => format!("call of {name}({}) at {target}", data("calldata")),
        "library call" => format!("library call of {name}({}) in class {target}", data("calldata")),
        "deployment" => format!("deployment of class {target} with {}", felts(&row["calldata"])),
        _ => format!("{kind} of {target}"),
    }
}

/// The stored values that differ between two lists of changes.
fn values(out: &mut String, difference: &Value, old: &Value, new: &Value) {
    let value = |side: &Value, at: &str| {
        list(side).find(|pair| pair[0] == at).map(|pair| text_of(&pair[1]).to_owned())
    };
    let mut keys: Vec<&str> = list(old).chain(list(new)).map(|pair| text_of(&pair[0])).collect();
    keys.sort_unstable();
    keys.dedup();
    keys.retain(|at| value(old, at) != value(new, at));
    let shown = |side: &Value, at: &str| value(side, at).unwrap_or_else(|| "no change".into());
    for at in keys.iter().take(VALUES) {
        let place = storage(difference, at);
        let _ =
            writeln!(out, "      storage {place}: old {}, new {}", shown(old, at), shown(new, at));
    }
    if keys.len() > VALUES {
        let _ = writeln!(out, "      and {} more storage values (see --json)", keys.len() - VALUES);
    }
}

/// The stored values that differ, and the first event, message or call that does.
pub(super) fn details(out: &mut String, difference: &Value) {
    if difference["old"]["ending"] == "return" && difference["new"]["ending"] == "return" {
        values(out, difference, &difference["old"]["storage"], &difference["new"]["storage"]);
    }
    let first = &difference["first"];
    if first.is_null() {
        return;
    }
    let sides = ["old", "new"].map(|side| match &first[side] {
        Value::Null => "nothing more".to_owned(),
        row => effect(difference, row),
    });
    if sides[0] == sides[1] {
        let _ = writeln!(out, "      What a called contract can see: {}", sides[0]);
        values(out, difference, &first["old"]["storage"], &first["new"]["storage"]);
    } else {
        let _ = writeln!(out, "      The first event, message or call that differs:");
        let _ = writeln!(out, "        old: {}\n        new: {}", sides[0], sides[1]);
    }
    if apart(difference) {
        let _ = writeln!(
            out,
            "      These two calls got different answers, which the search made up. With one answer for both \
             it saw no difference."
        );
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn a_reader_sees_the_calls_and_the_values() {
        let call = |data: &str| json!({ "kind": "call", "target": "0x9", "selector": "0x5", "calldata": ["0x1", data] });
        let mut row = json!({
            "what": "the storage at 0x10", "names": { "0x10": "balances[0x1]", "0x5": "pay" },
            "old": { "ending": "return", "storage": [["0x10", "0x1"], ["0x11", "0x2"]] },
            "new": { "ending": "return", "storage": [["0x11", "0x2"], ["0x12", "0x3"]] },
            "first": { "old": call("0x2"), "new": null, "other_answers": null },
        });
        let text = |row: &Value| {
            let mut out = String::new();
            details(&mut out, row);
            out
        };
        assert_eq!(what(&row), "the storage at 0x10 (balances[0x1])");
        let expected = "      storage balances[0x1] (at 0x10): old 0x1, new no change\n      \
                        storage at 0x12: old no change, new 0x3\n      \
                        The first event, message or call that differs:\n        \
                        old: call of pay(0x1, 0x2) at 0x9\n        new: nothing more\n";
        assert_eq!(text(&row), expected);
        // Nothing of a run that fails stays.
        row["old"]["ending"] = json!("panic");
        row["first"] = json!({ "old": call("0x2"), "new": call("0x3"), "other_answers": true });
        let shown = text(&row);
        assert!(shown.contains("new: call of pay(0x1, 0x3) at 0x9") && !shown.contains("storage"));
        assert!(shown.contains("These two calls got different answers"), "{shown}");
    }
}
