//! Code that moved into another class. A contract that comes near the size limit gives some of its entry
//! points to a second class and runs them with a library call. `hc same` compares one class with one class and
//! does not run the code behind the call, so it says so, and it names the class that may have the code.

use std::collections::BTreeSet;
use std::fmt::Write;

use serde_json::{Value, json};

use super::report::{list, text_of};

/// The selectors of the library calls that a difference shows.
fn called(difference: &Value) -> BTreeSet<&str> {
    let sides = ["old", "new"].into_iter().flat_map(|side| list(&difference[side]["effects"]));
    let first = ["old", "new"].into_iter().map(|side| &difference["first"][side]);
    let calls = sides.chain(first).chain(list(&difference["input"]["answers"]));
    calls.filter(|row| row["kind"] == "library call").map(|row| text_of(&row["selector"])).collect()
}

/// The other classes of this side that have one of these external entry points.
fn homes(classes: &[Value], own: &Value, side: &str, selectors: &BTreeSet<&str>) -> Vec<Value> {
    let has = |class: &&Value| {
        list(&class["entry_points"]).any(|row| {
            row["kind"] == "external"
                && selectors.contains(text_of(&row["selector"]))
                && (row["result"] != "no counterpart" || row["only_in"] == side)
        })
    };
    let others = classes.iter().filter(|class| class["name"] != *own && !class[side].is_null());
    others.filter(has).map(|class| class["name"].clone()).collect()
}

/// Name the classes for each entry point of which only one version makes library calls.
pub(super) fn find(classes: &mut [Value]) {
    let mut found = Vec::new();
    for (at, class) in classes.iter().enumerate() {
        for (index, row) in list(&class["entry_points"]).enumerate() {
            let Some(side) = row["library_call"]["only_in"].as_str() else { continue };
            let mut selectors = called(&row["difference"]);
            selectors.insert(text_of(&row["selector"]));
            found.push((at, index, homes(classes, &class["name"], side, &selectors)));
        }
    }
    for (class, index, homes) in found {
        classes[class]["entry_points"][index]["library_call"]["classes"] = json!(homes);
    }
}

/// Whether the answer for this row leaves out code that only one version calls.
pub(super) fn is(row: &Value) -> bool {
    matches!(text_of(&row["result"]), "different" | "not decided")
        && row["library_call"]["only_in"].is_string()
}

/// What a reader of the row has to know, as sentences.
pub(super) fn note(row: &Value) -> Option<String> {
    if !is(row) {
        return None;
    }
    let side = text_of(&row["library_call"]["only_in"]);
    let names: Vec<&str> = list(&row["library_call"]["classes"]).map(text_of).collect();
    let mut out = format!(
        "Only the {side} version can make a library call here. The code behind it was not run, and the \
         search makes up its answer"
    );
    if !names.is_empty() {
        let one = names.len() == 1;
        let (noun, has) = if one { ("class", "has") } else { ("classes", "have") };
        let _ = write!(
            out,
            ". The {noun} {} of the {side} version {has} this entry point, so its code may be there",
            names.join(", ")
        );
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_class_with_the_moved_code_is_named() {
        let point =
            |result: &str| json!({ "kind": "external", "selector": "0x5", "result": result });
        let mut row = point("different");
        row["library_call"] = json!({ "only_in": "new" });
        let mut other = point("no counterpart");
        other["only_in"] = json!("new");
        let mut classes = [
            json!({ "name": "core", "old": "a", "new": "b", "entry_points": [row] }),
            json!({ "name": "requests", "old": null, "new": "c", "entry_points": [other] }),
            json!({ "name": "gone", "old": "d", "new": null, "entry_points": [point("no counterpart")] }),
        ];
        find(&mut classes);
        let row = &classes[0]["entry_points"][0];
        assert_eq!(row["library_call"]["classes"], json!(["requests"]));
        let text = note(row).unwrap_or_default();
        assert!(
            text.contains("The class requests of the new version has this entry point"),
            "{text}"
        );
        // A proof is about all answers of the call, and both versions make it then.
        assert_eq!(note(&json!({ "result": "same", "library_call": { "only_in": "new" } })), None);
        assert_eq!(note(&json!({ "result": "different", "library_call": null })), None);
    }

    #[test]
    fn the_selector_of_the_call_counts_too() {
        let call = json!({ "kind": "library call", "selector": "0x7" });
        let row = json!({ "kind": "external", "selector": "0x5", "result": "different",
            "library_call": { "only_in": "new" }, "difference": { "first": { "old": null, "new": call } } });
        let home = json!({ "kind": "external", "selector": "0x7", "result": "same" });
        let mut classes = [
            json!({ "name": "core", "old": "a", "new": "b", "entry_points": [row] }),
            json!({ "name": "lib", "old": "a", "new": "b", "entry_points": [home] }),
        ];
        find(&mut classes);
        assert_eq!(classes[0]["entry_points"][0]["library_call"]["classes"], json!(["lib"]));
    }
}
