//! What `hc optimize` and `hc verify` print for a reader. Everything comes from the manifest.

use std::fmt::Write;
use std::path::Path;

use serde_json::Value;

use crate::report::Basis;

/// `unchanged` is a normal result: no rule found something better, or the checker refused it.
pub(super) fn result(manifest: &Value) -> &'static str {
    let rules = &manifest["rewrites"];
    let none = rules.as_array().is_some_and(Vec::is_empty)
        || rules.as_object().is_some_and(serde_json::Map::is_empty);
    if none { "unchanged" } else { "optimized" }
}

/// What no check says. It is the same for `hc optimize` and `hc verify`.
pub(super) fn next(manifest: &Value) -> Option<&'static str> {
    if result(manifest) == "unchanged" {
        None
    } else if manifest["gas"] == "repriced" {
        Some(
            "measure your own calls with `hc gas diff DIR --run --replace CONTRACT=FILE`, because the gas here is an estimate",
        )
    } else {
        Some("run your own inputs with both programs, because no check compares the steps")
    }
}

/// The rules, with the number of places that each one changed or with the check of each one.
fn rules(manifest: &Value) -> String {
    let rows: Vec<String> = if let Value::Object(rows) = &manifest["rewrites"] {
        rows.iter().map(|(name, count)| format!("{name} {count}")).collect()
    } else {
        let steps = manifest["steps"].as_array().into_iter().flatten();
        let row = |step: &Value| {
            format!("{} (checked by {})", text_of(&step["rule"]), text_of(&step["checker"]))
        };
        steps.map(row).collect()
    };
    if rows.is_empty() { "none".into() } else { rows.join(", ") }
}

fn line(out: &mut String, word: &str, text: &str) {
    let _ = writeln!(out, "  {word:<10} {text}");
}

fn contract(out: &mut String, manifest: &Value) {
    let promise = &manifest["never_dearer"];
    if promise.is_object() {
        let count = promise["entries"].as_array().map_or(0, Vec::len);
        let until = promise["until"].as_str().unwrap_or("?");
        line(
            out,
            Basis::Proved.word(),
            &format!(
                "in the meaning of Sierra, {count} entry point{} with the same results and requests \
                 and never more gas, until {until}",
                if count == 1 { "" } else { "s" }
            ),
        );
    } else {
        line(out, "warning", "nothing says that the new program never costs more (--allow-dearer)");
    }
    if let Some(left) = manifest["not_compared"].as_array().filter(|left| !left.is_empty()) {
        let names: Vec<String> = left.iter().map(|name| text_of(name).to_owned()).collect();
        line(out, "unknown", &format!("the gas of these was not compared: {}", names.join(", ")));
    }
    let pair = |key: &str| (&manifest[key][0], &manifest[key][1]);
    let (old, new) = pair("estimated_gas");
    let text = format!(
        "{old} -> {new} gas: each charge times an estimate of how often it runs. This ranks versions \
         and predicts no call"
    );
    line(out, Basis::Estimated.word(), &text);
    let ((old, new), (before, after)) = (pair("words"), pair("statements"));
    let text = format!("{old} -> {new} words of CASM, {before} -> {after} Sierra statements");
    line(out, Basis::Compared.word(), &text);
}

fn offchain(out: &mut String, manifest: &Value) {
    let (basis, text) = match manifest["lowering"]["base"].as_str() {
        Some("complete") => (
            Basis::Proved.word(),
            "the CASM of the original program follows its Sierra, under the assumptions of the checker",
        ),
        Some("partial") => (
            "unknown",
            "whether the CASM of the original program follows its Sierra: some statements have no proof",
        ),
        _ => ("unknown", "whether the CASM of --ir belongs to this Sierra: nothing checks it"),
    };
    line(out, basis, text);
    if manifest["steps"].as_array().is_some_and(|steps| !steps.is_empty()) {
        let text = "whether the new CASM does the same: a checker accepted each change, and no theorem \
                    covers a whole change";
        line(out, "unknown", text);
    }
    line(out, "size", &format!("{} words of CASM", manifest["output_words"]));
}

fn text_of(value: &Value) -> &str {
    value.as_str().unwrap_or("?")
}

pub(super) fn text(manifest: &Value, bundle: &Path, verify: bool) -> String {
    let result = text_of(&manifest["result"]);
    let bundle = bundle.display();
    let mut out = if verify {
        format!("hc verify: {bundle} passes, {result}\n")
    } else {
        format!("hc optimize: {result}, written to {bundle}\n")
    };
    if manifest["never_dearer"].is_object() || manifest["gas"] == "repriced" {
        contract(&mut out, manifest);
    } else {
        offchain(&mut out, manifest);
    }
    let class = &manifest["class"];
    if let Some(path) = class["path"].as_str() {
        let hash = class["class_hash"].as_str().unwrap_or("not known without an ABI");
        let text = format!(
            "{path} is the original class with this program: the program, the entry points, the ABI \
             and the versions are equal"
        );
        line(&mut out, Basis::Compared.word(), &text);
        line(&mut out, Basis::Reported.word(), &format!("class hash {hash}"));
    } else if !class.is_null() {
        let text = "no class file was compared. Give the one that you will declare with --class";
        line(&mut out, "unknown", text);
    }
    line(&mut out, "rules", &rules(manifest));
    if !verify && result == "optimized" {
        out += "Check it with hc verify and your own source. docs/reference/optimizer.md says what \
                each check covers.\n";
    }
    out
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn only_the_checker_promises_a_price() {
        let mut manifest = json!({
            "gas": "repriced", "rewrites": {"again": 2}, "result": "optimized",
            "never_dearer": {"entries": [0], "until": "the old program runs out of gas"},
            "not_compared": null, "estimated_gas": [30, 20], "words": [9, 8], "statements": [7, 6],
        });
        let shown = text(&manifest, Path::new("out"), false);
        assert!(
            shown.contains(
                "proved     in the meaning of Sierra, 1 entry point with the same results"
            ),
            "{shown}"
        );
        assert!(shown.contains("estimated  30 -> 20 gas"), "{shown}");
        assert!(shown.contains("rules      again 2"), "{shown}");
        manifest["never_dearer"] = Value::Null;
        let shown = text(&manifest, Path::new("out"), false);
        assert!(!shown.contains("proved"), "{shown}");
        assert!(shown.contains("--allow-dearer"), "{shown}");
    }

    #[test]
    fn a_partial_lowering_is_not_proved() {
        let mut manifest = json!({
            "gas": false, "rewrites": ["loop"], "result": "optimized", "output_words": 9,
            "lowering": {"base": "partial"}, "steps": [{"rule": "loop", "checker": "o1-loop"}],
        });
        let shown = text(&manifest, Path::new("out"), true);
        assert!(!shown.contains("proved") && shown.contains("some statements have no proof"));
        manifest["lowering"]["base"] = json!("given");
        assert!(
            text(&manifest, Path::new("out"), true).contains("unknown    whether the CASM of --ir")
        );
        manifest["lowering"]["base"] = json!("complete");
        let shown = text(&manifest, Path::new("out"), true);
        assert!(shown.contains("proved     the CASM of the original"));
        assert!(shown.contains("unknown    whether the new CASM does the same"));
        manifest["steps"] = json!([]);
        assert!(!text(&manifest, Path::new("out"), true).contains("the new CASM"));
    }

    #[test]
    fn no_rewrite_is_unchanged() {
        assert_eq!(result(&json!({"rewrites": []})), "unchanged");
        assert_eq!(result(&json!({"rewrites": {}})), "unchanged");
        assert_eq!(result(&json!({"rewrites": ["loop"]})), "optimized");
    }
}
