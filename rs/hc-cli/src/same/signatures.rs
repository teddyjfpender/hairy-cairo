//! What the report says about signatures: the search signs with a key of its own, and a reader has to know
//! that not everybody can do this.

use std::fmt::Write as _;

use serde_json::Value;

use super::report::{list, text_of};

/// The signatures of the search that the two runs of a difference checked.
pub(super) fn difference(out: &mut String, difference: &Value) {
    let of = |side: &str| list(&difference["signatures"][side]).collect::<Vec<_>>();
    let (old, new) = (of("old"), of("new"));
    let signed = |check: &&&Value| check["signed"] == true;
    let Some(own) = old.iter().chain(&new).find(signed) else { return };
    let _ = writeln!(
        out,
        "      The search signed this call with a key of its own: private key {}, public key\n        {}. On a \
         network only the holder of the key in the contract can sign.",
        text_of(&own["private_key"]),
        text_of(&own["public_key"])
    );
    if old == new {
        for check in &old {
            let _ = writeln!(out, "        both versions check {}", hash(check));
        }
        return;
    }
    for (side, checks) in [("old", &old), ("new", &new)] {
        if checks.is_empty() {
            let _ = writeln!(out, "        {side}: checks no signature");
        }
        for check in checks {
            let _ = writeln!(out, "        {side}: checks {}", hash(check));
        }
    }
}

fn hash(check: &Value) -> String {
    let valid = if check["signed"] == true { "valid" } else { "NOT valid" };
    format!("the signature for the hash {}: {valid}", text_of(&check["hash"]))
}

/// How far the inputs came when a version checks signatures.
pub(super) fn search(out: &mut String, search: &Value) {
    let count = |key: &str| search["signatures"][key].as_u64().unwrap_or(0);
    let (checked, valid) = (count("checked"), count("valid"));
    if checked == 0 {
        return;
    }
    let _ = writeln!(
        out,
        "      {checked} came to the check of a signature, {valid} of them with a valid one from a key of the search."
    );
    if valid == 0 {
        let _ = writeln!(
            out,
            "      WARNING: the search could not sign, so it says nothing about the code after this check."
        );
    }
}

/// The search could not sign, so more inputs do not help.
pub(super) fn hopeless(row: &Value) -> bool {
    let signatures = &row["search"]["signatures"];
    signatures["checked"].as_u64().unwrap_or(0) > 0 && signatures["valid"] == 0
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn a_reader_learns_whose_key_it_is() {
        let check = |hash: &str, signed: bool| {
            let key = if signed { json!("0x5") } else { json!(null) };
            json!({ "hash": hash, "public_key": "0x9", "private_key": key, "signed": signed })
        };
        let text = |old: Value, new: Value| {
            let mut out = String::new();
            difference(&mut out, &json!({ "signatures": { "old": old, "new": new } }));
            out
        };
        let out = text(json!([check("0x1", true)]), json!([check("0x2", false)]));
        assert!(
            out.contains("a key of its own: private key 0x5, public key\n        0x9."),
            "{out}"
        );
        assert!(out.contains("old: checks the signature for the hash 0x1: valid"), "{out}");
        assert!(out.contains("new: checks the signature for the hash 0x2: NOT valid"), "{out}");
        let out = text(json!([check("0x1", true)]), json!([check("0x1", true)]));
        assert!(out.contains("both versions check the signature for the hash 0x1: valid"), "{out}");
        assert!(text(json!([check("0x1", true)]), json!([])).contains("new: checks no signature"));
        // A signature that the search did not make needs no word.
        assert_eq!(text(json!([]), json!([check("0x1", false)])), "");
    }

    #[test]
    fn a_search_that_cannot_sign_says_so() {
        let mut row = json!({ "search": { "signatures": { "checked": 7, "valid": 0 } } });
        let mut out = String::new();
        search(&mut out, &row["search"]);
        assert!(
            out.contains("7 came to the check")
                && out.contains("WARNING: the search could not sign")
        );
        assert!(hopeless(&row));
        row["search"]["signatures"] = json!({ "checked": 7, "valid": 3 });
        assert!(!hopeless(&row));
        row["search"]["signatures"] = json!({ "checked": 0, "valid": 0 });
        let mut out = String::new();
        search(&mut out, &row["search"]);
        assert!(!hopeless(&row) && out.is_empty());
    }
}
