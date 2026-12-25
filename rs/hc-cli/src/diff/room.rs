//! How much room a class has below the largest machine code that Starknet takes. A contract that comes to this
//! limit cannot be declared any more, so a project wants to know before.

use std::fmt::Write;

use serde_json::{Value, json};

use super::report::{list, text_of, thousands};

/// From this part of the limit on, in percent, the report warns.
const CLOSE: u64 = 95;

/// The largest machine code that the user accepts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Most {
    /// Percent of the limit of Starknet.
    Share(u64),
    Felts(u64),
}

impl Most {
    fn felts(self, limit: u64) -> u64 {
        match self {
            Self::Share(percent) => limit * percent / 100,
            Self::Felts(felts) => felts,
        }
    }
}

/// `98%` or a number of felts.
pub(super) fn most(text: &str) -> Result<Most, String> {
    let wrong = || "write a part of the limit such as `98%`, or felts such as `80000`".to_owned();
    let (number, share) = text.strip_suffix('%').map_or((text, false), |number| (number, true));
    let number: u64 = number.parse().map_err(|_| wrong())?;
    match (number, share) {
        (1..=100, true) => Ok(Most::Share(number)),
        (1.., false) => Ok(Most::Felts(number)),
        _ => Err(wrong()),
    }
}

/// Which new classes are larger than the user accepts, and of which nobody knows the size.
pub(super) fn judge(most: Most, limit: u64, classes: &[Value]) -> Value {
    let most = most.felts(limit);
    let (mut over, mut unknown) = (vec![], vec![]);
    for class in classes.iter().filter(|class| class["result"] != "removed") {
        match class["size"]["casm_felts"]["new"].as_u64() {
            Some(felts) if felts <= most => {}
            Some(felts) => over.push(json!({ "name": class["name"], "felts": felts })),
            None => unknown.push(class["name"].clone()),
        }
    }
    json!({ "felts": most, "over": over, "unknown": unknown })
}

/// The part of the limit that the new class takes, as `98.6%`. Never rounded to a smaller part.
pub(super) fn share(size: &Value) -> Option<String> {
    let (felts, limit) =
        (size["casm_felts"]["new"].as_u64()?, size["casm_limit"]["felts"].as_u64()?);
    let tenths = (felts * 1000).div_ceil(limit.max(1));
    Some(format!("{}.{}%", tenths / 10, tenths % 10))
}

/// A warning about a class near the limit or above it.
pub(super) fn warning(size: &Value) -> Option<String> {
    let (felts, limit) =
        (size["casm_felts"]["new"].as_u64()?, size["casm_limit"]["felts"].as_u64()?);
    if felts > limit {
        return Some(format!(
            "the CASM is {} felts above the limit, so nobody can declare this class if the network compiles \
             it like Cairo 2.22.0",
            thousands(felts - limit)
        ));
    }
    (felts * 100 >= limit * CLOSE).then(|| {
        format!("only {} felts are left below the limit of the CASM", thousands(limit - felts))
    })
}

/// The lines about `--max-casm`.
pub(super) fn text(report: &Value) -> Option<String> {
    let found = &report["max_casm"];
    let most = thousands(found["felts"].as_u64()?);
    let mut out = String::new();
    for class in list(&found["over"]) {
        let felts = thousands(class["felts"].as_u64().unwrap_or(0));
        let _ = writeln!(
            out,
            "TOO LARGE: {} has {felts} felts of CASM, and --max-casm accepts {most}",
            text_of(&class["name"])
        );
    }
    for name in list(&found["unknown"]) {
        let _ = writeln!(out, "--max-casm: the size of {} is unknown", text_of(name));
    }
    if out.is_empty() {
        out = format!("--max-casm: no class has more than {most} felts of CASM\n");
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn size(felts: Option<u64>) -> Value {
        json!({ "casm_felts": { "old": 1, "new": felts }, "casm_limit": { "felts": 81920 } })
    }

    #[test]
    fn the_limit_is_a_part_or_a_number() {
        assert_eq!(most("98%"), Ok(Most::Share(98)));
        assert_eq!(most("80000"), Ok(Most::Felts(80000)));
        assert_eq!(Most::Share(98).felts(81920), 80281);
        for wrong in ["0%", "101%", "0", "9.5%", "-1", "x", ""] {
            assert!(most(wrong).is_err(), "{wrong}");
        }
    }

    #[test]
    fn a_class_near_the_limit_has_a_warning() {
        assert_eq!(share(&size(Some(80810))).as_deref(), Some("98.7%"));
        assert_eq!(share(&size(Some(81920))).as_deref(), Some("100.0%"));
        assert_eq!(warning(&size(Some(70000))), None);
        assert_eq!(warning(&size(None)), None);
        let near = warning(&size(Some(80810))).unwrap_or_default();
        assert!(near.starts_with("only 1,110 felts are left"), "{near}");
        let above = warning(&size(Some(81921))).unwrap_or_default();
        assert!(above.contains("1 felts above the limit"), "{above}");
    }

    #[test]
    fn an_unknown_size_is_not_small() {
        let class =
            |name: &str, felts| json!({ "name": name, "result": "changed", "size": size(felts) });
        let gone = json!({ "name": "gone", "result": "removed" });
        let classes = [class("a", Some(80282)), class("b", Some(80281)), class("c", None), gone];
        let found = judge(Most::Share(98), 81920, &classes);
        assert_eq!(
            found,
            json!({ "felts": 80281, "over": [{ "name": "a", "felts": 80282 }], "unknown": ["c"] })
        );
        let text = text(&json!({ "max_casm": found })).unwrap_or_default();
        assert!(
            text.contains("TOO LARGE: a has 80,282 felts") && text.contains("of c is unknown"),
            "{text}"
        );
    }
}
