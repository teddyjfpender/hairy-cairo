//! The places in the source that Scarb can write into a contract class.

use std::collections::BTreeMap;
use std::ops::Range;
use std::path::Path;

use serde_json::Value;

/// Annotation that Scarb writes with the setting in [`SETTING`].
const PLACES: &str = "/sierra_program_debug_info/annotations/github.com~1software-mansion~1cairo-coverage/statements_code_locations";
/// The Scarb setting that puts source places into a class.
pub(crate) const SETTING: &str =
    "[profile.dev.cairo]\nunstable-add-statements-code-locations-debug-info = true";

/// How many statements after a statement still belong to the same line in most cases.
const AHEAD: usize = 5;

/// A line of the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Place {
    pub(crate) file: String,
    pub(crate) line: u64,
    /// Code that a macro or an attribute made. Its line is that of the attribute.
    generated: bool,
}

/// The line of each statement that has one.
#[derive(Debug, Default)]
pub(crate) struct Places(BTreeMap<usize, Place>);

impl Places {
    pub(crate) fn of(class: &Value) -> Self {
        let rows = class.pointer(PLACES).and_then(Value::as_object).into_iter().flatten();
        let here = std::env::current_dir().and_then(|dir| dir.canonicalize()).ok();
        let line = |list| innermost(list, here.as_deref());
        Self(rows.filter_map(|(at, list)| Some((at.parse().ok()?, line(list)?))).collect())
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The closest line at or before a statement of a function with these statements. A line that
    /// somebody wrote is better than the line of an attribute, also if it comes a few statements
    /// later.
    pub(crate) fn near(&self, function: &Range<usize>, statement: usize) -> Option<&Place> {
        let written = |place: &&Place| !place.generated;
        let mut before = self.0.range(function.start..=statement).rev().map(|(_, place)| place);
        let closest = before.next()?;
        if written(&closest) {
            return Some(closest);
        }
        let end = function.end.min(statement + 1 + AHEAD).max(statement + 1);
        let mut after = self.0.range(statement + 1..end).map(|(_, place)| place);
        before.find(written).or_else(|| after.find(written)).or(Some(closest))
    }
}

/// The innermost place outside the core library, if possible in code that somebody wrote. The compiler
/// lists the places from the inside out.
fn innermost(list: &Value, here: Option<&Path>) -> Option<Place> {
    let mut places = list.as_array()?.iter().filter_map(|entry| {
        // Code from a macro has the path of its file, and the macro in brackets.
        let path = entry[0].as_str()?.split('[').next()?;
        let library = ["/registry/std/", "/corelib/src/"].iter().any(|part| path.contains(part));
        let line = entry.pointer("/1/start/line")?.as_u64()? + 1;
        (!library).then(|| Place { file: short(path, here), line, generated: entry[2] == true })
    });
    let first = places.next()?;
    if first.generated {
        places.find(|place| !place.generated).or(Some(first))
    } else {
        Some(first)
    }
}

/// A path without what differs from one computer to the next, if possible. It starts at the current
/// directory `here` if that is above it.
fn short(path: &str, here: Option<&Path>) -> String {
    for marker in ["/registry/src/", "/git/checkouts/"] {
        if let Some((_, rest)) = path.split_once(marker)
            && let Some((_, rest)) = rest.split_once('/')
        {
            return rest.to_owned();
        }
    }
    match here.and_then(|dir| Path::new(path).strip_prefix(dir).ok()) {
        Some(inside) => inside.display().to_string(),
        // The directory of a package before `src` says enough about a build from somewhere else.
        None => match path.rfind("/src/").map(|at| (at, path[..at].rfind('/'))) {
            Some((_, Some(start))) => path[start + 1..].to_owned(),
            _ => path.to_owned(),
        },
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn places_skip_the_core_library_and_attributes() {
        let line = |file: &str, line, generated| Place { file: file.into(), line, generated };
        let at = |file: &str, line: u64, generated: bool| json!([file, { "start": { "line": line } }, generated]);
        let library = at("/c/registry/std/v2.22.0/core/src/array.cairo", 9, false);
        let token = at("/c/registry/src/index/token-1.0.0/src/lib.cairo[storage]", 4, false);
        let wrapper = at("/w/src/lib.cairo", 1, true);
        let written = at("/w/src/lib.cairo", 6, false);
        let places = innermost(&json!([library, token, written]), None);
        assert_eq!(places, Some(line("token-1.0.0/src/lib.cairo", 5, false)));
        assert_eq!(innermost(&json!([wrapper]), None), Some(line("w/src/lib.cairo", 2, true)));
        assert_eq!(
            innermost(&json!([wrapper, written]), None),
            Some(line("w/src/lib.cairo", 7, false))
        );
        assert_eq!(innermost(&json!([library]), None), None);

        assert_eq!(short("/w/a/src/x.cairo", Some(Path::new("/w"))), "a/src/x.cairo");
        assert_eq!(short("/w/a/src/x.cairo", Some(Path::new("/v"))), "a/src/x.cairo");
        assert_eq!(short("/w/a/src/x.cairo", Some(Path::new("/w/a"))), "src/x.cairo");

        let class = json!({ "sierra_program_debug_info": { "annotations": {
            "github.com/software-mansion/cairo-coverage": { "statements_code_locations": {
                "3": [written], "7": [wrapper], "20": [wrapper], "24": [written] } } } } });
        let places = Places::of(&class);
        assert_eq!(places.near(&(0..30), 9).map(|p| p.line), Some(7));
        assert_eq!(places.near(&(5..30), 9).map(|p| p.line), Some(2));
        assert_eq!(places.near(&(8..30), 9), None);
        assert_eq!(places.near(&(20..30), 20).map(|p| p.line), Some(7));
        assert_eq!(places.near(&(20..23), 20).map(|p| p.line), Some(2), "another function");
        assert!(Places::of(&json!({})).is_empty() && !places.is_empty());
    }
}
