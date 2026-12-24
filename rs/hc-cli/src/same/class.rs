//! What `hc same` knows about one contract class: its entry points, their names, and the source
//! line of a statement.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anyhow::{Context, Result, bail};
use num_bigint::BigUint;
use serde_json::{Value, json};
use sha3::{Digest, Keccak256};

use crate::process;

/// Annotation that Scarb writes with the setting in [`SETTING`].
const PLACES: &str = "/sierra_program_debug_info/annotations/github.com~1software-mansion~1cairo-coverage/statements_code_locations";
/// The Scarb setting that puts source places into a class.
pub(super) const SETTING: &str =
    "[profile.dev.cairo]\nunstable-add-statements-code-locations-debug-info = true";
const KINDS: [(&str, &str); 3] =
    [("CONSTRUCTOR", "constructor"), ("EXTERNAL", "external"), ("L1_HANDLER", "l1_handler")];
/// Decoding a class takes seconds. A longer run is a fault.
const PATIENCE: Duration = Duration::from_secs(600);

/// Kind and selector, by which entry points of two classes belong together.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Key {
    pub(super) kind: &'static str,
    pub(super) selector: String,
}

#[derive(Debug)]
pub(super) struct Class {
    pub(super) path: PathBuf,
    /// The decoded Sierra program.
    pub(super) sierra: PathBuf,
    /// Function by entry point.
    pub(super) entries: BTreeMap<Key, usize>,
    pub(super) abi: Value,
    pub(super) has_places: bool,
    names: BTreeMap<String, String>,
    /// First statement and name of each function, in the order of the statements.
    functions: Vec<(usize, String)>,
    /// Name by position.
    by_position: Vec<String>,
    places: BTreeMap<usize, (String, u64)>,
}

/// The selector of a name, in the form that classes use.
fn selector(name: &str) -> String {
    let mut hash: [u8; 32] = Keccak256::digest(name.as_bytes()).into();
    hash[0] &= 3;
    normal(&BigUint::from_bytes_be(&hash).to_str_radix(16))
}

/// A hexadecimal number without zeros in front.
pub(super) fn normal(text: &str) -> String {
    let digits = text.trim_start_matches("0x").trim_start_matches('0').to_lowercase();
    format!("0x{}", if digits.is_empty() { "0" } else { &digits })
}

impl Class {
    /// Reads a class file, and decodes its program into the new directory `scratch`.
    pub(super) fn read(path: &Path, scratch: &Path) -> Result<Self> {
        let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let mut class: Value = serde_json::from_slice(&bytes)
            .with_context(|| format!("{} is not valid JSON", path.display()))?;
        if class.get("sierra_program").is_none() {
            bail!(
                "{} has no Sierra program. This command takes Sierra classes, which Scarb writes as \
                 *.contract_class.json",
                path.display()
            );
        }
        let abi = match class["abi"].take() {
            Value::String(text) => serde_json::from_str(&text).unwrap_or(Value::Null),
            abi => abi,
        };
        // The network gives the ABI as text, which the official reader does not take.
        let bare = scratch.with_extension("class.json");
        std::fs::write(&bare, serde_json::to_vec(&class)?)?;
        let run = process::bounded(
            Command::new(crate::oracle()).arg("class-inputs").arg(&bare).arg("-o").arg(scratch),
            PATIENCE,
        )
        .context("cannot run hc-oracle (set HC_ORACLE)")?;
        if !run.status.success() {
            bail!("{}: {}", path.display(), String::from_utf8_lossy(&run.stderr).trim());
        }
        let sierra = scratch.join("input.sierra.json");
        let program = hc_sierra::parse_json(&std::fs::read(&sierra)?)
            .map_err(|e| anyhow::anyhow!("{}: {e}", path.display()))?;

        let labels: BTreeMap<u64, &str> = class
            .pointer("/sierra_program_debug_info/user_func_names")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .filter_map(|row| Some((row[0].as_u64()?, row[1].as_str()?)))
            .collect();
        let by_position: Vec<String> = program
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| labels.get(&f.id.0).map_or_else(|| format!("function {i}"), |n| plain(n)))
            .collect();
        let mut functions: Vec<_> =
            program.functions.iter().map(|f| f.entry).zip(by_position.iter().cloned()).collect();
        functions.sort();

        let mut entries = BTreeMap::new();
        for (tag, kind) in KINDS {
            for point in class["entry_points_by_type"][tag].as_array().into_iter().flatten() {
                let (Some(text), Some(index)) =
                    (point["selector"].as_str(), point["function_idx"].as_u64())
                else {
                    bail!("{} has an entry point of an unknown form", path.display());
                };
                let index = usize::try_from(index)?;
                if index >= by_position.len() {
                    bail!("{} has an entry point without a function", path.display());
                }
                entries.insert(Key { kind, selector: normal(text) }, index);
            }
        }
        let mut names = BTreeMap::new();
        collect(&abi, &mut names);
        let places: BTreeMap<usize, (String, u64)> = class
            .pointer(PLACES)
            .and_then(Value::as_object)
            .into_iter()
            .flatten()
            .filter_map(|(at, list)| Some((at.parse().ok()?, innermost(list)?)))
            .collect();
        Ok(Self {
            path: path.to_owned(),
            sierra,
            entries,
            abi,
            has_places: !places.is_empty(),
            names,
            functions,
            by_position,
            places,
        })
    }

    /// The name of an entry point in the source.
    pub(super) fn name(&self, key: &Key) -> Option<String> {
        self.names.get(&key.selector).cloned().or_else(|| {
            let function = self.by_position.get(*self.entries.get(key)?)?;
            // The compiler calls it Contract::__wrapper__Impl__name.
            Some(function.rsplit("::").next()?.rsplit("__").next()?.to_owned())
        })
    }

    /// A statement for the report: its function and the closest source line at or before it.
    pub(super) fn place(&self, statement: usize) -> Value {
        let at = self.functions.partition_point(|(entry, _)| *entry <= statement);
        let function = at.checked_sub(1).map(|i| &self.functions[i]);
        let first = function.map_or(0, |(entry, _)| *entry);
        let place = self.places.range(first..=statement).next_back();
        json!({
            "statement": statement,
            "function": function.map(|(_, name)| name),
            "file": place.map(|(_, (file, _))| file),
            "line": place.map(|(_, (_, line))| line),
        })
    }
}

/// Names of entry points in an ABI, by selector.
fn collect(items: &Value, names: &mut BTreeMap<String, String>) {
    for item in items.as_array().into_iter().flatten() {
        match (item["type"].as_str(), item["name"].as_str()) {
            (Some("interface"), _) => collect(&item["items"], names),
            (Some("function" | "constructor" | "l1_handler"), Some(name)) => {
                names.insert(selector(name), name.to_owned());
            }
            _ => {}
        }
    }
}

/// The name of a function without its generic arguments.
fn plain(name: &str) -> String {
    let (mut out, mut depth) = (String::new(), 0usize);
    for c in name.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            c if depth == 0 => out.push(c),
            _ => {}
        }
    }
    out.replace("::::", "::").trim_end_matches("::").to_owned()
}

/// The innermost place outside the core library. The compiler lists the places from the inside out.
fn innermost(list: &Value) -> Option<(String, u64)> {
    list.as_array()?.iter().find_map(|entry| {
        // Code from a macro has the path of its file, and the macro in brackets.
        let path = entry[0].as_str()?.split('[').next()?;
        let library = ["/registry/std/", "/corelib/src/"].iter().any(|part| path.contains(part));
        let line = entry.pointer("/1/start/line")?.as_u64()?;
        (!library).then(|| (short(path), line + 1))
    })
}

/// A path without what differs from one computer to the next, if possible.
fn short(path: &str) -> String {
    for marker in ["/registry/src/", "/git/checkouts/"] {
        if let Some((_, rest)) = path.split_once(marker)
            && let Some((_, rest)) = rest.split_once('/')
        {
            return rest.to_owned();
        }
    }
    let here = std::env::current_dir().and_then(|dir| dir.canonicalize());
    match here.ok().and_then(|dir| Path::new(path).strip_prefix(dir).ok().map(Path::to_path_buf)) {
        Some(inside) => inside.display().to_string(),
        None => path.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_have_the_selectors_of_starknet() {
        // The selector of `transfer` that all token contracts share.
        assert_eq!(
            selector("transfer"),
            "0x83afd3f4caedc6eebf44246fe54e38c95e3179a5ec9ea81740eca5b482d12e"
        );
        assert_eq!(normal("0x00aB"), "0xab");
    }

    #[test]
    fn function_names_lose_their_generic_arguments() {
        assert_eq!(plain("a::b::<c::D, e::<f>>::g"), "a::b::g");
        assert_eq!(plain("a::Vault::__wrapper__Impl__get::<x>"), "a::Vault::__wrapper__Impl__get");
    }

    #[test]
    fn places_skip_the_core_library() {
        let list = json!([
            ["/c/registry/std/v2.22.0/core/src/array.cairo", { "start": { "line": 9 } }],
            ["/c/registry/src/index/token-1.0.0/src/lib.cairo[storage]", { "start": { "line": 4 } }],
            ["/w/src/lib.cairo", { "start": { "line": 1 } }]
        ]);
        assert_eq!(innermost(&list), Some(("token-1.0.0/src/lib.cairo".into(), 5)));
    }
}
