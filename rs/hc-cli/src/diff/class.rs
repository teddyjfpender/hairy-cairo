//! What `hc diff` knows about one contract class. It reads the file on its own and runs no other
//! program, except for the size of the machine code.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use anyhow::{Context, Result, anyhow, bail};
use hc_core::sha256_hex;
use serde_json::{Value, json};

use super::program::{Names, Program};
use super::titles;
use crate::lines::Places;
use crate::{identity, process, scratch::Scratch};

const KINDS: [(&str, &str); 3] =
    [("CONSTRUCTOR", "constructor"), ("EXTERNAL", "external"), ("L1_HANDLER", "l1_handler")];
/// The parts of a class file that the network sees.
const PROGRAM: [&str; 4] =
    ["sierra_program", "contract_class_version", "entry_points_by_type", "abi"];
/// The official compiler takes seconds. A longer run is a fault.
const PATIENCE: Duration = Duration::from_secs(300);

/// Kind and selector, by which entry points of two classes belong together.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Key {
    pub(super) kind: &'static str,
    pub(super) selector: String,
}

#[derive(Debug)]
pub(super) struct Class {
    pub(super) path: PathBuf,
    /// Without debug data. The ABI is JSON, also if the file has it as text.
    pub(super) seen: Value,
    pub(super) program: Program,
    pub(super) entries: BTreeMap<Key, usize>,
    pub(super) places: Places,
    /// The class hash and the digest of the file. The hash is null if nobody could compute it.
    pub(super) identity: Value,
    /// The versions of Sierra and of the compiler that the class names.
    pub(super) versions: [String; 2],
}

impl Class {
    pub(super) fn read(path: &Path) -> Result<Self> {
        Self::decode(path).with_context(|| format!("reading {}", path.display()))
    }

    fn decode(path: &Path) -> Result<Self> {
        let bytes = std::fs::read(path)?;
        let mut class: Value = serde_json::from_slice(&bytes).context("this is not valid JSON")?;
        let words = &class["sierra_program"];
        if !words.is_array() || !class["entry_points_by_type"].is_object() {
            bail!(
                "this is not a Sierra class. Scarb writes them as *.contract_class.json, and not as \
                 *.compiled_contract_class.json"
            );
        }
        let versions = hc_sierra::class_versions(words).map_err(|e| anyhow!(e))?;
        let sierra = hc_sierra::class_sierra(words).map_err(|e| anyhow!(e))?;
        let sierra = hc_sierra::parse_json(&serde_json::to_vec(&sierra)?)?;
        class["abi"] = crate::class::abi(&class);
        let labels = |key: &str| {
            let rows = class["sierra_program_debug_info"][key].as_array().into_iter().flatten();
            rows.filter_map(|row| Some((row[0].as_u64()?, row[1].as_str()?.to_owned())))
        };
        let mut types = titles::of_types(&sierra, &class["abi"]);
        types.extend(labels("type_names"));
        let names = Names { types, functions: labels("user_func_names").collect() };
        let program = Program::new(sierra, names)?;
        let mut entries = BTreeMap::new();
        for (tag, kind) in KINDS {
            for point in class["entry_points_by_type"][tag].as_array().into_iter().flatten() {
                let selector =
                    point["selector"].as_str().context("an entry point has no selector")?;
                let position = point["function_idx"].as_u64().and_then(|n| usize::try_from(n).ok());
                let position = position.context("an entry point names no function")?;
                program.function(position)?;
                let key = Key { kind, selector: crate::names::normal(selector) };
                if entries.insert(key, position).is_some() {
                    bail!("two entry points have the selector {selector}");
                }
            }
        }
        let places = Places::of(&class);
        // The comparison does not need the hash, so it goes on without the official library.
        let identity = identity::class(path, &bytes).unwrap_or_else(|error| {
            json!({ "class_hash": null, "file_sha256": sha256_hex(&bytes), "reason": format!("{error:#}") })
        });
        let seen = PROGRAM.iter().map(|key| ((*key).to_owned(), class[*key].take())).collect();
        Ok(Self {
            path: path.to_owned(),
            seen: Value::Object(seen),
            identity,
            program,
            entries,
            places,
            versions,
        })
    }

    /// A statement for the report: its function, and the closest line of the source.
    pub(super) fn place(&self, function: usize, statement: usize) -> Value {
        let mut inside = self.program.statements_of(function);
        inside.start = inside.start.min(statement);
        let place = self.places.near(&inside, statement);
        json!({
            "statement": statement, "function": self.program.known_name(function),
            "file": place.map(|p| &p.file), "line": place.map(|p| p.line),
        })
    }

    pub(super) fn felts(&self) -> usize {
        self.seen["sierra_program"].as_array().map_or(0, Vec::len)
    }

    /// The length of the machine code that the official compiler 2.22.0 makes, or why it is unknown.
    pub(super) fn compiled(&self) -> Result<u64> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        // The official reader takes an ABI only as JSON, and the size does not depend on it.
        let mut bare = self.seen.clone();
        bare["abi"] = json!([]);
        let (class, out) = (scratch.path("class.json"), scratch.path("size.json"));
        std::fs::write(&class, bare.to_string())?;
        let mut command = Command::new(crate::oracle());
        command.arg("class-gas").arg(&class).arg("-o").arg(&out);
        let run = process::bounded(&mut command, PATIENCE)
            .context("cannot run hc-oracle (set HC_ORACLE)")?;
        if !run.status.success() {
            let reason = String::from_utf8_lossy(&run.stderr);
            let reason = reason.lines().next().unwrap_or_default().trim_start_matches("Error: ");
            bail!("the official compiler does not take the class: {reason}");
        }
        let answer: Value = serde_json::from_slice(&std::fs::read(out)?)?;
        answer["casm_felts"].as_u64().context("hc-oracle gave no size")
    }
}
