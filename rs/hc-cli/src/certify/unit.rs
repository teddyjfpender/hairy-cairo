//! Compile the input into private files that the checks can read.
//!
//! A program that the compiler refuses gives a `Refusal`. Every other failure is an error.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::{CairoTarget, sha256_hex};
use hc_sierra::SierraProgram;
use num_bigint::BigUint;
use serde_json::{Value, json};

use super::place::{Map, Place};
use crate::scratch::Scratch;
use crate::{Failure, canonical, oracle, process};

pub(super) const TARGET: CairoTarget = CairoTarget::V2_22_0;
pub(super) const SOURCE: &str = "program.cairo";
pub(super) const SIERRA: &str = "sierra.json";
pub(super) const CASM: &str = "casm.json";
pub(super) const CERT: &str = "cert.json";
pub(super) const GAS: &str = "gas.json";
pub(super) const COSTS: &str = "costs.json";
pub(super) const LIR: &str = "lir.json";
pub(super) const LIR_CERT: &str = "lir-cert.json";
pub(super) const CLASS: &str = "input.contract_class.json";
pub(super) const ENTRIES: &str = "class-entries.json";

/// Why a program was not compiled.
#[derive(Debug)]
pub(crate) struct Refusal {
    pub(super) stage: &'static str,
    pub(crate) reason: String,
    pub(super) place: Option<Place>,
    pub(super) help: Option<String>,
    /// Whether the other front end could say something else.
    pub(super) ask: bool,
}

pub(crate) enum Stop {
    Refused(Box<Refusal>),
    Error(anyhow::Error),
}

impl From<anyhow::Error> for Stop {
    fn from(e: anyhow::Error) -> Self {
        Self::Error(e)
    }
}

/// An entry point of a contract class. The name is debug information, and nothing checks it.
pub(super) struct Entry {
    pub(super) kind: &'static str,
    pub(super) selector: String,
    pub(super) number: BigUint,
    pub(super) name: Option<String>,
    /// The Sierra function, by its position in the program.
    pub(super) function: usize,
    /// Where its CASM starts.
    pub(super) offset: u64,
}

pub(super) struct Unit {
    pub(super) name: String,
    pub(super) metered: bool,
    pub(super) work: Scratch,
    pub(super) files: BTreeMap<&'static str, Vec<u8>>,
    /// Digests of the user's source files. `hc` finds them, not the front end.
    pub(super) sources: BTreeMap<String, String>,
    pub(super) program: SierraProgram,
    pub(super) budgets: Option<BTreeMap<usize, i64>>,
    pub(super) map: Map,
    pub(super) entries: Vec<Entry>,
    /// The official front end made the Sierra. Then no claim can be about the source.
    pub(super) official: bool,
}

impl Unit {
    pub(super) fn path(&self, name: &str) -> PathBuf {
        self.work.path(name)
    }

    pub(super) fn work(&self) -> &Scratch {
        &self.work
    }

    pub(super) fn bytes(&self, name: &str) -> Option<&[u8]> {
        self.files.get(name).map(Vec::as_slice)
    }

    pub(super) fn digest(&self, name: &str) -> Value {
        self.bytes(name).map_or(Value::Null, |bytes| json!(sha256_hex(bytes)))
    }

    pub(super) fn files(&self) -> &BTreeMap<&'static str, Vec<u8>> {
        &self.files
    }

    pub(super) fn put(&mut self, name: &'static str, bytes: Vec<u8>) -> Result<()> {
        fs::write(self.path(name), &bytes)?;
        self.files.insert(name, bytes);
        Ok(())
    }

    /// The checkers read these files. A change under their hands makes every answer useless.
    pub(super) fn unchanged(&self) -> Result<()> {
        for (name, bytes) in &self.files {
            ensure!(fs::read(self.path(name))? == *bytes, "{name} changed during the checks");
        }
        Ok(())
    }

    /// Ask the oracle for the gas costs of this Sierra. An unmetered program needs them only
    /// for a check that asks for a cost table anyway.
    pub(super) fn costs(&mut self) -> Result<()> {
        if self.files.contains_key(COSTS) {
            return Ok(());
        }
        let mut command = Command::new(oracle());
        command.arg("gas-costs").arg(self.path(SIERRA)).arg("-o").arg(self.path(COSTS));
        if let Some(budgets) = &self.budgets {
            let file = self.path("budgets.json");
            fs::write(&file, serde_json::to_vec(budgets)?)?;
            command.arg("--entry-costs").arg(file);
        }
        tool(&mut command, "hc-oracle (set HC_ORACLE)")?;
        let bytes = fs::read(self.path(COSTS)).context("hc-oracle wrote no gas costs")?;
        let table: Value = serde_json::from_slice(&bytes).context("invalid gas costs")?;
        ensure!(
            table["upstream"] == TARGET.upstream() && table["sierra_sha256"] == self.digest(SIERRA),
            "the gas costs from hc-oracle belong to another program or Cairo version"
        );
        self.files.insert(COSTS, bytes);
        Ok(())
    }

    /// Give each entry point the offset that its function has in the CASM, and stage the tables of both
    /// classes for the checker. It has no model of a message from L1.
    fn tables(&mut self) -> Result<()> {
        let cert: Value = serde_json::from_slice(self.bytes(CERT).context("missing certificate")?)?;
        for entry in &mut self.entries {
            let start = cert["functions"][entry.function]["entry_pc"].as_u64();
            entry.offset = start.context("the certificate gives an entry point no offset")?;
        }
        let rows = |kind: &str| {
            let rows = self.entries.iter().filter(|e| e.kind == kind);
            rows.map(|e| json!([e.number.to_string(), e.function, e.offset])).collect::<Vec<_>>()
        };
        let tables = json!({"external": rows("external"), "constructor": rows("constructor")});
        self.put(ENTRIES, canonical(&tables)?)
    }

    /// Compile Sierra to CASM and stage every file.
    pub(super) fn finish(mut self) -> Result<Self, Stop> {
        let sierra = self.bytes(SIERRA).context("missing Sierra")?;
        let compiled = crate::lower(&self.program, self.metered, self.budgets.as_ref()).map_err(
            |e| match e {
                Failure::Unsupported(reason) => Stop::Refused(Box::new(Refusal {
                    stage: "Sierra to CASM",
                    reason,
                    place: None,
                    help: Some(
                        "The compiler does not support an operation in this program.".into(),
                    ),
                    ask: false,
                })),
                Failure::Other(e) => Stop::Error(e.context("compiling Sierra to CASM")),
            },
        )?;
        let artifact = hc_compile::certificate::casm_artifact(&compiled, "hc 0.0.0")
            .map_err(|e| anyhow::anyhow!("{e}"))?;
        let claims = hc_compile::certificate::Claims::Registry;
        let cert = hc_compile::certificate::v1_for(TARGET, &self.program, &compiled, claims)
            .map_err(|e| anyhow::anyhow!("{e}"))?;
        let gas = hc_compile::certificate::gas_meta_for(TARGET, &self.program, &compiled, sierra);
        let mut casm = serde_json::to_vec(&artifact).context("encoding CASM")?;
        casm.push(b'\n');
        self.put(CASM, casm)?;
        self.put(CERT, canonical(&cert)?)?;
        if self.metered {
            self.put(GAS, canonical(&gas)?)?;
            self.costs().map_err(|e| {
                e.context("no gas costs. Install hc-oracle, or use --no-gas to compile without a gas counter")
            })?;
        }
        Ok(self)
    }
}

/// Run a program of the toolchain that has no good reason to refuse.
fn tool(command: &mut Command, name: &str) -> Result<()> {
    let output = process::output(command).with_context(|| format!("cannot run {name}"))?;
    ensure!(
        output.status.success(),
        "{name} failed ({}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr).trim()
    );
    Ok(())
}

/// Show a path the way the user would type it. `typed` is the directory of the input.
pub(super) fn display(path: &Path, typed: &Path) -> String {
    let full = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let near = if typed.as_os_str().is_empty() { Path::new(".") } else { typed };
    let rest = near.canonicalize().ok().and_then(|dir| full.strip_prefix(dir).ok());
    rest.map_or_else(|| full.clone(), |rest| typed.join(rest)).display().to_string()
}

/// The gas that Starknet takes before it calls an entry point.
const ENTRY_POINT_COST: i64 = 10_000;

/// Read the Sierra and the entry points of a class without `hc-oracle`. The keys of the map are
/// the first statements of the functions that the entry points name.
fn decode(class: &Value) -> Result<(Value, SierraProgram, BTreeMap<usize, i64>)> {
    let sierra = hc_sierra::class_sierra(&class["sierra_program"]).map_err(anyhow::Error::msg)?;
    let program = hc_sierra::parse_json(&serde_json::to_vec(&sierra)?)?;
    let mut budgets = BTreeMap::new();
    for (_, point) in points(class)? {
        let index = point["function_idx"].as_u64().and_then(|n| usize::try_from(n).ok());
        let function = index.and_then(|n| program.functions.get(n));
        budgets
            .insert(function.context("an entry point names no function")?.entry, ENTRY_POINT_COST);
    }
    Ok((sierra, program, budgets))
}

/// Compile the Sierra of a contract class. The Cairo source is not part of a class.
///
/// Two programs read the class. The checks get what this one read, and `hc-oracle` must agree.
pub(super) fn class(path: &Path, bytes: Vec<u8>, class: &Value) -> Result<Unit, Stop> {
    let work = Scratch::new(&std::env::temp_dir())?;
    let (input, out) = (work.path(CLASS), work.path("class"));
    fs::write(&input, &bytes).context("staging the class")?;
    let mut command = Command::new(oracle());
    command.arg("class-inputs").arg(&input).arg("-o").arg(&out);
    tool(&mut command, "hc-oracle (set HC_ORACLE)")
        .context("reading the Sierra program of the class")?;
    let (sierra, program, entry_costs) =
        decode(class).context("reading the Sierra program of the class")?;
    let other = fs::read(out.join("input.sierra.json")).context("hc-oracle wrote no Sierra")?;
    let other: Value = serde_json::from_slice(&other).context("invalid Sierra from hc-oracle")?;
    let budgets = fs::read_to_string(out.join("input.entries.json"))
        .context("hc-oracle wrote no entry points")?;
    let budgets = hc_core::entry::parse(&budgets).map_err(anyhow::Error::msg)?;
    if other != sierra || budgets != entry_costs {
        return Err(anyhow::anyhow!(
            "hc-oracle gave another Sierra program or other entry points than the class has"
        )
        .into());
    }
    let mut unit = Unit {
        name: path.display().to_string(),
        metered: true,
        work,
        files: BTreeMap::new(),
        sources: BTreeMap::new(),
        program,
        budgets: Some(budgets),
        map: Map { files: Vec::new(), lowered: None },
        entries: entries(class)?,
        official: false,
    };
    unit.put(CLASS, bytes)?;
    unit.put(SIERRA, serde_json::to_vec(&sierra).context("encoding Sierra")?)?;
    let mut unit = unit.finish()?;
    unit.tables()?;
    Ok(unit)
}

/// The rows of the three lists of entry points, with their kinds.
fn points(class: &Value) -> Result<Vec<(&'static str, &Value)>> {
    let mut rows = Vec::new();
    for (key, kind) in
        [("EXTERNAL", "external"), ("L1_HANDLER", "l1-handler"), ("CONSTRUCTOR", "constructor")]
    {
        let points = class["entry_points_by_type"][key].as_array();
        let points = points.with_context(|| format!("the class has no list {key}"))?;
        rows.extend(points.iter().map(|point| (kind, point)));
    }
    Ok(rows)
}

fn entries(class: &Value) -> Result<Vec<Entry>> {
    let names = class["sierra_program_debug_info"]["user_func_names"].as_array();
    let name = |index: &Value| {
        let full = names?.iter().find(|row| row[0] == *index)?[1].as_str()?;
        // Drop the generic arguments, then the modules.
        full.split("::<").next()?.rsplit("::").next().map(str::to_owned)
    };
    let entry = |(kind, point): (&'static str, &Value)| {
        let selector = point["selector"].as_str().context("missing selector")?.to_owned();
        let digits = selector.strip_prefix("0x").context("a selector does not start with 0x")?;
        let number = BigUint::parse_bytes(digits.as_bytes(), 16).context("a wrong selector")?;
        let function = point["function_idx"].as_u64().and_then(|n| usize::try_from(n).ok());
        let function = function.context("an entry point names no function")?;
        let name = name(&point["function_idx"]);
        Ok(Entry { kind, selector, number, name, function, offset: 0 })
    };
    points(class)?.into_iter().map(entry).collect()
}
