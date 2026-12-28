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

use super::cairo;
use super::front;
use super::place::{Map, Place};
use super::premises::Premises;
use crate::class::{Decoded, abi, decode, points, position as place_of};
use crate::names::{false_name, from_debug, interface, normal};
use crate::process::tool;
use crate::run::Compiled;
use crate::scratch::Scratch;
use crate::{Failure, canonical, oracle};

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
pub(super) const ORIGINAL: &str = "original.contract_class.json";
pub(super) const ORIGINAL_SIERRA: &str = "original.sierra.json";
pub(super) const ORIGINAL_COSTS: &str = "original.costs.json";
pub(super) const SIGNATURES: &str = "signatures.json";
pub(super) const ENTRIES: &str = "class-entries.json";

/// Why a program was not compiled.
#[derive(Debug)]
pub(crate) struct Refusal {
    pub(super) stage: &'static str,
    pub(crate) reason: String,
    pub(super) place: Option<Place>,
    pub(super) help: Option<String>,
    /// The edition in which the front end read the source.
    pub(super) edition: Option<String>,
    /// Whether the other front end could say something else.
    pub(super) ask: bool,
}

impl Refusal {
    /// Whether the front end does not know a part of Cairo. This says nothing about the program.
    pub(super) fn unsupported(&self) -> bool {
        front::unsupported(&self.reason)
    }
}

/// What the front end says about a program that it accepts.
pub(super) struct Warning {
    pub(super) text: String,
    pub(super) place: Option<Place>,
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

/// An entry point of a contract class.
pub(super) struct Entry {
    pub(super) kind: &'static str,
    pub(super) selector: String,
    /// The selector as a number.
    pub(super) number: BigUint,
    /// A name whose hash is the selector.
    pub(super) name: Option<String>,
    /// A name that the class gives the function, although its hash is another selector.
    pub(super) false_name: Option<String>,
    /// The Sierra function, by its position in the program.
    pub(super) function: usize,
    /// Where its CASM starts.
    pub(super) offset: u64,
}

pub(super) struct Unit {
    pub(super) name: String,
    pub(super) metered: bool,
    /// The edition of the Cairo source. A class does not name one.
    pub(super) edition: Option<String>,
    pub(super) warnings: Vec<Warning>,
    pub(super) work: Scratch,
    pub(super) files: BTreeMap<&'static str, Vec<u8>>,
    /// Digests of the user's source files. `hc` finds them, not the front end.
    pub(super) sources: BTreeMap<String, String>,
    pub(super) program: SierraProgram,
    pub(super) budgets: Option<BTreeMap<usize, i64>>,
    pub(super) map: Map,
    pub(super) entries: Vec<Entry>,
    /// The first word of each function in the CASM.
    pub(super) starts: Vec<usize>,
    /// For a contract class, the hashes of the compiled class that has this CASM.
    pub(super) compiled: Value,
    /// Why the official compiler makes no compiled class of a contract class.
    pub(super) official_refusal: Option<String>,
    /// The places of the premises, after the complete check accepted the program.
    pub(super) premises: Option<Premises>,
    /// The files with a Starknet contract. `hc` compiles their functions as an ordinary program.
    pub(super) contracts: Vec<String>,
    /// The official front end made the Sierra. Then no claim can be about the source.
    pub(super) official: bool,
    /// The Cairo source of a class, if the user gives it to compare with.
    pub(super) asked: Option<cairo::Asked>,
}

impl Unit {
    /// What a runner needs.
    pub(super) fn code(self) -> Result<Compiled> {
        let bytes = |name| self.bytes(name).map(<[u8]>::to_vec).context("a file is missing");
        let (sierra, casm) = (bytes(SIERRA)?, bytes(CASM)?);
        Ok(Compiled { name: self.name, metered: self.metered, sierra, casm })
    }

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

    /// A program that is compiled with gas has no gas counter if nothing in it can run out of gas.
    pub(super) fn counter(&self) -> bool {
        self.program.types.iter().any(|t| t.long.generic == "GasBuiltin")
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
        self.asked.as_ref().map_or(Ok(()), cairo::Asked::unchanged)
    }

    /// Ask the oracle for the gas costs of this Sierra. An unmetered program needs them only
    /// for a check that asks for a cost table anyway.
    pub(super) fn costs(&mut self) -> Result<()> {
        if self.files.contains_key(COSTS) {
            return Ok(());
        }
        self.price(SIERRA, COSTS, self.budgets.clone().as_ref())
    }

    fn price(
        &mut self,
        sierra: &str,
        costs: &'static str,
        budgets: Option<&BTreeMap<usize, i64>>,
    ) -> Result<()> {
        let mut command = Command::new(oracle());
        command.arg("gas-costs").arg(self.path(sierra)).arg("-o").arg(self.path(costs));
        if let Some(budgets) = budgets {
            let file = self.path("budgets.json");
            fs::write(&file, serde_json::to_vec(budgets)?)?;
            command.arg("--entry-costs").arg(file);
        }
        tool(&mut command, "hc-oracle (set HC_ORACLE)")?;
        let bytes = fs::read(self.path(costs)).context("hc-oracle wrote no gas costs")?;
        let table: Value = serde_json::from_slice(&bytes).context("invalid gas costs")?;
        ensure!(
            table["upstream"] == TARGET.upstream() && table["sierra_sha256"] == self.digest(sierra),
            "the gas costs from hc-oracle belong to another program or Cairo version"
        );
        self.files.insert(costs, bytes);
        Ok(())
    }

    /// Stage the class to compare with. Its Sierra needs a price table, but no CASM.
    pub(super) fn original(&mut self, bytes: Vec<u8>, class: &Value) -> Result<()> {
        let folder = self.path("original");
        self.put(ORIGINAL, bytes)?;
        let Decoded { sierra, prices, .. } = decode(class, &self.path(ORIGINAL), &folder)?;
        self.put(ORIGINAL_SIERRA, serde_json::to_vec(&sierra).context("encoding Sierra")?)?;
        self.price(ORIGINAL_SIERRA, ORIGINAL_COSTS, Some(&prices))
    }

    /// Give each entry point the offset that its function has in the CASM, and stage the tables of both
    /// classes for the checker. All three lists of the class are there, also an empty one, because a check
    /// must not take a list that nobody wrote for a class without such entry points.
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
        let tables = json!({
            "external": rows("external"), "constructor": rows("constructor"),
            "l1_handler": rows("l1-handler"),
        });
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
                    edition: None,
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
        let start = |f: &hc_sierra::Function| compiled.statements.get(f.entry).map(|s| s.start);
        let starts: Option<_> = self.program.functions.iter().map(start).collect();
        self.starts = starts.context("a function has no code")?;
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

/// Show a path the way the user would type it. `typed` is the directory of the input.
pub(super) fn display(path: &Path, typed: &Path) -> String {
    let full = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let near = if typed.as_os_str().is_empty() { Path::new(".") } else { typed };
    let rest = near.canonicalize().ok().and_then(|dir| full.strip_prefix(dir).ok());
    rest.map_or_else(|| full.clone(), |rest| typed.join(rest)).display().to_string()
}

/// Compile the Sierra of a contract class. The Cairo source is not part of a class.
pub(super) fn class(path: &Path, bytes: Vec<u8>, class: &Value) -> Result<Unit, Stop> {
    let work = Scratch::new(&std::env::temp_dir())?;
    let (input, out) = (work.path(CLASS), work.path("class"));
    fs::write(&input, &bytes).context("staging the class")?;
    let Decoded { sierra, program, prices, .. } = decode(class, &input, &out)?;
    let mut unit = Unit {
        name: path.display().to_string(),
        metered: true,
        edition: None,
        warnings: Vec::new(),
        work,
        files: BTreeMap::new(),
        sources: BTreeMap::new(),
        program,
        budgets: Some(prices),
        map: Map { files: Vec::new(), lowered: None },
        entries: entries(class)?,
        starts: Vec::new(),
        compiled: Value::Null,
        official_refusal: None,
        premises: None,
        contracts: Vec::new(),
        official: false,
        asked: None,
    };
    unit.put(CLASS, bytes)?;
    unit.put(SIERRA, serde_json::to_vec(&sierra).context("encoding Sierra")?)?;
    let mut unit = unit.finish()?;
    unit.tables()?;
    Ok(unit)
}

fn entries(class: &Value) -> Result<Vec<Entry>> {
    let labels = class["sierra_program_debug_info"]["user_func_names"].as_array();
    let label = |index: usize| {
        labels?.iter().find(|row| row[0].as_u64() == u64::try_from(index).ok())?[1].as_str()
    };
    let names = interface(&abi(class));
    let entry = |(kind, point): (&'static str, &Value)| {
        let selector = point["selector"].as_str().context("missing selector")?.to_owned();
        let digits = selector.strip_prefix("0x").context("a selector does not start with 0x")?;
        let number = BigUint::parse_bytes(digits.as_bytes(), 16).context("a wrong selector")?;
        let function = place_of(point)?;
        let known = names.get(&normal(&selector)).cloned();
        let name = known.or_else(|| from_debug(label(function)?, &selector));
        let false_name = label(function).and_then(|label| false_name(label, &selector));
        Ok(Entry { kind, selector, number, name, false_name, function, offset: 0 })
    };
    points(class)?.into_iter().map(entry).collect()
}
