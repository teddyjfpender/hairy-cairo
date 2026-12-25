//! Which system calls a function never makes, as `hc-check` proves it.

use std::collections::BTreeSet;
use std::process::Command;
use std::time::Duration;

use anyhow::{Context, Result, bail};
use serde_json::{Value, json};

use crate::diff::class::Class;
use crate::report::Basis;
use crate::scratch::Scratch;
use crate::{process, tool};

const FORMAT: &str = "hc-check/effects/v1";
/// The checker takes seconds for the largest classes of the network. A longer run is a fault.
const PATIENCE: Duration = Duration::from_secs(300);

/// The kinds of effects with the system calls that make them.
const EFFECTS: [(&str, &[&str]); 8] = [
    ("writes", &["storage_write_syscall"]),
    ("reads", &["storage_read_syscall"]),
    ("calls", &["call_contract_syscall", "meta_tx_v0_syscall"]),
    ("library calls", &["library_call_syscall"]),
    ("deploys", &["deploy_syscall"]),
    ("replaces the class", &["replace_class_syscall"]),
    ("emits", &["emit_event_syscall"]),
    ("messages to L1", &["send_message_to_l1_syscall"]),
];

/// The answers of the checker for some functions, in their order.
pub(super) struct Proofs {
    /// The system calls that each function can make. `None` if the checker does not decide it.
    rows: Vec<Option<BTreeSet<String>>>,
}

impl Proofs {
    /// Ask the checker. It reads the same Sierra program as the analysis.
    pub(super) fn ask(class: &Class, functions: &[usize]) -> Result<Self> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let sierra = hc_sierra::class_sierra(&class.seen["sierra_program"])
            .map_err(|error| anyhow::anyhow!(error))?;
        let file = scratch.path("program.sierra.json");
        std::fs::write(&file, serde_json::to_vec(&sierra)?)?;
        let mut command = Command::new(tool("HC_CHECK", "hc-check"));
        command.arg("sierra-effects").arg(&file);
        command.args(functions.iter().map(ToString::to_string));
        let run = process::bounded(&mut command, PATIENCE)
            .context("cannot run hc-check (set HC_CHECK)")?;
        if !matches!(run.status.code(), Some(0 | 2)) {
            let reason = String::from_utf8_lossy(&run.stderr);
            bail!("hc-check failed: {}", reason.lines().next().unwrap_or("it gave no reason"));
        }
        let answer: Value =
            serde_json::from_slice(&run.stdout).context("reading the answer of hc-check")?;
        if answer["format"] != FORMAT {
            bail!(
                "hc-check wrote {} and not {FORMAT}. Build both programs together",
                answer["format"]
            );
        }
        let rows = answer["functions"].as_array().map_or(&[][..], Vec::as_slice);
        let asked = functions.iter().map(|function| json!(function));
        if !rows.iter().map(|row| row["function"].clone()).eq(asked) {
            bail!("hc-check answered for other functions");
        }
        let names = |row: &Value| {
            let names = row["system_calls"].as_array()?.iter();
            let names = names.map(|name| name.as_str().map(ToOwned::to_owned)).collect();
            if row["evidence"] == Basis::Proved.word() { names } else { None }
        };
        Ok(Self { rows: rows.iter().map(names).collect() })
    }
}

/// The kinds of effects that are absent, where `found` says whether the analysis has one of a kind.
pub(super) fn absent(
    proofs: Option<&Proofs>,
    at: usize,
    found: impl Fn(&str) -> bool,
) -> Result<Vec<Value>> {
    let made = proofs.and_then(|proofs| proofs.rows.get(at)?.as_ref());
    let mut out = vec![];
    for (effect, names) in EFFECTS {
        let proved = made.is_some_and(|made| !names.iter().any(|name| made.contains(*name)));
        match (found(effect), proved) {
            (true, true) => bail!(
                "this command found an effect of the kind '{effect}', and hc-check proves that there is none. \
                 One of the two has a fault. Please report it with this class"
            ),
            (true, false) => {}
            (false, _) => {
                let basis = if proved { Basis::Proved } else { Basis::Estimated };
                out.push(json!({ "effect": effect, "basis": basis.word() }));
            }
        }
    }
    Ok(out)
}
