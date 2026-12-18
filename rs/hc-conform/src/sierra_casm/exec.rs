//! D-EXEC (docs/spec/09 §9.3): execution confirmation of forgeries.
//!
//! Each forged triple's CASM is run on the upstream VM (`hc_oracle::run::run_casm`) behind the
//! same entry header as the genuine program, and its outcome compared with the genuine run:
//!
//! | Verdict | How | Meaning |
//! |---------|-----|---------|
//! | `changed` | `values`, `status`, `gas`, `vm-error`, `step-limit`, `runner-panic` | the forged CASM observably behaves differently: a real miscompile (`gas`: same status and values, a different gas counter left at return, i.e. it charges or refunds a different amount) |
//! | `same` | `identical-result` | it runs to the same status, values and remaining gas (steps may differ) on the corpus input |
//! | `same` | `identical-casm` | the forgery edits only the certificate; the CASM is the genuine one |
//! | `not-run` | `programs-swapped` | the forgery presents another program; there is nothing to compare |
//!
//! `same` is evidence on one input (corpus `main` takes no arguments), not a proof of equivalence;
//! under OBL-GLUE-INSTANCE the checker must reject any byte difference from the proved instance
//! regardless.

use std::collections::BTreeMap;

use anyhow::{Context, Result};
use hc_oracle::run::{CasmProgram, CasmRun, run_casm};
use serde::{Deserialize, Serialize};

use super::Triple;

/// Entry point every corpus program runs.
pub const ENTRY: &str = "::main";

/// The recorded execution verdict of a recipe.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Execution {
    /// `changed`, `same` or `not-run`.
    pub verdict: String,
    /// Why (see the module table).
    pub how: String,
}

impl Execution {
    fn new(verdict: &str, how: &str) -> Self {
        Self { verdict: verdict.to_owned(), how: how.to_owned() }
    }
}

fn program_of(triple: &Triple) -> CasmProgram {
    CasmProgram {
        bytecode: triple.casm.bytecode.clone(),
        hints: triple
            .casm
            .instructions
            .iter()
            .filter(|i| !i.hints.is_empty())
            .map(|i| (i.pc, i.hints.clone()))
            .collect(),
    }
}

/// Runs genuine programs once per case.
#[derive(Debug, Default)]
pub struct Runs {
    genuine: BTreeMap<String, CasmRun>,
}

impl Runs {
    /// Confirms `forged` (a forgery of `genuine`, the triple of corpus case `case`) by execution.
    pub fn confirm(&mut self, case: &str, genuine: &Triple, forged: &Triple) -> Result<Execution> {
        if forged.sierra != genuine.sierra {
            return Ok(Execution::new("not-run", "programs-swapped"));
        }
        let (ours, theirs) = (program_of(genuine), program_of(forged));
        if ours.bytecode == theirs.bytecode && ours.hints == theirs.hints {
            return Ok(Execution::new("same", "identical-casm"));
        }
        let program = hc_oracle::sierra::from_json_str(&genuine.sierra)?;
        let reference = if let Some(r) = self.genuine.get(case) {
            r.clone()
        } else {
            let r = run_casm(&program, ENTRY, &ours, 10_000_000)
                .with_context(|| format!("{case}: running the genuine CASM"))?;
            self.genuine.insert(case.to_owned(), r.clone());
            r
        };
        let CasmRun::Returned { status, values, steps, gas } = &reference else {
            anyhow::bail!("{case}: the genuine CASM does not return: {reference:?}");
        };
        let limit = usize::try_from(*steps)?.saturating_mul(10).saturating_add(100_000);
        Ok(match run_casm(&program, ENTRY, &theirs, limit)? {
            CasmRun::Returned { status: s, values: v, gas: g, .. } => {
                if s != *status {
                    Execution::new("changed", "status")
                } else if v != *values {
                    Execution::new("changed", "values")
                } else if g != *gas {
                    Execution::new("changed", "gas")
                } else {
                    Execution::new("same", "identical-result")
                }
            }
            CasmRun::VmError(_) => Execution::new("changed", "vm-error"),
            CasmRun::StepLimit => Execution::new("changed", "step-limit"),
            CasmRun::RunnerPanic => Execution::new("changed", "runner-panic"),
        })
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::{Runs, program_of};
    use crate::sierra_casm::{Triple, edits, edits::Edit};

    /// The genuine CASM, run through the splice, returns what the pinned `run.json` records; a
    /// code prefix (which the entry header calls into) changes the outcome.
    #[test]
    fn genuine_runs_as_pinned_and_a_prefix_changes_it() {
        let corpus = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|dir| dir.ends_with("rs"))
            .expect("workspace under rs")
            .join("../conformance/corpus");
        let case = corpus.join("u32_math");
        let triple = Triple::genuine(&case).unwrap();
        let program = hc_oracle::sierra::from_json_str(&triple.sierra).unwrap();
        let run = hc_oracle::run::run_casm(&program, super::ENTRY, &program_of(&triple), 1_000_000)
            .unwrap();
        let pinned: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(case.join("run.json")).unwrap()).unwrap();
        let hc_oracle::run::CasmRun::Returned { status, values, steps, .. } = run else {
            panic!("genuine run did not return: {run:?}")
        };
        assert_eq!(status, pinned["status"]);
        assert_eq!(serde_json::json!(values), pinned["values"]);
        assert_eq!(serde_json::json!(steps), pinned["resources"]["steps"]);

        let mut forged = triple.clone();
        let prefix = Edit::InsertCode {
            pc: 0,
            words: vec!["5189976364521848832".into(), "57005".into(), "2345108766317314046".into()],
            instructions: vec![(2, "[ap + 0] = 57005, ap++".into()), (1, "ret".into())],
        };
        edits::apply(&mut forged, &[prefix], &corpus).unwrap();
        let verdict = Runs::default().confirm("u32_math", &triple, &forged).unwrap();
        assert_eq!(verdict.verdict, "changed");
        assert_eq!(
            Runs::default().confirm("u32_math", &triple, &triple).unwrap().how,
            "identical-casm"
        );
    }
}
