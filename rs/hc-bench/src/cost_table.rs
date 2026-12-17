//! Versioned cost tables (`bench/cost-tables/*.json`).

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context, Result};
use hc_core::ResourceReport;
use serde::{Deserialize, Serialize};

/// Calibration status of a weight.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Status {
    /// Derived from a measurement whose provenance is recorded.
    Calibrated,
    /// A placeholder. Estimates that use it are flagged.
    Uncalibrated,
}

/// Trace cells charged per unit of one resource.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Weight {
    /// Cells per unit.
    pub cells_per_unit: u64,
    /// Calibration status.
    pub status: Status,
    /// Where the number comes from.
    pub source: String,
}

/// A cost table.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CostTable {
    /// Table name, e.g. `stwo-cairo-v0`.
    pub name: String,
    /// Weight per VM step.
    pub step: Weight,
    /// Weight per memory hole.
    pub memory_hole: Weight,
    /// Weight per builtin instance, keyed by the runner's builtin name.
    pub builtins: BTreeMap<String, Weight>,
}

/// An estimate with its honesty flags.
#[derive(Debug, Clone, Default, Serialize)]
pub struct Estimate {
    /// Estimated trace cells. Not a cell count unless `calibrated`.
    pub cells: u64,
    /// False if any weight used was uncalibrated or any builtin was missing from the table.
    pub calibrated: bool,
    /// Number of weights used that are UNCALIBRATED.
    pub uncalibrated_entries: usize,
    /// Builtins in the run that the table does not price (charged zero).
    pub unpriced_builtins: Vec<String>,
}

impl Estimate {
    /// The estimate of two runs together.
    pub fn plus(&self, other: &Self) -> Self {
        let mut unpriced = self.unpriced_builtins.clone();
        unpriced.extend(other.unpriced_builtins.iter().cloned());
        unpriced.sort();
        unpriced.dedup();
        Self {
            cells: self.cells + other.cells,
            calibrated: self.calibrated && other.calibrated,
            uncalibrated_entries: self.uncalibrated_entries + other.uncalibrated_entries,
            unpriced_builtins: unpriced,
        }
    }
}

impl CostTable {
    /// Loads a table.
    pub fn load(path: &Path) -> Result<Self> {
        let text =
            std::fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
        serde_json::from_str(&text).with_context(|| format!("parsing {}", path.display()))
    }

    /// Estimates the trace cells of a run.
    pub fn estimate(&self, report: &ResourceReport) -> Estimate {
        let mut estimate = Estimate { calibrated: true, ..Estimate::default() };
        let mut charge = |count: u64, weight: &Weight| {
            if count == 0 {
                return;
            }
            estimate.cells += count * weight.cells_per_unit;
            if weight.status != Status::Calibrated {
                estimate.calibrated = false;
                estimate.uncalibrated_entries += 1;
            }
        };
        charge(report.steps, &self.step);
        charge(report.memory_holes, &self.memory_hole);
        let mut unpriced = Vec::new();
        for (name, count) in &report.builtins {
            match self.builtins.get(name) {
                Some(weight) => charge(*count, weight),
                None => unpriced.push(name.clone()),
            }
        }
        if !unpriced.is_empty() {
            estimate.calibrated = false;
        }
        estimate.unpriced_builtins = unpriced;
        estimate
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use hc_core::ResourceReport;

    use super::{CostTable, Status, Weight};

    fn weight(cells_per_unit: u64, status: Status) -> Weight {
        Weight { cells_per_unit, status, source: "test".into() }
    }

    #[test]
    fn uncalibrated_and_unpriced_weights_are_flagged() {
        let table = CostTable {
            name: "t".into(),
            step: weight(3, Status::Calibrated),
            memory_hole: weight(1, Status::Uncalibrated),
            builtins: BTreeMap::from([(
                "range_check_builtin".into(),
                weight(2, Status::Calibrated),
            )]),
        };
        let report = ResourceReport {
            steps: 10,
            memory_holes: 0,
            builtins: BTreeMap::from([("range_check_builtin".into(), 4)]),
            bytecode_len: 0,
        };
        let estimate = table.estimate(&report);
        assert_eq!(
            (estimate.cells, estimate.calibrated, estimate.uncalibrated_entries),
            (38, true, 0)
        );
        let report = ResourceReport { memory_holes: 1, ..report };
        let estimate = table.estimate(&report);
        assert_eq!(
            (estimate.cells, estimate.calibrated, estimate.uncalibrated_entries),
            (39, false, 1)
        );
        let report =
            ResourceReport { builtins: BTreeMap::from([("ec_op_builtin".into(), 1)]), ..report };
        assert_eq!(table.estimate(&report).unpriced_builtins, vec!["ec_op_builtin".to_owned()]);
    }
}
