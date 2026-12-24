//! The Cairo 0 parity scoreboard (ADR 0009, `hc-parity/v0`).
//!
//! For every workload in `bench/parity/<w>/` (`program.cairo` taking its inputs as `main`
//! arguments, REQ-EFF-3, and `inputs.json` with a `reference` and an `alternate` input set) it
//! joins the pinned Cairo 0 measurement (`bench/cairo0/results.json`, the cheapest variant by
//! steps) with three modern arms run here, and writes per-metric ratios `arm / cairo0`:
//!
//! - `hairy-cairo`: the off-chain arm. The workload compiled without gas (as upstream `cairo-run`
//!   does without `--available-gas`) and lowered by `hc-compile`. It is scored only when the
//!   CASM is byte-identical to the oracle's (so its run is the `upstream-nogas` run) and, if a
//!   checker is given, `hc-check` accepts its certificate. Otherwise the row says why not.
//! - `upstream-nogas`: the same Sierra lowered and run by the linked upstream compiler, no gas.
//! - `upstream-gas`: the contract arm (ADR 0009 §4): automatic `withdraw_gas`, run with
//!   `AVAILABLE_GAS`; `gas_share_steps` is its step count minus the no-gas count.
//!
//! Input discipline: the reference set must reproduce the Cairo 0 outputs (same computation) on
//! every arm, and the alternate set must change the output (the inputs reach the result). The
//! program is compiled once, so its CASM cannot depend on the input values. The Cairo 0 programs
//! still use compile-time constants (not converted).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_oracle::{casm, compile, run, sierra};
use serde::{Deserialize, Serialize};
use serde_json::Value;

/// Format tag of the parity file.
pub const FORMAT: &str = "hc-parity/v0";
/// Metrics in the parity rule (ADR 0009 §1); builtins other than range check are added per row.
const PARITY: [&str; 3] = ["steps", "memory_holes", "range_check"];
/// Reported, never part of parity.
const REPORTED: [&str; 1] = ["bytecode_len"];
const RANGE_CHECK: &str = "range_check_builtin";

/// Inputs of a workload.
#[derive(Debug, Deserialize)]
struct Inputs {
    reference: Vec<String>,
    alternate: Vec<String>,
}

/// One arm's measured costs, by metric name.
#[derive(Debug, Clone, Default, Serialize)]
pub struct Costs {
    status: String,
    values: Vec<String>,
    metrics: BTreeMap<String, u64>,
}

impl Costs {
    fn from_report(report: &run::RunReport) -> Self {
        let r = &report.resources;
        let mut metrics = BTreeMap::from([
            ("steps".to_owned(), r.steps),
            ("memory_holes".to_owned(), r.memory_holes),
            ("bytecode_len".to_owned(), r.bytecode_len),
            ("range_check".to_owned(), r.builtins.get(RANGE_CHECK).copied().unwrap_or(0)),
        ]);
        for (name, count) in &r.builtins {
            if name != RANGE_CHECK {
                metrics.insert(name.clone(), *count);
            }
        }
        Self { status: report.status.to_owned(), values: report.values.clone(), metrics }
    }

    fn from_cairo0(record: &Value) -> Result<Self> {
        let n = |k: &str| record[k].as_u64().with_context(|| format!("cairo0 record has no {k}"));
        let mut metrics = BTreeMap::from([
            ("steps".to_owned(), n("steps")?),
            ("memory_holes".to_owned(), n("memory_holes")?),
            ("bytecode_len".to_owned(), n("bytecode_len")?),
            ("range_check".to_owned(), 0),
        ]);
        for (name, count) in record["builtins"].as_object().into_iter().flatten() {
            let count = count.as_u64().context("builtin count")?;
            let key = if name == RANGE_CHECK { "range_check" } else { name.as_str() };
            metrics.insert(key.to_owned(), count);
        }
        let values = record["values"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|v| v.as_str().map(str::to_owned).context("cairo0 value"))
            .collect::<Result<_>>()?;
        Ok(Self { status: record["status"].as_str().unwrap_or("?").to_owned(), values, metrics })
    }
}

/// `arm / cairo0` for one metric; `None` when Cairo 0 spends none and the arm spends some.
#[derive(Debug, Clone, Serialize)]
pub struct MetricRatio {
    ours: u64,
    cairo0: u64,
    ratio: Option<f64>,
    /// `ours <= cairo0` (meaningful for parity metrics only).
    at_or_below: bool,
}

fn ratio(ours: u64, cairo0: u64) -> MetricRatio {
    #[allow(clippy::cast_precision_loss)] // counts are far below 2^52
    let r = match (ours, cairo0) {
        (0, 0) => Some(1.0),
        (_, 0) => None,
        (o, c) => Some(round3(o as f64 / c as f64)),
    };
    MetricRatio { ours, cairo0, ratio: r, at_or_below: ours <= cairo0 }
}

fn round3(x: f64) -> f64 {
    (x * 1000.0).round() / 1000.0
}

/// One arm of one workload.
#[derive(Debug, Clone, Serialize)]
pub struct Arm {
    /// `scored`, or why not.
    state: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    costs: Option<Costs>,
    /// Per metric, parity metrics first.
    ratios: BTreeMap<String, MetricRatio>,
    /// Every parity metric at or below Cairo 0.
    parity: bool,
}

impl Arm {
    fn scored(costs: Costs, cairo0: &Costs) -> Self {
        let mut ratios = BTreeMap::new();
        for metric in
            parity_metrics(&costs, cairo0).iter().chain(REPORTED.map(str::to_owned).iter())
        {
            let ours = costs.metrics.get(metric).copied().unwrap_or(0);
            let theirs = cairo0.metrics.get(metric).copied().unwrap_or(0);
            ratios.insert(metric.clone(), ratio(ours, theirs));
        }
        let parity = parity_metrics(&costs, cairo0).iter().all(|m| ratios[m].at_or_below);
        Self { state: "scored".into(), costs: Some(costs), ratios, parity }
    }

    fn unscored(state: String) -> Self {
        Self { state, costs: None, ratios: BTreeMap::new(), parity: false }
    }
}

/// Steps, holes, range checks and every other builtin either side uses.
fn parity_metrics(ours: &Costs, cairo0: &Costs) -> Vec<String> {
    let mut metrics: Vec<String> = PARITY.map(str::to_owned).to_vec();
    for name in ours.metrics.keys().chain(cairo0.metrics.keys()) {
        let builtin = !PARITY.contains(&name.as_str()) && !REPORTED.contains(&name.as_str());
        if builtin && !metrics.contains(name) {
            metrics.push(name.clone());
        }
    }
    metrics
}

/// One workload.
#[derive(Debug, Serialize)]
pub struct Row {
    workload: String,
    source: String,
    inputs: BTreeMap<&'static str, Vec<String>>,
    cairo0_variant: String,
    cairo0: Costs,
    /// Values on the alternate inputs (no-gas arm); must differ from the reference values.
    alternate_values: Vec<String>,
    arms: BTreeMap<&'static str, Arm>,
    /// Steps the contract arm spends on gas: `upstream-gas` minus `upstream-nogas`.
    gas_share_steps: Option<i64>,
}

/// Geomean of per-workload ratios for one metric of one arm.
#[derive(Debug, Serialize)]
pub struct Headline {
    geomean: Option<f64>,
    /// Rows the geomean is over (ratio defined and non-zero on both sides).
    rows: usize,
    /// Rows whose arm is at or below Cairo 0 on this metric.
    at_or_below: usize,
}

/// The parity file.
#[derive(Debug, Serialize)]
pub struct ParityBoard {
    format: &'static str,
    cairo0_results: String,
    notes: [&'static str; 4],
    /// Per arm: workloads at parity (every parity metric), and scored workloads.
    at_parity: BTreeMap<&'static str, (usize, usize)>,
    /// Per arm and metric.
    headlines: BTreeMap<&'static str, BTreeMap<String, Headline>>,
    /// Sum of steps per arm over the scored rows (not a headline, ADR 0009 §6).
    total_steps: BTreeMap<&'static str, u64>,
    rows: Vec<Row>,
}

/// Paths the parity run needs.
#[derive(Debug)]
pub struct Config<'a> {
    pub workloads: &'a Path,
    pub cairo0: &'a Path,
    pub corelib: &'a Path,
    pub root: &'a Path,
    pub checker: Option<&'a Path>,
    pub scratch: &'a Path,
}

/// Builds the parity scoreboard.
pub fn build(cfg: &Config<'_>) -> Result<ParityBoard> {
    let cairo0: Value = serde_json::from_str(
        &std::fs::read_to_string(cfg.cairo0)
            .with_context(|| format!("reading {}", cfg.cairo0.display()))?,
    )?;
    let reference: BTreeMap<&str, &Value> = cairo0["rows"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|r| Some((r["workload"].as_str()?, r)))
        .collect();
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(cfg.workloads)
        .with_context(|| format!("reading {}", cfg.workloads.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.join("program.cairo").is_file())
        .collect();
    dirs.sort();
    let mut rows = Vec::new();
    for dir in dirs {
        let name = dir.file_name().and_then(|n| n.to_str()).unwrap_or("?").to_owned();
        let record = reference
            .get(name.as_str())
            .with_context(|| format!("{name}: no Cairo 0 row in {}", cfg.cairo0.display()))?;
        rows.push(workload(cfg, &dir, &name, record).with_context(|| format!("workload {name}"))?);
    }
    Ok(summarise(cfg, rows))
}

fn workload(cfg: &Config<'_>, dir: &Path, name: &str, record: &Value) -> Result<Row> {
    let source = dir.join("program.cairo");
    let inputs: Inputs = serde_json::from_str(&std::fs::read_to_string(dir.join("inputs.json"))?)?;
    let variant = record["cairo0_best_variant"].as_str().context("cairo0_best_variant")?;
    let c0 = Costs::from_cairo0(&record["cairo0"][variant])?;

    let nogas = compile::cairo_to_sierra_with(&source, cfg.corelib, false)?;
    let nogas_casm = casm::sierra_to_casm_with(&nogas, false)?;
    let len = u64::try_from(nogas_casm.bytecode.len())?;
    let reference = run::run_with(&nogas, "::main", len, &inputs.reference, false)?;
    let alternate = run::run_with(&nogas, "::main", len, &inputs.alternate, false)?;
    ensure!(
        reference.status == "success" && reference.values == c0.values,
        "no-gas outputs {:?} differ from Cairo 0's {:?}",
        reference.values,
        c0.values
    );
    ensure!(
        alternate.values != reference.values,
        "the alternate inputs do not change the output: inputs do not reach the result"
    );

    let gas = compile::cairo_to_sierra_with(&source, cfg.corelib, true)?;
    let gas_len = u64::try_from(casm::sierra_to_casm(&gas)?.bytecode.len())?;
    let gas_run = run::run_with(&gas, "::main", gas_len, &inputs.reference, true)?;
    ensure!(gas_run.values == c0.values, "gas-arm outputs differ from Cairo 0's");

    let nogas_costs = Costs::from_report(&reference);
    let gas_costs = Costs::from_report(&gas_run);
    let gas_share =
        i64::try_from(gas_costs.metrics["steps"])? - i64::try_from(nogas_costs.metrics["steps"])?;
    let ours = hairy_cairo(cfg, name, sierra::to_json(&nogas)?, &nogas_casm)?;
    let ours = match ours {
        None => Arm::scored(nogas_costs.clone(), &c0),
        Some(why) => Arm::unscored(why),
    };
    Ok(Row {
        workload: name.to_owned(),
        source: source.strip_prefix(cfg.root).unwrap_or(&source).display().to_string(),
        inputs: BTreeMap::from([("reference", inputs.reference), ("alternate", inputs.alternate)]),
        cairo0_variant: variant.to_owned(),
        alternate_values: alternate.values,
        arms: BTreeMap::from([
            ("hairy-cairo", ours),
            ("upstream-nogas", Arm::scored(nogas_costs, &c0)),
            ("upstream-gas", Arm::scored(gas_costs, &c0)),
        ]),
        cairo0: c0,
        gas_share_steps: Some(gas_share),
    })
}

/// `None` when hairy-cairo's output may be scored as the oracle's run; otherwise why not.
fn hairy_cairo(
    cfg: &Config<'_>,
    name: &str,
    json: String,
    oracle: &casm::CasmArtifact,
) -> Result<Option<String>> {
    let parsed = hc_sierra::parse_json(json.as_bytes())?;
    // The program has no gas statements, so there is no gas to solve for.
    let compiled = match hc_compile::compile_with_gas(&parsed, false) {
        Ok(ok) => ok,
        Err(e) if e.is_unsupported() => return Ok(Some(format!("unsupported: {e}"))),
        Err(e) => return Ok(Some(format!("compile error: {e}"))),
    };
    let artifact = hc_compile::certificate::casm_artifact(&compiled, "hc 0.0.0")
        .map_err(|e| anyhow::anyhow!("{e}"))?;
    let ours: casm::CasmArtifact = serde_json::from_value(artifact.clone())?;
    if ours.bytecode != oracle.bytecode || ours.instructions != oracle.instructions {
        return Ok(Some("casm differs from the oracle's (conformance failure)".into()));
    }
    let Some(checker) = cfg.checker.filter(|p| p.is_file()) else {
        return Ok(Some("not checked (no hc-check: --checker missing or not built)".into()));
    };
    let claims = hc_compile::certificate::Claims::Registry;
    let cert = hc_compile::certificate::v1_with(&parsed, &compiled, claims)
        .map_err(|e| anyhow::anyhow!("{e}"))?;
    let dir = cfg.scratch.join(name);
    std::fs::create_dir_all(&dir)?;
    let files = [
        (dir.join("program.sierra.json"), json),
        (dir.join("program.casm.json"), serde_json::to_string_pretty(&artifact)? + "\n"),
        (dir.join("cert.json"), hc_core::to_canonical(&cert).map_err(|e| anyhow::anyhow!("{e}"))?),
    ];
    for (path, text) in &files {
        std::fs::write(path, text)?;
    }
    let out = Command::new(checker)
        .arg("sierra-casm")
        .args(files.iter().map(|(p, _)| p))
        .arg("--no-gas")
        .output()
        .with_context(|| format!("running {}", checker.display()))?;
    Ok(match out.status.code() {
        Some(0) => None,
        code => Some(format!(
            "certificate not accepted by hc-check (exit {code:?}): {}",
            String::from_utf8_lossy(&out.stderr).lines().next().unwrap_or_default()
        )),
    })
}

const ARMS: [&str; 3] = ["hairy-cairo", "upstream-nogas", "upstream-gas"];

fn summarise(cfg: &Config<'_>, rows: Vec<Row>) -> ParityBoard {
    let mut at_parity = BTreeMap::new();
    let mut headlines = BTreeMap::new();
    let mut total_steps = BTreeMap::new();
    for arm in ARMS {
        let scored: Vec<&Arm> =
            rows.iter().filter_map(|r| r.arms.get(arm)).filter(|a| a.costs.is_some()).collect();
        at_parity.insert(arm, (scored.iter().filter(|a| a.parity).count(), scored.len()));
        total_steps
            .insert(arm, scored.iter().filter_map(|a| a.ratios.get("steps")).map(|r| r.ours).sum());
        let mut per_metric: BTreeMap<String, Vec<&MetricRatio>> = BTreeMap::new();
        for a in &scored {
            for (metric, r) in &a.ratios {
                per_metric.entry(metric.clone()).or_default().push(r);
            }
        }
        let lines = per_metric
            .into_iter()
            .map(|(metric, rs)| {
                let logs: Vec<f64> = rs
                    .iter()
                    .filter(|r| r.ours > 0 && r.cairo0 > 0)
                    .filter_map(|r| r.ratio)
                    .map(f64::ln)
                    .collect();
                #[allow(clippy::cast_precision_loss)] // at most a few dozen rows
                let geomean = (!logs.is_empty())
                    .then(|| round3((logs.iter().sum::<f64>() / logs.len() as f64).exp()));
                let at_or_below = rs.iter().filter(|r| r.at_or_below).count();
                (metric, Headline { geomean, rows: logs.len(), at_or_below })
            })
            .collect();
        headlines.insert(arm, lines);
    }
    ParityBoard {
        format: FORMAT,
        cairo0_results: cfg
            .cairo0
            .strip_prefix(cfg.root)
            .unwrap_or(cfg.cairo0)
            .display()
            .to_string(),
        notes: [
            "ratio = arm / cairo0 per metric; parity on a workload = every parity metric (steps, \
             memory_holes, range_check, every other builtin) at or below Cairo 0 (ADR 0009 §1); \
             bytecode_len is reported, never part of parity",
            "Cairo 0 figures are read from cairo0_results (cairo-lang 0.14.0.1 Python VM, the \
             cheapest variant by steps); they are not re-measured by make bench",
            "hairy-cairo is scored only where hc-compile emits the oracle's CASM byte for byte and \
             hc-check accepts its certificate; its costs are then the upstream-nogas run's",
            "est_stwo_cells is excluded: the cost table is uncalibrated (ADR 0009 §1)",
        ],
        at_parity,
        headlines,
        total_steps,
        rows,
    }
}

/// Prints the table.
pub fn print(parity: &ParityBoard) {
    println!("steps/range checks/holes, x = steps ratio to Cairo 0");
    println!(
        "{:<15} {:>16} {:>24} {:>24}  hairy-cairo",
        "workload", "cairo0", "upstream-nogas", "upstream-gas"
    );
    let cell = |arm: Option<&Arm>| -> String {
        arm.and_then(|a| a.costs.as_ref().map(|c| (a, c))).map_or_else(
            || "-".to_owned(),
            |(a, c)| {
                format!(
                    "{}/{}/{} x{}",
                    c.metrics["steps"],
                    c.metrics["range_check"],
                    c.metrics["memory_holes"],
                    a.ratios["steps"].ratio.map_or_else(|| "?".to_owned(), |r| r.to_string())
                )
            },
        )
    };
    for row in &parity.rows {
        let c = &row.cairo0.metrics;
        let ours = &row.arms["hairy-cairo"];
        println!(
            "{:<15} {:>16} {:>24} {:>24}  {}",
            row.workload,
            format!("{}/{}/{}", c["steps"], c["range_check"], c["memory_holes"]),
            cell(row.arms.get("upstream-nogas")),
            cell(row.arms.get("upstream-gas")),
            if ours.costs.is_some() { cell(Some(ours)) } else { ours.state.clone() }
        );
    }
    for arm in ARMS {
        let (n, of) = parity.at_parity[arm];
        let steps = parity.headlines[arm].get("steps").and_then(|h| h.geomean);
        println!(
            "{arm:<15} at parity {n}/{of}; geomean steps ratio {}",
            steps.map_or_else(|| "-".to_owned(), |g| g.to_string())
        );
    }
}

#[cfg(test)]
mod tests {
    use super::ratio;

    #[test]
    fn ratios_follow_adr_0009() {
        assert_eq!(ratio(8011, 5014).ratio, Some(1.598));
        assert!(!ratio(8011, 5014).at_or_below);
        assert_eq!(ratio(0, 0).ratio, Some(1.0));
        assert!(ratio(0, 0).at_or_below);
        assert_eq!(ratio(1, 0).ratio, None);
        assert!(ratio(0, 7).at_or_below);
    }
}
