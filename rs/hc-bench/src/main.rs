//! `hc-bench`: runs every benchmark program through a compiler and writes a scoreboard.
//!
//! Today the only compiler is the upstream oracle; the scoreboard is the baseline hairy-cairo must
//! first match and then beat (docs/spec/10-benchmarks.md). Steps, memory holes, builtin counts and
//! bytecode length are deterministic counts from the upstream runner. Compile times are wall-clock
//! medians over `--repeat` runs and depend on the machine. The cell estimate comes from a cost
//! table and is flagged UNCALIBRATED while any weight it uses is.

mod cost_table;
mod parity;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use anyhow::{Context, Result, ensure};
use clap::Parser;
use hc_core::sha256_hex;
use hc_oracle::{casm, compile, corelib, run, sierra};
use serde::Serialize;

use crate::cost_table::{CostTable, Estimate};

/// Format tag of the scoreboard file.
const FORMAT: &str = "hc-scoreboard/v0";
/// Runner name of the range-check builtins.
const RANGE_CHECK: &str = "range_check_builtin";
const RANGE_CHECK96: &str = "range_check96_builtin";

#[derive(Debug, Parser)]
#[command(about = "hairy-cairo benchmark harness")]
struct Cli {
    /// Directories of programs (`<name>/program.cairo`); may repeat. Each is a group.
    #[arg(long, required = true)]
    programs: Vec<PathBuf>,
    /// Cost table used for the cell estimate.
    #[arg(long)]
    cost_table: PathBuf,
    /// Scoreboard output path.
    #[arg(long)]
    out: PathBuf,
    /// Compilations per program; compile times are the median.
    #[arg(long, default_value_t = 5)]
    repeat: usize,
    /// Cairo 0 parity workloads (`<w>/program.cairo` with `inputs.json`); with `--cairo0` and
    /// `--parity-out`, also writes the parity scoreboard (ADR 0009).
    #[arg(long, requires_all = ["cairo0", "parity_out"])]
    parity: Option<PathBuf>,
    /// Pinned Cairo 0 measurements (`bench/cairo0/results.json`).
    #[arg(long)]
    cairo0: Option<PathBuf>,
    /// Parity scoreboard output path.
    #[arg(long)]
    parity_out: Option<PathBuf>,
    /// `hc-check`, which must accept hairy-cairo's certificate before its row is scored.
    #[arg(long)]
    checker: Option<PathBuf>,
}

/// A median over `n` timed runs, in microseconds.
#[derive(Debug, Clone, Copy, Default, Serialize)]
struct Timing {
    median_us: u64,
    n: usize,
}

#[derive(Debug, Clone, Default, Serialize)]
struct Metrics {
    steps: u64,
    memory_holes: u64,
    range_check: u64,
    range_check96: u64,
    builtins: BTreeMap<String, u64>,
    bytecode_len: u64,
    estimated_cells: Estimate,
}

impl Metrics {
    fn add(&mut self, other: &Self) {
        self.steps += other.steps;
        self.memory_holes += other.memory_holes;
        self.range_check += other.range_check;
        self.range_check96 += other.range_check96;
        for (name, count) in &other.builtins {
            *self.builtins.entry(name.clone()).or_default() += count;
        }
        self.bytecode_len += other.bytecode_len;
        self.estimated_cells = self.estimated_cells.plus(&other.estimated_cells);
    }
}

#[derive(Debug, Serialize)]
struct Row {
    program: String,
    group: String,
    source: String,
    status: &'static str,
    sierra_sha256: String,
    casm_sha256: String,
    metrics: Metrics,
    compile: BTreeMap<&'static str, Timing>,
}

#[derive(Debug, Default, Serialize)]
struct Total {
    programs: usize,
    metrics: Metrics,
    /// Sums of the per-program medians, in microseconds.
    compile_median_us: BTreeMap<&'static str, u64>,
}

impl Total {
    fn add(&mut self, row: &Row) {
        self.programs += 1;
        self.metrics.add(&row.metrics);
        for (stage, timing) in &row.compile {
            *self.compile_median_us.entry(stage).or_default() += timing.median_us;
        }
    }
}

#[derive(Debug, Serialize)]
struct Provenance {
    command: String,
    git_commit: Option<String>,
    git_dirty: Option<bool>,
    os: &'static str,
    arch: &'static str,
    cpu: Option<String>,
}

#[derive(Debug, Serialize)]
struct Scoreboard {
    format: &'static str,
    compiler: String,
    cost_table: String,
    provenance: Provenance,
    notes: [&'static str; 3],
    totals: BTreeMap<String, Total>,
    rows: Vec<Row>,
}

fn median(mut samples: Vec<u64>) -> Timing {
    samples.sort_unstable();
    Timing { median_us: samples.get(samples.len() / 2).copied().unwrap_or(0), n: samples.len() }
}

fn micros(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX)
}

fn bench(
    dir: &Path,
    group: &str,
    root: &Path,
    corelib: &Path,
    table: &CostTable,
    repeat: usize,
) -> Result<Row> {
    let source = dir.join("program.cairo");
    let (mut front, mut back) = (Vec::new(), Vec::new());
    let mut compiled = None;
    for _ in 0..repeat.max(1) {
        let started = Instant::now();
        let program = compile::cairo_to_sierra(&source, corelib)
            .with_context(|| format!("compiling {}", source.display()))?;
        front.push(micros(started));
        let started = Instant::now();
        let artifact = casm::sierra_to_casm(&program)?;
        back.push(micros(started));
        if let Some((first_program, first_artifact)) = &compiled {
            ensure!(
                *first_program == program && *first_artifact == artifact,
                "{}: compilation is not deterministic",
                source.display()
            );
        } else {
            compiled = Some((program, artifact));
        }
    }
    let (program, artifact) = compiled.context("no compilation")?;
    let report = run::run(&program, "::main", u64::try_from(artifact.bytecode.len())?)?;
    let resources = report.resources;
    let casm_json = serde_json::to_string_pretty(&artifact)? + "\n";
    Ok(Row {
        program: dir.file_name().and_then(|n| n.to_str()).unwrap_or("?").to_owned(),
        group: group.to_owned(),
        source: source.strip_prefix(root).unwrap_or(&source).display().to_string(),
        status: report.status,
        sierra_sha256: sha256_hex(sierra::to_json(&program)?.as_bytes()),
        casm_sha256: sha256_hex(casm_json.as_bytes()),
        metrics: Metrics {
            steps: resources.steps,
            memory_holes: resources.memory_holes,
            range_check: resources.builtins.get(RANGE_CHECK).copied().unwrap_or(0),
            range_check96: resources.builtins.get(RANGE_CHECK96).copied().unwrap_or(0),
            builtins: resources.builtins.clone(),
            bytecode_len: resources.bytecode_len,
            estimated_cells: table.estimate(&resources),
        },
        compile: BTreeMap::from([
            ("cairo_to_sierra", median(front)),
            ("sierra_to_casm", median(back)),
        ]),
    })
}

fn output(program: &str, args: &[&str]) -> Option<String> {
    let out = Command::new(program).args(args).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

fn provenance() -> Provenance {
    let cpu = output("sysctl", &["-n", "machdep.cpu.brand_string"]).or_else(|| {
        std::fs::read_to_string("/proc/cpuinfo").ok().and_then(|info| {
            info.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split(':').nth(1))
                .map(|m| m.trim().to_owned())
        })
    });
    Provenance {
        command: std::env::args().collect::<Vec<_>>().join(" "),
        git_commit: output("git", &["rev-parse", "HEAD"]),
        git_dirty: output("git", &["status", "--porcelain"]).map(|s| !s.is_empty()),
        os: std::env::consts::OS,
        arch: std::env::consts::ARCH,
        cpu,
    }
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    let table = CostTable::load(&cli.cost_table)?;
    let corelib = corelib::resolve(None)?;
    let root = std::env::current_dir()?;
    let provenance = provenance();
    let mut rows = Vec::new();
    let mut totals: BTreeMap<String, Total> = BTreeMap::new();
    for programs in &cli.programs {
        let group = programs.strip_prefix(&root).unwrap_or(programs).display().to_string();
        let mut dirs: Vec<PathBuf> = std::fs::read_dir(programs)
            .with_context(|| format!("reading {}", programs.display()))?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.join("program.cairo").is_file())
            .collect();
        dirs.sort();
        for dir in dirs {
            let row = bench(&dir, &group, &root, &corelib, &table, cli.repeat)?;
            println!(
                "{:<22} steps {:>8}  holes {:>6}  rc {:>6}  bytecode {:>6}  sierra->casm {:>7} us",
                row.program,
                row.metrics.steps,
                row.metrics.memory_holes,
                row.metrics.range_check,
                row.metrics.bytecode_len,
                row.compile["sierra_to_casm"].median_us
            );
            totals.entry(group.clone()).or_default().add(&row);
            totals.entry("all".into()).or_default().add(&row);
            rows.push(row);
        }
    }
    let scoreboard = Scoreboard {
        format: FORMAT,
        compiler: format!("upstream-{} (oracle: cairo-lang crates)", hc_oracle::UPSTREAM_VERSION),
        cost_table: cli
            .cost_table
            .strip_prefix(&root)
            .unwrap_or(&cli.cost_table)
            .display()
            .to_string(),
        provenance,
        notes: [
            "steps, memory_holes, range_check, range_check96, builtins and bytecode_len are \
             deterministic counts from the upstream runner",
            "compile timings are wall-clock medians and depend on the machine; cairo_to_sierra \
             includes compiling corelib",
            "estimated_cells is not a cell count unless estimated_cells.calibrated is true; it is \
             false for every row while the cost table is UNCALIBRATED",
        ],
        totals,
        rows,
    };
    if let Some(parent) = cli.out.parent().filter(|p| !p.as_os_str().is_empty()) {
        std::fs::create_dir_all(parent)?;
    }
    std::fs::write(&cli.out, serde_json::to_string_pretty(&scoreboard)? + "\n")
        .with_context(|| format!("writing {}", cli.out.display()))?;
    if let (Some(workloads), Some(cairo0), Some(out)) = (&cli.parity, &cli.cairo0, &cli.parity_out)
    {
        let parity = parity::build(&parity::Config {
            workloads,
            cairo0,
            corelib: &corelib,
            root: &root,
            checker: cli.checker.as_deref(),
            scratch: &root.join("build/bench/parity"),
        })?;
        parity::print(&parity);
        std::fs::write(out, serde_json::to_string_pretty(&parity)? + "\n")
            .with_context(|| format!("writing {}", out.display()))?;
        println!("wrote {}", out.display());
    }
    let all = scoreboard.totals.get("all").context("no programs")?;
    println!(
        "total {} programs: steps {}, holes {}, range checks {}, bytecode {}; wrote {}",
        all.programs,
        all.metrics.steps,
        all.metrics.memory_holes,
        all.metrics.range_check,
        all.metrics.bytecode_len,
        cli.out.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::median;

    #[test]
    fn median_takes_the_middle_sample() {
        let timing = median(vec![9, 1, 5, 3, 7]);
        assert_eq!((timing.median_us, timing.n), (5, 5));
        assert_eq!(median(Vec::new()).n, 0);
    }
}
