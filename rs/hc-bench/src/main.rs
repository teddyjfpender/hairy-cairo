//! `hc-bench`: runs every benchmark program through a compiler and writes a scoreboard.
//!
//! Today the only compiler is the upstream oracle; the scoreboard is the baseline hairy-cairo must
//! match first and then beat. Wall time is measured; every other number is a deterministic count.

mod cost_table;

use std::path::{Path, PathBuf};
use std::time::Instant;

use anyhow::{Context, Result};
use clap::Parser;
use hc_oracle::{casm, compile, corelib, run};
use serde::Serialize;

use crate::cost_table::{CostTable, Estimate};

#[derive(Debug, Parser)]
#[command(about = "hairy-cairo benchmark harness")]
struct Cli {
    /// Directories of programs (`<name>/program.cairo`); may repeat.
    #[arg(long, required = true)]
    programs: Vec<PathBuf>,
    /// Cost table used for the cell estimate.
    #[arg(long)]
    cost_table: PathBuf,
    /// Scoreboard output path.
    #[arg(long)]
    out: PathBuf,
}

#[derive(Debug, Serialize)]
struct Row {
    program: String,
    source: String,
    status: &'static str,
    bytecode_len: u64,
    steps: u64,
    memory_holes: u64,
    builtins: std::collections::BTreeMap<String, u64>,
    compile_wall_ms: u128,
    estimated_cells: Estimate,
}

#[derive(Debug, Serialize)]
struct Scoreboard {
    compiler: String,
    command: String,
    cost_table: String,
    note: &'static str,
    rows: Vec<Row>,
}

fn bench(dir: &Path, root: &Path, corelib: &Path, table: &CostTable) -> Result<Row> {
    let source = dir.join("program.cairo");
    let started = Instant::now();
    let program = compile::cairo_to_sierra(&source, corelib)
        .with_context(|| format!("compiling {}", source.display()))?;
    let artifact = casm::sierra_to_casm(&program)?;
    let compile_wall_ms = started.elapsed().as_millis();
    let report = run::run(&program, "::main", u64::try_from(artifact.bytecode.len())?)?;
    let resources = report.resources;
    Ok(Row {
        program: dir.file_name().and_then(|n| n.to_str()).unwrap_or("?").to_owned(),
        source: source.strip_prefix(root).unwrap_or(&source).display().to_string(),
        status: report.status,
        bytecode_len: resources.bytecode_len,
        steps: resources.steps,
        memory_holes: resources.memory_holes,
        builtins: resources.builtins.clone(),
        compile_wall_ms,
        estimated_cells: table.estimate(&resources),
    })
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    let table = CostTable::load(&cli.cost_table)?;
    let corelib = corelib::resolve(None)?;
    let root = std::env::current_dir()?;
    let mut rows = Vec::new();
    for programs in &cli.programs {
        let mut dirs: Vec<PathBuf> = std::fs::read_dir(programs)
            .with_context(|| format!("reading {}", programs.display()))?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.join("program.cairo").is_file())
            .collect();
        dirs.sort();
        for dir in dirs {
            let row = bench(&dir, &root, &corelib, &table)?;
            println!(
                "{:<24} steps {:>8}  holes {:>6}  bytecode {:>6}  compile {:>5} ms",
                row.program, row.steps, row.memory_holes, row.bytecode_len, row.compile_wall_ms
            );
            rows.push(row);
        }
    }
    let scoreboard = Scoreboard {
        compiler: format!("oracle: cairo-lang {}", hc_oracle::UPSTREAM_VERSION),
        command: std::env::args().collect::<Vec<_>>().join(" "),
        cost_table: table.name.clone(),
        note: "compile_wall_ms is machine dependent; estimated_cells is only meaningful when \
               estimated_cells.calibrated is true",
        rows,
    };
    std::fs::write(&cli.out, serde_json::to_string_pretty(&scoreboard)? + "\n")?;
    println!("wrote {}", cli.out.display());
    Ok(())
}
