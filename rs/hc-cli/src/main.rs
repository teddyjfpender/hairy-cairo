//! `hc`: the production compiler's command line.
//!
//! Each subcommand has a Haskell twin in `hc-hs` with byte-identical output, which `hc-conform`
//! uses for differential testing. `compile` exits 3 when the program lies outside the supported
//! subset (conformance reports it as UNSUPPORTED, not as a failure), 1 on any other error.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command as Process, ExitCode};

use anyhow::{Context, Result, anyhow, ensure};
use clap::{Parser, Subcommand};

/// Exit status for a program outside the supported subset.
const EXIT_UNSUPPORTED: u8 = 3;

#[derive(Debug, Parser)]
#[command(name = "hc", about = "hairy-cairo production compiler")]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Compile Sierra text or versioned JSON to the CASM artifact (`casm.json`), optionally writing the
    /// `hc-cert/sierra-casm/v1` certificate (canonical JSON).
    #[command(visible_alias = "compile-sierra")]
    Compile {
        /// Sierra source (.sierra or .sierra.json).
        sierra: PathBuf,
        /// Output CASM artifact.
        #[arg(short = 'o')]
        out: PathBuf,
        #[command(flatten)]
        options: Backend,
    },
    /// Compile Cairo through an explicit front end and optionally lower with this Rust backend.
    CompileCairo {
        /// A Cairo source file or project directory.
        source: PathBuf,
        /// Versioned Sierra JSON output. Use - for stdout.
        #[arg(short = 'o')]
        out: PathBuf,
        /// Native uses hc-hs. Upstream explicitly opts into the pinned hc-oracle.
        #[arg(long, value_enum, default_value_t = Frontend::Native)]
        frontend: Frontend,
        /// Also write textual Sierra.
        #[arg(long)]
        text: Option<PathBuf>,
        /// Also generate CASM.
        #[arg(long)]
        casm: Option<PathBuf>,
        #[command(flatten)]
        options: Backend,
    },
    /// Read versioned Sierra JSON or text and print canonical Sierra assembly.
    SierraText { path: PathBuf },
    /// Print section sizes of a textual Sierra program as compact JSON.
    SierraSections { path: PathBuf },
    /// Decode one instruction word (decimal) and print it.
    Decode { word: String },
    /// Print the version.
    Version,
}

#[derive(Debug, Clone, Copy, clap::ValueEnum)]
enum Frontend {
    Native,
    Upstream,
}

#[derive(Debug, clap::Args)]
struct Backend {
    /// Compile unmetered Sierra (also disables automatic withdrawals in Cairo).
    #[arg(long)]
    no_gas: bool,
    /// Output a v1 certificate for the CASM.
    #[arg(long = "cert-v1")]
    cert_v1: Option<PathBuf>,
    /// Also write structured CASM for the optimizer.
    #[arg(long = "o2-ir")]
    o2_ir: Option<PathBuf>,
    /// Write this compiler's solved gas amounts, bound to the input bytes.
    #[arg(long, conflicts_with = "no_gas")]
    gas_meta: Option<PathBuf>,
    /// Which statements to claim. Defaults to baseline on Sierra, registry on Cairo.
    #[arg(long, value_enum)]
    claims: Option<ClaimsArg>,
}

#[derive(Debug, Clone, Copy, clap::ValueEnum)]
enum ClaimsArg {
    Baseline,
    Registry,
}

/// Why `compile` stopped.
enum Failure {
    Unsupported(String),
    Other(anyhow::Error),
}

impl From<anyhow::Error> for Failure {
    fn from(e: anyhow::Error) -> Self {
        Self::Other(e)
    }
}

/// Reject colliding destinations before any output is written.
fn distinct_paths(source: &Path, outputs: &[Option<&Path>]) -> Result<()> {
    let mut seen = BTreeSet::from([source
        .canonicalize()
        .with_context(|| format!("opening {}", source.display()))?]);
    for path in outputs.iter().flatten() {
        let full = if path.exists() {
            ensure!(path.is_file(), "output is not a file: {}", path.display());
            path.canonicalize()?
        } else {
            let name = path.file_name().context("expected an output file name")?;
            std::path::absolute(path)?
                .parent()
                .context("expected an output directory")?
                .canonicalize()?
                .join(name)
        };
        ensure!(seen.insert(full), "overlapping input and output paths: {}", path.display());
    }
    Ok(())
}

/// Invoke only the requested front end. Neither the oracle nor hc-hs is linked into hc.
fn frontend_bytes(source: &Path, mode: Frontend, gas: bool) -> Result<Vec<u8>, Failure> {
    let (var, command, subcommand) = match mode {
        Frontend::Native => ("HC_HS", "hc-hs", "compile-cairo"),
        Frontend::Upstream => ("HC_ORACLE", "hc-oracle", "compile"),
    };
    let exe = std::env::var_os(var).map_or_else(
        || {
            if let Ok(mut sibling) = std::env::current_exe() {
                sibling.set_file_name(command);
                if sibling.is_file() {
                    return sibling;
                }
            }
            PathBuf::from(command)
        },
        PathBuf::from,
    );
    if matches!(mode, Frontend::Upstream) {
        let version = Process::new(&exe)
            .arg("version")
            .output()
            .with_context(|| format!("cannot run {command} (set {var})"))?;
        if !version.status.success() || version.stdout.trim_ascii() != b"cairo-lang 2.19.6" {
            return Err(anyhow!("expected cairo-lang 2.19.6 from hc-oracle").into());
        }
    }
    let mut proc = Process::new(&exe);
    proc.arg(subcommand)
        .arg(std::path::absolute(source).context("resolving Cairo input")?)
        .args(["-o", "-"]);
    if !gas {
        proc.arg("--no-gas");
    }
    let output = proc.output().with_context(|| format!("cannot run {command} (set {var})"))?;
    if !output.status.success() {
        let message = String::from_utf8_lossy(&output.stderr).trim().to_owned();
        if output.status.code() == Some(i32::from(EXIT_UNSUPPORTED)) {
            return Err(Failure::Unsupported(message));
        }
        return Err(anyhow!("{command} failed ({}): {message}", output.status).into());
    }
    Ok(output.stdout)
}

fn compile_cairo(
    source: &Path,
    out: &Path,
    frontend: Frontend,
    text: Option<&Path>,
    casm: Option<&Path>,
    options: &Backend,
) -> Result<(), Failure> {
    let cert = options.cert_v1.as_deref();
    let meta = options.gas_meta.as_deref();
    let ir = options.o2_ir.as_deref();
    if casm.is_none()
        && (cert.is_some() || ir.is_some() || meta.is_some() || options.claims.is_some())
    {
        return Err(anyhow!("--cert-v1, --gas-meta, --o2-ir and --claims require --casm").into());
    }
    let json = (out != Path::new("-")).then_some(out);
    distinct_paths(source, &[json, text, casm, cert, meta, ir])?;
    let bytes = frontend_bytes(source, frontend, !options.no_gas)?;
    let program = hc_sierra::parse_json(&bytes).map_err(|e| anyhow!("{e}"))?;
    if let Some(dst) = casm {
        compile(&bytes, &program, dst, options, ClaimsArg::Registry)?;
    }
    if let Some(path) = text {
        std::fs::write(path, hc_sierra::render(&program))
            .with_context(|| format!("writing {}", path.display()))?;
    }
    if let Some(path) = json {
        std::fs::write(path, bytes).with_context(|| format!("writing {}", path.display()))?;
    } else {
        use std::io::Write;
        std::io::stdout().lock().write_all(&bytes).context("writing Sierra JSON")?;
    }
    Ok(())
}

fn compile(
    bytes: &[u8],
    program: &hc_sierra::SierraProgram,
    out: &Path,
    options: &Backend,
    default_claims: ClaimsArg,
) -> Result<(), Failure> {
    let cert = options.cert_v1.as_deref();
    let gas_meta = options.gas_meta.as_deref();
    let claims = options.claims.unwrap_or(default_claims);
    let compiled = match hc_compile::compile_with_gas(program, !options.no_gas) {
        Ok(ok) => ok,
        Err(e) if e.is_unsupported() => return Err(Failure::Unsupported(e.to_string())),
        Err(e) => return Err(Failure::Other(anyhow!("{e}"))),
    };
    let artifact = hc_compile::certificate::casm_artifact(&compiled, "hc 0.0.0")
        .map_err(|e| anyhow!("{e}"))?;
    let ir = if options.o2_ir.is_some() {
        Some(
            hc_compile::ir::o2_document(program, &compiled, !options.no_gas)
                .map_err(Failure::Unsupported)?,
        )
    } else {
        None
    };
    let certificate = match cert {
        Some(_) => {
            let claims = match claims {
                ClaimsArg::Baseline => hc_compile::certificate::Claims::Baseline,
                ClaimsArg::Registry => hc_compile::certificate::Claims::Registry,
            };
            Some(
                hc_compile::certificate::v1_with(program, &compiled, claims)
                    .map_err(|e| anyhow!("{e}"))?,
            )
        }
        None => None,
    };
    std::fs::write(out, serde_json::to_string(&artifact).map_err(anyhow::Error::from)? + "\n")
        .with_context(|| format!("writing {}", out.display()))?;
    if let (Some(path), Some(doc)) = (&options.o2_ir, ir) {
        let text = hc_core::to_canonical(&doc).map_err(|e| anyhow!("{e}"))?;
        std::fs::write(path, text + "\n").with_context(|| format!("writing {}", path.display()))?;
    }
    if let Some(path) = gas_meta {
        let meta = hc_compile::certificate::gas_meta(program, &compiled, bytes);
        let text = hc_core::to_canonical(&meta).map_err(|e| anyhow!("{e}"))?;
        std::fs::write(path, text + "\n").with_context(|| format!("writing {}", path.display()))?;
    }
    if let (Some(path), Some(c)) = (cert, certificate) {
        let text = hc_core::to_canonical(&c).map_err(|e| anyhow!("{e}"))?;
        std::fs::write(path, text + "\n").with_context(|| format!("writing {}", path.display()))?;
    }
    Ok(())
}

fn run(command: Command) -> Result<(), Failure> {
    match command {
        Command::Compile { sierra, out, options } => {
            distinct_paths(
                &sierra,
                &[
                    Some(&out),
                    options.cert_v1.as_deref(),
                    options.gas_meta.as_deref(),
                    options.o2_ir.as_deref(),
                ],
            )?;
            let bytes =
                std::fs::read(&sierra).with_context(|| format!("reading {}", sierra.display()))?;
            let program = hc_sierra::read_program(&bytes).map_err(|e| anyhow!("{e}"))?;
            compile(&bytes, &program, &out, &options, ClaimsArg::Baseline)?;
        }
        Command::CompileCairo { source, out, frontend, text, casm, options } => {
            compile_cairo(&source, &out, frontend, text.as_deref(), casm.as_deref(), &options)?;
        }
        Command::SierraText { path } => {
            let bytes =
                std::fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            let p = hc_sierra::read_program(&bytes).map_err(|e| anyhow!("{e}"))?;
            print!("{}", hc_sierra::render(&p));
        }
        Command::SierraSections { path } => {
            let text = std::fs::read_to_string(&path)
                .with_context(|| format!("reading {}", path.display()))?;
            let program = hc_sierra::parse(&text).map_err(anyhow::Error::from)?;
            let sections = BTreeMap::from([
                ("functions", program.functions.len()),
                ("libfuncs", program.libfuncs.len()),
                ("statements", program.statements.len()),
                ("types", program.types.len()),
            ]);
            println!("{}", serde_json::to_string(&sections).map_err(anyhow::Error::from)?);
        }
        Command::Decode { word } => {
            let word: u128 = word.parse().with_context(|| format!("`{word}` is not a word"))?;
            let instruction = hc_casm::decode(word).map_err(|err| anyhow!("{err}"))?;
            println!("{instruction:?}");
        }
        Command::Version => {
            println!(
                "hc 0.0.0 (production Sierra->CASM compiler, Sierra v1, upstream cairo-lang 2.19.6)"
            );
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    match run(Cli::parse().command) {
        Ok(()) => ExitCode::SUCCESS,
        Err(Failure::Unsupported(why)) => {
            eprintln!("{why}");
            ExitCode::from(EXIT_UNSUPPORTED)
        }
        Err(Failure::Other(e)) => {
            eprintln!("error: {e:#}");
            ExitCode::FAILURE
        }
    }
}
