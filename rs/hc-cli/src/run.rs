//! `hc run`: run one function of a certified program, or of a program that `hc` compiles now.
//!
//! The run is in the official VM, with our CASM. It shows one result and proves nothing. Exit code 0
//! means that the function returned, 1 that it panicked or stopped, and 2 is an error.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use anyhow::{Context, Result, bail, ensure};
use hc_core::sha256_hex;
use serde_json::Value;

use crate::scratch::Scratch;
use crate::{EDITIONS, certify, oracle, problem, process};

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
const FORMAT: &str = "hc-run/v1";

pub(crate) const ERROR: u8 = 2;

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// A directory from `hc certify -o`, a .cairo file or a Scarb project.
    path: PathBuf,
    /// One value for each parameter, written as in Cairo: 7, -1, true, 'abc', "a text", [1, 2] or
    /// (1, true). Put values with special characters in quotes for your shell.
    #[arg(allow_negative_numbers = true)]
    args: Vec<String>,
    /// The function, such as `main` or `shop::checkout`. The default is `main`, or the only function.
    #[arg(long, value_name = "NAME")]
    entry: Option<String>,
    /// The program, if there is more than one. The name is the one in the report.
    #[arg(long, short = 'p', value_name = "NAME")]
    package: Option<String>,
    /// Gas for the call. The default is more than any normal call needs.
    #[arg(long, value_name = "GAS")]
    available_gas: Option<u64>,
    /// Compile a source without a gas counter.
    #[arg(long, conflicts_with = "available_gas")]
    no_gas: bool,
    /// The edition of a .cairo file. The default is `2023_01`.
    #[arg(long, value_name = "NAME", value_parser = EDITIONS)]
    edition: Option<String>,
    /// Print the answer as JSON.
    #[arg(long)]
    json: bool,
}

/// A program that is ready to run.
pub(crate) struct Code {
    pub(crate) name: String,
    pub(crate) metered: bool,
    pub(crate) sierra: Vec<u8>,
    pub(crate) casm: Vec<u8>,
}

/// Read the files of a certified run, and compare them with its report.
fn kept(dir: &Path) -> Result<Vec<Code>> {
    let report = fs::read(dir.join("report.json"))
        .with_context(|| format!("{} is not a directory from hc certify -o", dir.display()))?;
    let report: Value = serde_json::from_slice(&report).context("report.json is not valid")?;
    ensure!(
        report["format"] == certify::FORMAT && report["result"] == "certified",
        "{} has no report of a certified program",
        dir.display()
    );
    let units = report["units"].as_array().context("the report has no programs")?;
    let read = |n: usize, unit: &Value| -> Result<Code> {
        let prefix = if units.len() == 1 { String::new() } else { format!("{n}.") };
        let file = |name: &str| -> Result<Vec<u8>> {
            let path = dir.join(format!("{prefix}{name}"));
            let bytes = fs::read(&path).with_context(|| format!("reading {}", path.display()))?;
            ensure!(
                unit["sha256"][name] == sha256_hex(&bytes).as_str(),
                "{} is not the file that was certified. It changed after the report",
                path.display()
            );
            Ok(bytes)
        };
        Ok(Code {
            name: unit["name"].as_str().context("a program has no name")?.to_owned(),
            metered: unit["metered"].as_bool().context("a program has no gas mode")?,
            sierra: file("sierra.json")?,
            casm: file("casm.json")?,
        })
    };
    units.iter().enumerate().map(|(n, unit)| read(n, unit)).collect()
}

fn choose(mut codes: Vec<Code>, wanted: Option<&str>) -> Result<Code> {
    if let Some(wanted) = wanted {
        let fits = |code: &Code| code.name == wanted || code.name.split('.').next() == Some(wanted);
        ensure!(codes.iter().any(fits), "no program has the name {wanted}");
        codes.retain(fits);
    }
    let names: Vec<_> = codes.iter().map(|code| code.name.clone()).collect();
    match <[Code; 1]>::try_from(codes) {
        Ok([code]) => Ok(code),
        Err(_) => bail!("choose one program with -p: {}", names.join(", ")),
    }
}

fn answer(options: &Options, code: &Code) -> Result<Value> {
    let work = Scratch::new(&std::env::temp_dir())?;
    let [sierra, casm, out] = ["sierra.json", "casm.json", "answer.json"].map(|n| work.path(n));
    fs::write(&sierra, &code.sierra)?;
    fs::write(&casm, &code.casm)?;
    let mut command = Command::new(oracle());
    command.arg("call").arg(&sierra).arg("--casm").arg(&casm).arg("-o").arg(&out);
    if let Some(entry) = &options.entry {
        command.args(["--entry", entry]);
    }
    if !code.metered {
        ensure!(options.available_gas.is_none(), "the program has no gas counter");
        command.arg("--no-gas");
    } else if let Some(gas) = options.available_gas {
        command.args(["--available-gas", &gas.to_string()]);
    }
    let done = process::output(command.arg("--").args(&options.args))
        .context("cannot run hc-oracle (set HC_ORACLE)")?;
    // What the program prints. It is not part of the answer.
    let mut printed = std::io::stdout().lock();
    if options.json {
        std::io::stderr().lock().write_all(&done.stdout)?;
    } else {
        printed.write_all(&done.stdout)?;
    }
    if !done.status.success() {
        let message = String::from_utf8_lossy(&done.stderr);
        bail!("{}", message.trim().trim_start_matches("Error: "));
    }
    serde_json::from_slice(&fs::read(out)?).context("invalid answer from hc-oracle")
}

fn text(answer: &Value, options: &Options, certified: bool) -> String {
    let field = |key: &str| answer[key].as_str().unwrap_or_default();
    let call = format!("{}({})", field("function"), options.args.join(", "));
    let first = match field("status") {
        "returned" => format!("{call} = {}", field("text")),
        status => format!("{call} {status}: {}", field("text")),
    };
    let steps = answer["steps"].as_u64().map(|n| format!("{n} steps"));
    let gas = answer["gas"].as_str().map(|n| format!("{n} gas"));
    let cost: Vec<_> = steps.into_iter().chain(gas).collect();
    let cost = if cost.is_empty() { String::new() } else { format!("  {}\n", cost.join(", ")) };
    let path = options.path.display();
    let note = if certified {
        format!("This was the certified code in {path}. A run shows one case and proves nothing.")
    } else {
        format!("hc compiled {path} for this run. Nothing checked the code: hc certify does that.")
    };
    format!("{first}\n{cost}  {note}\n")
}

fn execute(options: &Options) -> Result<(Value, bool)> {
    ensure!(
        options.path.is_dir() || options.path.extension().is_none_or(|x| x != "json"),
        "hc run takes no single JSON file. Give the directory from hc certify -o, a .cairo file or a \
         Scarb project. It does not call contracts"
    );
    let certified = options.path.join("report.json").is_file();
    let codes = if certified {
        ensure!(
            !options.no_gas && options.edition.is_none(),
            "--no-gas and --edition are for a source. {} has compiled code",
            options.path.display()
        );
        kept(&options.path)?
    } else {
        let (package, edition) = (options.package.as_deref(), options.edition.as_deref());
        certify::compile_only(&options.path, package, !options.no_gas, edition)?
    };
    let code = choose(codes, options.package.as_deref())?;
    Ok((answer(options, &code)?, certified))
}

pub(crate) fn run(options: &Options) -> ExitCode {
    match execute(options) {
        Ok((mut answer, certified)) => {
            if options.json {
                answer["format"] = FORMAT.into();
                answer["certified"] = certified.into();
                println!("{answer}");
            } else {
                print!("{}", text(&answer, options, certified));
            }
            ExitCode::from(u8::from(answer["status"] != "returned"))
        }
        Err(e) => problem::print("run", options.json, ERROR, &e),
    }
}
