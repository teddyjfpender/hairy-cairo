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

use crate::exit::{ERROR, FINDING};
use crate::problem::{self, Code, Problem};
use crate::report::Sink;
use crate::scratch::Scratch;
use crate::{EDITIONS, certify, oracle, process};

/// Changes when a field is removed or gets another meaning. New fields can appear without that.
const FORMAT: &str = "hc-run/v1";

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
    /// Only this package of a Scarb workspace.
    #[arg(long, short = 'p', value_name = "NAME")]
    package: Option<String>,
    /// Gas for the call. The default is more than any normal call needs.
    #[arg(long, value_name = "GAS")]
    available_gas: Option<u64>,
    /// Compile without a gas counter. This is another program, and more checks can accept it.
    #[arg(long, conflicts_with = "available_gas")]
    no_gas: bool,
    /// The edition of a .cairo file. Without this option it is `2023_01`, as for the official
    /// compiler. A Scarb project names its edition in Scarb.toml.
    #[arg(long, value_name = "NAME", value_parser = EDITIONS)]
    edition: Option<String>,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
}

/// A program that is ready to run.
pub(crate) struct Compiled {
    pub(crate) name: String,
    pub(crate) metered: bool,
    pub(crate) sierra: Vec<u8>,
    pub(crate) casm: Vec<u8>,
}

/// Read the files of a certified run, and compare them with its report.
fn kept(dir: &Path) -> Result<Vec<Compiled>> {
    let report = fs::read(dir.join("report.json"))
        .with_context(|| format!("{} is not a directory from hc certify -o", dir.display()))?;
    let report: Value = serde_json::from_slice(&report).context("report.json is not valid")?;
    ensure!(
        report["format"] == certify::FORMAT && report["result"] == "certified",
        "{} has no report of a certified program",
        dir.display()
    );
    let units = report["units"].as_array().context("the report has no programs")?;
    let read = |n: usize, unit: &Value| -> Result<Compiled> {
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
        Ok(Compiled {
            name: unit["name"].as_str().context("a program has no name")?.to_owned(),
            metered: unit["metered"].as_bool().context("a program has no gas mode")?,
            sierra: file("sierra.json")?,
            casm: file("casm.json")?,
        })
    };
    units.iter().enumerate().map(|(n, unit)| read(n, unit)).collect()
}

/// The error for a contract class, or another JSON file.
pub(crate) fn no_contracts() -> Problem {
    Problem::new(
        Code::Usage,
        "hc run takes no single JSON file, and it does not call contracts",
        "give a .cairo file, a Scarb project or the directory of hc certify -o",
    )
}

/// The error for a program that does not compile. If only our front end does not know a part of it,
/// the answer is unknown, with exit code 3.
pub(crate) fn refused(reason: String, next: Option<String>, unsupported: bool) -> anyhow::Error {
    let code = if unsupported { Code::Unsupported } else { Code::BuildFailed };
    Problem { code, reason, next }.into()
}

fn choose(mut codes: Vec<Compiled>, wanted: Option<&str>) -> Result<Compiled> {
    if let Some(wanted) = wanted {
        let fits =
            |code: &Compiled| code.name == wanted || code.name.split('.').next() == Some(wanted);
        if !codes.iter().any(fits) {
            let names: Vec<_> = codes.iter().map(|code| code.name.as_str()).collect();
            let next = format!("give one of these names to -p: {}", names.join(", "));
            return Err(Problem::new(
                Code::Usage,
                format!("no program has the name {wanted}"),
                next,
            )
            .into());
        }
        codes.retain(fits);
    }
    let names: Vec<_> = codes.iter().map(|code| code.name.clone()).collect();
    if let Ok([code]) = <[Compiled; 1]>::try_from(codes) {
        return Ok(code);
    }
    let next = format!("choose one with -p: {}", names.join(", "));
    Err(Problem::new(Code::Usage, "there is more than one program", next).into())
}

fn answer(options: &Options, code: &Compiled) -> Result<Value> {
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
        if options.available_gas.is_some() {
            return Err(Problem::new(
                Code::Usage,
                "the program has no gas counter",
                "remove --available-gas",
            )
            .into());
        }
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
    let answer: Value =
        serde_json::from_slice(&fs::read(out)?).context("invalid answer from hc-oracle")?;
    if answer["result"] == "usage" {
        let next = "choose the function with --entry, and write each value as in Cairo, such as 7, \
                    true, 'abc' or '[1, 2]'";
        return Err(
            Problem::new(Code::Usage, answer["text"].as_str().unwrap_or_default(), next).into()
        );
    }
    Ok(answer)
}

/// What to do after a call without a result.
fn next(answer: &Value) -> Option<&'static str> {
    match (answer["result"].as_str(), answer["text"].as_str()) {
        (Some("returned"), _) => None,
        (Some("panicked"), Some("'Out of gas'")) => Some(
            "look for a loop or a recursion that does not end. If the call needs more gas, give it \
             with --available-gas",
        ),
        (Some("panicked"), _) => Some(
            "look for this text in your source. If it is not there, an operation of the core \
             library panicked, such as a sum that is too large",
        ),
        _ => Some("look for a loop or a recursion that does not end"),
    }
}

fn text(answer: &Value, options: &Options) -> String {
    let field = |key: &str| answer[key].as_str().unwrap_or_default();
    let call = format!("{}({})", field("function"), options.args.join(", "));
    let first = match field("result") {
        "returned" => format!("{call} = {}", field("text")),
        ended => format!("{call} {ended}: {}", field("text")),
    };
    let steps = answer["steps"].as_u64().map(|n| format!("{n} steps"));
    let gas = answer["gas"].as_str().map(|n| format!("{n} gas"));
    let cost: Vec<_> = steps.into_iter().chain(gas).collect();
    let cost = if cost.is_empty() { String::new() } else { format!("  {}\n", cost.join(", ")) };
    let path = options.path.display();
    let note = if answer["certified"] == true {
        format!("This was the certified code in {path}. A run shows one case and proves nothing.")
    } else {
        format!("hc compiled {path} for this run. Nothing checked the code: hc certify does that.")
    };
    format!("{first}\n{cost}  {note}\n")
}

fn execute(options: &Options) -> Result<(Value, u8)> {
    if !options.path.is_dir() && options.path.extension().is_some_and(|x| x == "json") {
        return Err(no_contracts().into());
    }
    let certified = options.path.join("report.json").is_file();
    let codes = if certified {
        if options.no_gas || options.edition.is_some() {
            let reason = format!("{} has compiled code", options.path.display());
            return Err(Problem::new(
                Code::Usage,
                reason,
                "remove --no-gas and --edition, which are for a source",
            )
            .into());
        }
        kept(&options.path)?
    } else {
        let (package, edition) = (options.package.as_deref(), options.edition.as_deref());
        certify::compile_only(&options.path, package, !options.no_gas, edition)?
    };
    let code = choose(codes, options.package.as_deref())?;
    let mut answer = answer(options, &code)?;
    answer["format"] = FORMAT.into();
    answer["certified"] = certified.into();
    let next = next(&answer);
    answer["next"] = next.into();
    let code = if next.is_some() { FINDING } else { 0 };
    Ok((answer, code))
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let sink = Sink {
        command: "run",
        json: options.json,
        report: options.report.as_ref(),
        markdown: None,
        inputs: vec![&options.path],
    };
    sink.run(|| execute(options), |answer| text(answer, options), |_| String::new())
        .unwrap_or_else(|error| problem::print("run", options.json, ERROR, &error))
}
