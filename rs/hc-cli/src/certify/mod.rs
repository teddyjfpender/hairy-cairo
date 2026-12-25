//! `hc certify`: compile, run every check of this build, and report what is proved.
//!
//! A refusal is a normal answer. The report repeats only claims whose receipt fits the checked files
//! in every byte.

mod adapters;
mod checks;
mod claims;
mod compiled;
mod names;
mod place;
mod premises;
mod report;
mod tree;
mod unit;

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use self::checks::{Check, Checker, Session, Status};
use self::claims::Claim;
use self::place::Place;
pub(crate) use self::report::FORMAT;
use self::unit::{Program, Refusal, Stop, TARGET, Unit};
use crate::EDITIONS;
use crate::engine::store::Store;
use crate::exit::{ERROR, FINDING};
use crate::fresh;
use crate::identity;
use crate::problem::{self, Code, Problem};
use crate::project::Selection;
use crate::run::{Compiled, no_contracts, refused};

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// A .cairo file, a Scarb project (its directory or Scarb.toml), or a contract class in JSON.
    path: PathBuf,
    /// Compile without a gas counter. This is another program, and more checks can accept it.
    #[arg(long)]
    no_gas: bool,
    /// Fail with exit code 1 when a claim is not reached. Repeat it, or separate names by commas.
    #[arg(long, value_enum, value_delimiter = ',', value_name = "CLAIM")]
    require: Vec<Claim>,
    /// Refuse a program whose proof uses an assumption named `external_*`.
    #[arg(long)]
    reject_external: bool,
    /// The edition of a .cairo file. Without this option it is `2023_01`, as for the official
    /// compiler. A Scarb project names its edition in Scarb.toml.
    #[arg(long, value_name = "NAME", value_parser = EDITIONS)]
    edition: Option<String>,
    /// Also compare this compiled class, from Scarb or the network, with the code that was checked.
    /// Another bytecode or entry point gives exit code 1. For a contract class only.
    #[arg(long, value_name = "FILE")]
    casm: Option<PathBuf>,
    /// Print the full report as JSON.
    #[arg(long)]
    json: bool,
    /// Also write the JSON report to a file.
    #[arg(long, value_name = "FILE")]
    report: Option<PathBuf>,
    /// Write the checked files to a new directory, if the program is certified.
    #[arg(short = 'o', long, value_name = "DIR")]
    out: Option<PathBuf>,
    /// Stop each program that this command starts after this time.
    #[arg(long, value_name = "SECONDS", default_value_t = 600,
          value_parser = clap::value_parser!(u64).range(1..))]
    timeout: u64,
    /// Only this package of a Scarb workspace.
    #[arg(long, short = 'p', value_name = "NAME", value_delimiter = ',')]
    package: Vec<String>,
    /// Scarb profile.
    #[arg(long, value_name = "NAME", default_value = "dev")]
    profile: String,
    #[command(flatten)]
    fresh: fresh::Stale,
}

enum Input {
    File,
    Project(PathBuf),
    Class(Vec<u8>, Box<Value>),
}

/// The variables that replace a program or a library that this command uses, with the kinds of input
/// for which it reads them. A reader of the report has to know that they were set.
const OVERRIDES: [(&str, &[&str]); 7] = [
    ("HC_CHECK", &["cairo file", "scarb project", "contract class"]),
    ("HC_HS", &["cairo file", "scarb project", "contract class"]),
    ("HC_ORACLE", &["cairo file", "scarb project", "contract class"]),
    ("HC_CORELIB", &["cairo file", "scarb project"]),
    ("HC_SCARB", &["scarb project"]),
    ("HC_CLASS_CHECK", &["contract class"]),
    ("HC_HOST_RUN", &["contract class"]),
];

fn overrides(kind: &str) -> Vec<Value> {
    let set = OVERRIDES.iter().filter(|(_, kinds)| kinds.contains(&kind) || kind == "unknown");
    set.filter_map(|(name, _)| std::env::var_os(name).map(|value| (name, value)))
        .map(|(name, value)| json!({"name": name, "value": value.to_string_lossy()}))
        .collect()
}

impl Input {
    fn kind(&self) -> &'static str {
        match self {
            Self::File => "cairo file",
            Self::Project(_) => "scarb project",
            Self::Class(..) => "contract class",
        }
    }

    /// The versions that a class names. Nothing else depends on them.
    fn versions(&self) -> Value {
        let Self::Class(_, class) = self else { return Value::Null };
        match hc_sierra::class_versions(&class["sierra_program"]) {
            Ok([sierra, compiler]) => json!({"sierra": sierra, "compiler": compiler}),
            Err(_) => Value::Null,
        }
    }

    /// The class hash and the digest of a class file.
    fn identity(&self, options: &Options) -> Result<Value> {
        match self {
            Self::Class(bytes, _) => identity::class(&options.path, bytes),
            Self::File | Self::Project(_) => Ok(Value::Null),
        }
    }

    fn read(path: &Path) -> Result<Self> {
        let wrong = |what: &str| {
            let next =
                "give a .cairo file, the directory of a Scarb project or a *.contract_class.json";
            Problem::new(Code::Usage, format!("{} {what}", path.display()), next)
        };
        let meta = path.metadata().with_context(|| format!("opening {}", path.display()))?;
        if meta.is_dir() {
            let manifest = path.join("Scarb.toml");
            if manifest.is_file() {
                return Ok(Self::Project(manifest));
            }
            return Err(wrong("has no Scarb.toml").into());
        }
        if path.file_name().is_some_and(|name| name == "Scarb.toml") {
            return Ok(Self::Project(path.to_path_buf()));
        }
        match path.extension().and_then(|x| x.to_str()) {
            Some("cairo") => return Ok(Self::File),
            Some("json") => {}
            _ => return Err(wrong("has no name that ends with .cairo or .json").into()),
        }
        let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let class = crate::class::parse(path, &bytes)?;
        Ok(Self::Class(bytes, Box::new(class)))
    }
}

/// One program: what the compiler refused, or the compiled files with the answers of the checks.
enum Outcome {
    Refused(String, Box<Refusal>),
    Checked(Box<Unit>, Vec<Check>),
}

fn edition_fits(edition: Option<&str>, input: &Input) -> Result<()> {
    if edition.is_none() || matches!(input, Input::File) {
        return Ok(());
    }
    let reason = "--edition is for a single .cairo file. A Scarb project names its edition in \
                  Scarb.toml, and a class has none";
    Err(Problem::new(Code::Usage, reason, "remove --edition").into())
}

/// Compile every program of a source without any check, for `hc run`.
pub(crate) fn compile_only(
    path: &Path,
    package: Option<&str>,
    gas: bool,
    edition: Option<&str>,
) -> Result<Vec<Compiled>> {
    let input = Input::read(path)?;
    edition_fits(edition, &input)?;
    let unit = |built: Result<Unit, Stop>| match built {
        Ok(unit) => {
            for warning in &unit.warnings {
                let place = warning.place.as_ref().map(Place::json).unwrap_or_default();
                let at = report::location(&place).map_or(String::new(), |at| format!(" {at}"));
                eprintln!("warning: {}{at}", warning.text);
            }
            unit.code()
        }
        Err(Stop::Error(e)) => Err(e),
        Err(Stop::Refused(why)) => {
            let place = why.place.as_ref().map(Place::json).unwrap_or_default();
            let at = report::location(&place).map_or(String::new(), |at| format!(" {at}"));
            let reason = format!("refused at {}: {}{at}", why.stage, why.reason);
            let unsupported = why.unsupported();
            Err(refused(reason, why.help.map(std::borrow::Cow::into_owned), unsupported))
        }
    };
    match &input {
        Input::File => {
            let program = Program::file(path, gas, edition.unwrap_or(EDITIONS[0]))?;
            Ok(vec![unit(program.compile())?])
        }
        Input::Project(manifest) => {
            let packages = package.map(str::to_owned).into_iter().collect();
            let workspace = Selection::of(manifest.clone(), packages, "dev".into()).resolve()?;
            let typed = manifest.parent().unwrap_or(Path::new(""));
            let built = workspace.units.keys().map(|key| {
                let program = Program::target(&workspace, key, gas, typed);
                unit(program.and_then(|program| program.compile()))
            });
            built.collect()
        }
        Input::Class(..) => Err(no_contracts().into()),
    }
}

/// Compile and check every program of the input.
///
/// The files of all targets are read before any program except Scarb starts, and compared after the
/// last one has ended. So a program that runs for one target cannot choose the text of another.
fn examine(options: &Options, input: &Input) -> Result<Vec<Outcome>> {
    edition_fits(options.edition.as_deref(), input)?;
    if options.casm.is_some() && !matches!(input, Input::Class(..)) {
        let next = "give the *.contract_class.json that Scarb writes into target/dev";
        return Err(Problem::new(Code::Usage, "--casm needs a contract class", next).into());
    }
    let name = options.path.display().to_string();
    let workspace;
    let mut programs = Vec::new();
    match input {
        Input::File => {
            let edition = options.edition.as_deref().unwrap_or(EDITIONS[0]);
            let program = Program::file(&options.path, !options.no_gas, edition)?;
            programs.push((name.clone(), Ok(program)));
        }
        Input::Project(manifest) => {
            let (package, profile) = (options.package.clone(), options.profile.clone());
            workspace = Selection::of(manifest.clone(), package, profile).resolve()?;
            let typed = manifest.parent().unwrap_or(Path::new(""));
            for key in workspace.units.keys() {
                let program = match Program::target(&workspace, key, !options.no_gas, typed) {
                    Err(Stop::Error(e)) => return Err(e),
                    Err(Stop::Refused(why)) => Err(why),
                    Ok(program) => Ok(program),
                };
                programs.push((key.clone(), program));
            }
        }
        Input::Class(..) if options.no_gas => {
            let reason = "a contract class always has a gas counter";
            return Err(Problem::new(Code::Usage, reason, "remove --no-gas").into());
        }
        Input::Class(..) => {}
    }
    let checker = Checker::find();
    let mut rows = Vec::new();
    let mut add = |name: &str, built: Result<Unit, Stop>| -> Result<()> {
        let mut unit = match built {
            Ok(unit) => unit,
            Err(Stop::Refused(why)) => {
                rows.push(Outcome::Refused(name.to_owned(), why));
                return Ok(());
            }
            Err(Stop::Error(e)) => return Err(e),
        };
        let mut checks =
            Session { unit: &mut unit, checker: &checker, required: &options.require }.run();
        if matches!(input, Input::Class(..)) {
            let official = compiled::official(&unit);
            unit.compiled = compiled::named(&official);
            if let Some(path) = &options.casm {
                checks.push(compiled::check(&unit, path, &official)?);
            }
        }
        unit.unchanged()?;
        rows.push(Outcome::Checked(Box::new(unit), checks));
        Ok(())
    };
    if let Input::Class(bytes, class) = input {
        add(&name, unit::class(&options.path, bytes.clone(), class))?;
        let after = std::fs::read(&options.path).context("reading the class again")?;
        ensure!(after == *bytes, "{name} changed during the run");
    }
    let mut compiled = Vec::new();
    for (name, program) in programs {
        match program {
            Ok(program) => {
                add(&name, program.compile())?;
                compiled.push(program);
            }
            Err(why) => add(&name, Err(Stop::Refused(why)))?,
        }
    }
    // No program runs after this. The report and the kept files come from memory.
    for program in &compiled {
        program.unchanged()?;
    }
    Ok(rows)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Verdict {
    Certified,
    NotCertified,
    Error,
}

impl Verdict {
    const fn code(self) -> u8 {
        match self {
            Self::Certified => 0,
            Self::NotCertified => FINDING,
            Self::Error => ERROR,
        }
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Certified => "certified",
            Self::NotCertified => "not-certified",
            Self::Error => "error",
        }
    }
}

fn granted(checks: &[Check]) -> Vec<Claim> {
    let mut claims: Vec<Claim> =
        checks.iter().filter_map(|c| c.grant).flat_map(|g| g.claims).copied().collect();
    claims.sort_unstable();
    claims.dedup();
    claims
}

/// The verdict on one program, with the reasons for everything except a clean yes.
fn judge(
    name: &str,
    checks: &[Check],
    required: &[Claim],
    reject_external: bool,
) -> (Verdict, Vec<String>) {
    let (mut errors, mut gaps) = (Vec::new(), Vec::new());
    let claims = granted(checks);
    let failed = |check: &Check| {
        let needed = check.offers.iter().any(|claim| {
            (*claim == Claim::SierraToCasm || required.contains(claim)) && !claims.contains(claim)
        });
        // A certified program needs the agreement of the second backend, which offers no claim.
        check.status == Status::Failed && (needed || check.id == "second-backend")
    };
    for check in checks {
        let why = check.reason.as_deref().unwrap_or("no reason given");
        if check.status == Status::Untrusted {
            errors.push(format!("{name}: {} gave an untrusted answer: {why}", check.id));
        } else if failed(check) {
            errors.push(format!("{name}: {} failed: {why}", check.id));
        }
    }
    if let Some(check) = checks.iter().find(|c| c.id == compiled::ID)
        && check.status == Status::Refused
    {
        gaps.push(format!(
            "{name}: {}",
            check.reason.as_deref().unwrap_or("another compiled class")
        ));
    }
    if !claims.contains(&Claim::SierraToCasm) {
        gaps.push(format!("{name}: the checker did not accept the step from Sierra to CASM"));
    }
    for claim in required {
        if !claims.contains(claim) {
            gaps.push(format!("{name}: the required claim {} was not reached", claim.name()));
        }
    }
    if reject_external {
        let base = checks.iter().find(|c| c.id == "sierra-casm-complete");
        let scopes = base.and_then(|c| c.receipt.as_ref()?["proof_scopes"].as_object());
        for scope in scopes.into_iter().flat_map(serde_json::Map::keys) {
            if scope.starts_with("external_") {
                gaps.push(format!("{name}: --reject-external refuses the assumption {scope}"));
            }
        }
    }
    if !errors.is_empty() {
        (Verdict::Error, errors)
    } else if !gaps.is_empty() {
        (Verdict::NotCertified, gaps)
    } else {
        (Verdict::Certified, Vec::new())
    }
}

struct Summary {
    verdict: Verdict,
    reasons: Vec<String>,
    /// The claims that every program has.
    claims: Vec<Claim>,
}

fn summarize(options: &Options, rows: &[Outcome]) -> Summary {
    let (mut verdict, mut reasons) = (Verdict::Certified, Vec::new());
    let mut claims: Option<Vec<Claim>> = None;
    for row in rows {
        let (one, why, reached) = match row {
            Outcome::Refused(name, why) => {
                let text = format!("{name}: refused at {}", why.stage);
                (Verdict::NotCertified, vec![text], Vec::new())
            }
            Outcome::Checked(unit, checks) => {
                let (one, why) =
                    judge(&unit.name, checks, &options.require, options.reject_external);
                (one, why, granted(checks))
            }
        };
        if one.code() > verdict.code() {
            verdict = one;
        }
        reasons.extend(why);
        claims = Some(claims.map_or_else(
            || reached.clone(),
            |all| all.into_iter().filter(|claim| reached.contains(claim)).collect(),
        ));
    }
    if rows.is_empty() {
        return Summary {
            verdict: Verdict::Error,
            reasons: vec!["there is no program to check".into()],
            claims: Vec::new(),
        };
    }
    Summary { verdict, reasons, claims: claims.unwrap_or_default() }
}

/// What a reader of the result has to know first.
fn notes(options: &Options, kind: &str, verdict: Verdict, rows: &[Outcome]) -> Vec<String> {
    let mut notes = Vec::new();
    let units = || {
        rows.iter().filter_map(|row| match row {
            Outcome::Checked(unit, _) => Some(unit),
            Outcome::Refused(..) => None,
        })
    };
    if verdict == Verdict::Error || kind == "contract class" || units().next().is_none() {
        return notes;
    }
    for name in units().flat_map(|unit| unit.contracts()) {
        notes.push(format!(
            "{name} has a Starknet contract. This report is about its functions as an ordinary \
             program, NOT about the class that you deploy. Build the contract with Scarb, and give \
             the .contract_class.json file to this command."
        ));
    }
    let place = match &options.out {
        Some(dir) if verdict == Verdict::Certified => format!("It is in {}.", dir.display()),
        _ => "The option -o DIR writes it to a directory.".to_owned(),
    };
    notes.push(format!(
        "hc made the code that was checked. {place} The code that Scarb or the official compiler \
         makes from the same source is other code, and this report does not cover it."
    ));
    if kind == "cairo file" && options.edition.is_none() {
        notes.push(format!(
            "The file was read with edition {}, like the official compiler does for a single file. \
             This edition ignores a missing `pub`, so a Scarb project can refuse the same code. \
             Choose another one with --edition.",
            EDITIONS[0]
        ));
    }
    notes
}

/// The advice for the refusal that kept a program from a certificate.
fn next(verdict: Verdict, units: &[Value], missing: &[&str]) -> Value {
    if verdict != Verdict::NotCertified {
        return Value::Null;
    }
    let help = |unit: &Value| {
        let checks = unit["checks"].as_array().into_iter().flatten();
        let offers = |check: &Value| {
            let claims = check["offers"].as_array().into_iter().flatten();
            claims.filter_map(Value::as_str).any(|claim| missing.contains(&claim))
        };
        let mut found = checks.filter(|check| offers(check)).map(|check| &check["help"]);
        let refusal = Some(&unit["refusal"]["help"]).filter(|help| !help.is_null());
        refusal.or_else(|| found.find(|help| !help.is_null())).cloned()
    };
    units.iter().find_map(help).unwrap_or(Value::Null)
}

/// An error proves nothing, so its report has no claims.
fn render(options: &Options, kind: &str, summary: &Summary, rows: &[Outcome]) -> Value {
    let compared = options.casm.is_some();
    let claims = if summary.verdict == Verdict::Error { &[][..] } else { &summary.claims };
    let units: Vec<Value> = rows
        .iter()
        .map(|row| match row {
            Outcome::Refused(name, why) => report::refused(name, why),
            Outcome::Checked(unit, checks) => {
                report::unit(unit, checks, summary.verdict != Verdict::Error)
            }
        })
        .collect();
    let needed = options.require.iter().filter(|claim| !claims.contains(claim));
    let mut missing: Vec<&str> = needed.map(|claim| claim.name()).collect();
    if missing.is_empty() {
        missing.push(Claim::SierraToCasm.name());
    }
    let (code, next) = if summary.verdict == Verdict::Error {
        let (code, next) = problem::check(&summary.reasons);
        (json!(code.name()), json!(next))
    } else {
        (Value::Null, next(summary.verdict, &units, &missing))
    };
    let class = kind == "contract class";
    // A list of gaps helps only next to a proof.
    let checked = rows.iter().any(|row| matches!(row, Outcome::Checked(..)));
    let known = units.iter().any(|unit| unit["compiled_class_hash"]["blake2s"].is_string());
    let gaps = if checked { report::gaps(claims, class, compared, known) } else { Vec::new() };
    json!({
        "format": FORMAT, "hc": env!("CARGO_PKG_VERSION"), "cairo": TARGET.version(),
        "input": {"path": options.path.display().to_string(), "kind": kind, "versions": null,
                  "source_check": null},
        "code": code, "next": next,
        "overrides": overrides(kind),
        "result": summary.verdict.name(), "exit_code": summary.verdict.code(),
        "reasons": summary.reasons,
        "notes": notes(options, kind, summary.verdict, rows),
        "claims": claims.iter().map(|c| c.name()).collect::<Vec<_>>(),
        "required": options.require.iter().map(|c| {
            json!({"claim": c.name(), "reached": claims.contains(c)})
        }).collect::<Vec<_>>(),
        "reject_external": options.reject_external,
        "source_covered": claims.iter().any(|claim| claim.covers_source()),
        "production": false, "units": units, "not_covered": gaps,
    })
}

/// Keep the files of a certified run. The report is one of them.
fn keep(dir: &Path, rows: &[Outcome], report: &Value) -> Result<()> {
    let mut store = Store::open(dir, false)?;
    for (n, row) in rows.iter().enumerate() {
        if let Outcome::Checked(unit, _) = row {
            let prefix = if rows.len() == 1 { String::new() } else { format!("{n}.") };
            for (name, bytes) in unit.files() {
                store.put(&format!("{prefix}{name}"), bytes.clone())?;
            }
        }
    }
    store.json("report.json", report)?;
    store.finish(dir)
}

fn publish(options: &Options, report: &Value, rows: &[Outcome]) -> Result<()> {
    if let (Some(dir), true) = (&options.out, report["result"] == "certified") {
        keep(dir, rows, report).with_context(|| format!("writing {}", dir.display()))?;
    }
    save(options, &format!("{report}\n"))
}

/// Write the file of `--report`.
fn save(options: &Options, text: &str) -> Result<()> {
    if let Some(path) = &options.report {
        let inputs = if options.path.is_file() { vec![options.path.clone()] } else { Vec::new() };
        let root = options.path.is_dir().then_some(options.path.as_path());
        let files = vec![(path.clone(), text.into())];
        crate::output::write(&inputs, files, root.as_slice()).context("writing the report")?;
    }
    Ok(())
}

/// The report on an error has the code and the next step that all commands use.
fn failure(options: &Options, kind: &str, error: &anyhow::Error) -> Value {
    let (verdict, reasons) = (Verdict::Error, vec![format!("{error:#}")]);
    let mut report = render(options, kind, &Summary { verdict, reasons, claims: Vec::new() }, &[]);
    let (code, next) = problem::code(error);
    report["code"] = json!(code.name());
    report["next"] = json!(next);
    report
}

pub(crate) fn run(options: &Options) -> ExitCode {
    crate::process::set_limit(Duration::from_secs(options.timeout));
    // As in the other commands: a wrong path is an error at once, and no old report stays.
    let input = save(options, "").and_then(|()| Input::read(&options.path));
    let kind = input.as_ref().map_or("unknown", Input::kind);
    let versions = input.as_ref().map_or(Value::Null, Input::versions);
    let programs = identity::tools();
    let named = input.as_ref().map_or(Ok(Value::Null), |input| input.identity(options));
    let mut source = Value::Null;
    let rows = input.and_then(|input| {
        if matches!(input, Input::Class(..)) {
            source = fresh::Check::new(&options.fresh).file(&options.path)?;
        }
        examine(options, &input)
    });
    // A report about a file has to say which one.
    let rows = rows.and_then(|rows| named.map(|named| (rows, named)));
    let programs = programs.join().unwrap_or_default();
    let named = rows.as_ref().map_or(Value::Null, |(_, named)| named.clone());
    let rows = rows.map(|(rows, _)| rows);
    let complete = |mut report: Value| {
        report["input"]["versions"] = versions.clone();
        report["input"]["source_check"] = source.clone();
        report["input"]["identity"] = named.clone();
        report["programs"] = programs.clone();
        report
    };
    let mut report = complete(match &rows {
        Ok(rows) => render(options, kind, &summarize(options, rows), rows),
        Err(e) => failure(options, kind, e),
    });
    if let Err(e) = publish(options, &report, rows.as_deref().unwrap_or_default()) {
        report = complete(failure(options, kind, &e));
    }
    let text = if options.json { format!("{report}\n") } else { report::text(&report) };
    if let Err(e) = std::io::stdout().lock().write_all(text.as_bytes()) {
        eprintln!("error: writing the report: {e}");
        return ExitCode::from(Verdict::Error.code());
    }
    let code = report["exit_code"].as_u64().and_then(|n| u8::try_from(n).ok());
    ExitCode::from(code.unwrap_or(Verdict::Error.code()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn agreed() -> Check {
        Check { status: Status::Accepted, ..Check::new("second-backend", &[]) }
    }

    fn base(scopes: &Value) -> Check {
        Check::new("sierra-casm-complete", claims::COMPLETE.claims)
            .accepts(claims::COMPLETE, json!({"proof_scopes": scopes}))
    }

    fn source(status: Status) -> Check {
        Check::new("source-casm", claims::SOURCE_CASM).says(status, "x")
    }

    fn verdict(checks: &[Check], required: &[Claim]) -> Verdict {
        judge("p", checks, required, false).0
    }

    #[test]
    fn the_base_check_decides() {
        assert_eq!(verdict(&[agreed(), base(&json!({}))], &[]), Verdict::Certified);
        assert_eq!(verdict(&[agreed()], &[]), Verdict::NotCertified);
        assert_eq!(verdict(&[], &[]), Verdict::NotCertified);
        for (status, expected) in [
            (Status::Refused, Verdict::NotCertified),
            (Status::NotRun, Verdict::NotCertified),
            (Status::Failed, Verdict::Error),
            (Status::Untrusted, Verdict::Error),
        ] {
            let check = Check::new("sierra-casm-complete", claims::COMPLETE.claims);
            assert_eq!(verdict(&[agreed(), check.says(status, "x")], &[]), expected);
        }
        let split = Check::new("second-backend", &[]).says(Status::Failed, "differs");
        assert_eq!(verdict(&[split, base(&json!({}))], &[]), Verdict::Error);
    }

    #[test]
    fn another_check_counts_only_when_required() {
        let run = |status, required: &[Claim]| {
            verdict(&[agreed(), base(&json!({})), source(status)], required)
        };
        let wanted = &[Claim::SourceToCasm][..];
        for status in [Status::Refused, Status::NotAvailable, Status::NotApplicable] {
            assert_eq!(run(status, &[]), Verdict::Certified);
            assert_eq!(run(status, wanted), Verdict::NotCertified);
        }
        assert_eq!(run(Status::Failed, &[]), Verdict::Certified);
        assert_eq!(run(Status::Failed, wanted), Verdict::Error);
        assert_eq!(run(Status::Untrusted, &[]), Verdict::Error);
    }

    #[test]
    fn a_weak_source_claim_is_not_an_exact_one() {
        let weak = Check::new("source-casm", claims::CASM_EXACT.claims)
            .accepts(claims::CASM_SOUND, json!({}));
        let checks = [agreed(), base(&json!({})), weak];
        assert_eq!(verdict(&checks, &[Claim::SourceToCasm]), Verdict::Certified);
        assert_eq!(verdict(&checks, &[Claim::SourceToCasmExact]), Verdict::NotCertified);
    }

    #[test]
    fn external_assumptions_can_be_refused() {
        let checks = [agreed(), base(&json!({"external_system": 1, "range_check": 2}))];
        assert_eq!(judge("p", &checks, &[], false).0, Verdict::Certified);
        let (verdict, why) = judge("p", &checks, &[], true);
        assert_eq!(verdict, Verdict::NotCertified);
        assert_eq!(why.len(), 1);
    }
}
