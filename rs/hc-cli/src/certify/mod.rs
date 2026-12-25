//! `hc certify`: compile, run every check of this build, and report what is proved.
//!
//! Exit code 0 means certified, 1 not certified, 2 error. A refusal is a normal answer. The report
//! repeats only claims whose receipt fits the checked files in every byte.

mod adapters;
mod calls;
mod checks;
mod claims;
mod front;
mod names;
mod place;
mod program;
mod report;
mod tree;
mod unit;

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use anyhow::{Context, Result, anyhow, bail, ensure};
use serde_json::{Value, json};

use self::checks::{Check, Checker, Session, Status};
use self::claims::Claim;
use self::program::{Front, Program};
use self::unit::{Refusal, Stop, TARGET, Unit};
use crate::engine::store::{Store, absent};
use crate::project::{Selection, Workspace};
use crate::{Failure, upstream};

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// A .cairo file, a Scarb project (its directory or Scarb.toml), or a contract class in JSON.
    path: PathBuf,
    /// Compile without a gas counter. More checks can accept such a program.
    #[arg(long)]
    no_gas: bool,
    /// The front end for Cairo source. With `upstream` no claim is about the source. [default: native]
    #[arg(long, value_enum)]
    frontend: Option<Front>,
    /// Fail with exit code 1 when a claim is not reached. Repeat it, or separate names by commas.
    #[arg(long, value_enum, value_delimiter = ',', value_name = "CLAIM")]
    require: Vec<Claim>,
    /// Refuse a program whose proof uses an assumption named `external_*`.
    #[arg(long)]
    reject_external: bool,
    /// Print the report as JSON.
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
    /// Certify only these packages of a Scarb workspace.
    #[arg(long, short = 'p', value_delimiter = ',')]
    package: Vec<String>,
    /// Scarb profile.
    #[arg(long, default_value = "dev")]
    profile: String,
}

enum Input {
    File,
    Project(PathBuf),
    Class(Vec<u8>, Box<Value>),
}

/// The variables that replace a program or a library that this command uses, with the kinds of input
/// for which it reads them. A reader of the report has to know that they were set.
const OVERRIDES: [(&str, &[&str]); 5] = [
    ("HC_CHECK", &["cairo file", "scarb project", "contract class"]),
    ("HC_HS", &["cairo file", "scarb project", "contract class"]),
    ("HC_ORACLE", &["cairo file", "scarb project", "contract class"]),
    ("HC_CORELIB", &["cairo file", "scarb project"]),
    ("HC_SCARB", &["scarb project"]),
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

    fn read(path: &Path) -> Result<Self> {
        let meta = path.metadata().with_context(|| format!("opening {}", path.display()))?;
        if meta.is_dir() {
            let manifest = path.join("Scarb.toml");
            if manifest.is_file() {
                return Ok(Self::Project(manifest));
            }
            bail!("{} has no Scarb.toml. Give a .cairo file or a Scarb project", path.display());
        }
        if path.file_name().is_some_and(|name| name == "Scarb.toml") {
            return Ok(Self::Project(path.to_path_buf()));
        }
        match path.extension().and_then(|x| x.to_str()) {
            Some("cairo") => return Ok(Self::File),
            Some("json") => {}
            _ => bail!("expected a .cairo file, a Scarb project or a .contract_class.json file"),
        }
        let bytes = std::fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let class: Value = serde_json::from_slice(&bytes).context("the input is not valid JSON")?;
        if class.get("bytecode").is_some() {
            bail!("this is a compiled class. Give the .contract_class.json file from Scarb");
        }
        if !class["sierra_program"].is_array() || !class["entry_points_by_type"].is_object() {
            if class["funcs"].is_array() && class["statements"].is_array() {
                bail!(
                    "this is a Sierra program without its source. Give the .cairo file, the Scarb \
                     project, or the .contract_class.json file of a contract"
                );
            }
            bail!(
                "this JSON file is not a contract class. Scarb writes a class to a file whose name ends \
                 with .contract_class.json"
            );
        }
        Ok(Self::Class(bytes, Box::new(class)))
    }
}

/// One program.
enum Outcome {
    /// What the compiler refused, and whether the official front end accepts it.
    Refused(String, Box<Refusal>, bool),
    /// The compiled files with the answers of the checks, and what the text of the program leaves out.
    Checked(Box<Unit>, Vec<Check>, Vec<&'static str>),
}

/// Compile and check every program of the input.
///
/// The files of all targets are read before any program except Scarb starts, and compared after the
/// last one has ended. So a program that runs for one target cannot choose the text of another.
fn examine(options: &Options, input: &Input) -> Result<Vec<Outcome>> {
    let name = options.path.display().to_string();
    let front = options.frontend.unwrap_or(Front::Native);
    if let Some(dir) = &options.out {
        // `keep` looks again, but a long run must not end with a directory that it cannot write.
        ensure!(absent(dir)?, "writing {}: destination already exists", dir.display());
    }
    ensure!(
        front == Front::Native || official_claims(&options.require),
        "the official front end allows no claim about the source or the lowered form. Remove \
         --frontend upstream, or --require with that claim"
    );
    let workspace;
    let mut programs = Vec::new();
    match input {
        Input::File => {
            let program = Program::file(&options.path, !options.no_gas, front)?;
            programs.push((name.clone(), Ok(program)));
        }
        Input::Project(manifest) => {
            let (package, profile) = (options.package.clone(), options.profile.clone());
            workspace = Selection::of(manifest.clone(), package, profile).resolve()?;
            let typed = manifest.parent().unwrap_or(Path::new(""));
            for key in workspace.units.keys() {
                let program = Program::target(&workspace, key, !options.no_gas, typed, front);
                let program = match program {
                    Err(Stop::Error(e)) => return Err(e),
                    Err(Stop::Refused(why)) => Err(why),
                    Ok(program) => Ok(program),
                };
                programs.push((key.clone(), program));
            }
        }
        Input::Class(..) if options.no_gas => {
            bail!("a contract class always has a gas counter. Remove --no-gas");
        }
        Input::Class(..) if options.frontend.is_some() => {
            bail!(
                "a contract class is Sierra already, and no front end reads it. Remove --frontend"
            );
        }
        Input::Class(..) => {}
    }
    let checker = Checker::find();
    let mut rows = Vec::new();
    let mut add = |name: &str, program: Option<&Program<'_>>, built: Result<Unit, Stop>| {
        let mut unit = match built {
            Ok(unit) => unit,
            Err(Stop::Refused(mut why)) => {
                let accepts = program.is_some_and(|program| program.explain(&mut why));
                rows.push(Outcome::Refused(name.to_owned(), why, accepts));
                return Ok(());
            }
            Err(Stop::Error(e)) => return Err(e),
        };
        let checks =
            Session { unit: &mut unit, checker: &checker, required: &options.require }.run();
        unit.unchanged()?;
        let notes = program.map(Program::notes).unwrap_or_default();
        rows.push(Outcome::Checked(Box::new(unit), checks, notes));
        Ok(())
    };
    if let Input::Class(bytes, class) = input {
        add(&name, None, unit::class(&options.path, bytes.clone(), class))?;
        let after = std::fs::read(&options.path).context("reading the class again")?;
        ensure!(after == *bytes, "{name} changed during the run");
    }
    let mut compiled = Vec::new();
    for (name, program) in programs {
        match program {
            Ok(program) => {
                add(&name, Some(&program), program.compile())?;
                compiled.push(program);
            }
            Err(why) => add(&name, None, Err(Stop::Refused(why)))?,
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
            Self::NotCertified => 1,
            Self::Error => 2,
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

/// The claims that Sierra from the official front end can have. No check of the source or of our lowered
/// form runs on it, so another claim is a fault of this command.
fn official_claims(claims: &[Claim]) -> bool {
    let sierra = |claim: &Claim| !claim.covers_source() && *claim != Claim::LoweredToSierra;
    claims.iter().all(sierra)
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
            Outcome::Refused(name, why, _) => {
                let text = format!("{name}: refused at {}", why.stage);
                (Verdict::NotCertified, vec![text], Vec::new())
            }
            Outcome::Checked(unit, checks, _) => {
                let (one, mut why) =
                    judge(&unit.name, checks, &options.require, options.reject_external);
                let reached = granted(checks);
                if unit.official && !official_claims(&reached) {
                    why.push(format!(
                        "{}: a claim about the source without its front end",
                        unit.name
                    ));
                    (Verdict::Error, why, reached)
                } else {
                    (one, why, reached)
                }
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

const OFFER: &str = "The front end of hairy-cairo cannot compile this program, but the official Cairo \
                     2.22.0 front end can, with claims from Sierra to CASM and none about the source:";

/// Offer the official front end if it accepts every program that ours refused.
fn suggestion(options: &Options, rows: &[Outcome]) -> Value {
    let mut refused = rows.iter().filter_map(|row| match row {
        Outcome::Refused(_, _, accepts) => Some(*accepts),
        Outcome::Checked(..) => None,
    });
    let some = refused.clone().next().is_some() && refused.all(|accepts| accepts);
    // The next run could not reach another claim.
    if !some || !official_claims(&options.require) {
        return Value::Null;
    }
    json!({"text": OFFER, "command": upstream::command(&["--frontend", "upstream"])})
}

/// The one program of a Cairo file or of a Scarb project, for another command.
fn alone<T>(
    path: &Path,
    gas: bool,
    front: Front,
    run: impl FnOnce(&Program<'_>) -> Result<T, Stop>,
) -> Result<T, Stop> {
    let manifest = match Input::read(path)? {
        Input::File => return run(&Program::file(path, gas, front)?),
        Input::Project(manifest) => manifest,
        Input::Class(..) => return Err(anyhow!("a contract class has no Cairo source").into()),
    };
    let workspace = Selection::of(manifest.clone(), Vec::new(), "dev".into()).resolve()?;
    let [key] = workspace.units.keys().collect::<Vec<_>>()[..] else {
        let names: Vec<&str> = workspace.units.keys().map(String::as_str).collect();
        return Err(anyhow!(
            "{} has {} targets, and this command takes one: {}. Give the directory of a package \
             that has only one target",
            manifest.display(),
            names.len(),
            names.join(", ")
        )
        .into());
    };
    ensure_gas(&workspace, key, gas)?;
    let typed = manifest.parent().unwrap_or(Path::new(""));
    run(&Program::target(&workspace, key, gas, typed, front)?)
}

fn ensure_gas(workspace: &Workspace, key: &str, gas: bool) -> Result<()> {
    let enabled = workspace.units[key]["compiler_config"]["enable_gas"] == true;
    ensure!(
        enabled || !gas,
        "{key} has no gas counter, because its Scarb.toml says enable-gas = false"
    );
    Ok(())
}

/// Compile Cairo source to Sierra with the official front end, for another command.
pub(crate) fn official(path: &Path, gas: bool) -> Result<Vec<u8>, Failure> {
    let result = alone(path, gas, Front::Upstream, |program| match program.official() {
        Err(Stop::Refused(mut why)) => {
            program.explain(&mut why);
            why.reason = format!("the official front end refuses the program: {}", why.reason);
            Err(Stop::Refused(why))
        }
        result => result,
    });
    let (sierra, warnings) = result.map_err(|stop| match stop {
        Stop::Refused(why) => Failure::Other(anyhow!(report::refusal_line(&why))),
        Stop::Error(e) => e.into(),
    })?;
    upstream::print(&warnings);
    Ok(sierra)
}

/// Say more about a program that our front end refused, for another command. `command` is the one that uses
/// the official front end, if there is one.
pub(crate) fn advise(path: &Path, gas: bool, failure: Failure, command: Option<&str>) -> Failure {
    let (unsupported, text) = match &failure {
        Failure::Unsupported(text) => (true, text.clone()),
        Failure::Other(e) => (false, format!("{e:#}")),
    };
    let typed = if path.is_dir() { path } else { path.parent().unwrap_or(Path::new("")) };
    let Stop::Refused(mut why) = front::stop(failure, typed) else {
        return if unsupported {
            Failure::Unsupported(text)
        } else {
            Failure::Other(anyhow!(text))
        };
    };
    let accepts = alone(path, gas, Front::Native, |program| Ok(program.explain(&mut why)));
    let mut lines = vec![report::refusal_line(&why)];
    if let (Ok(true), Some(command)) = (accepts, command) {
        lines.extend([OFFER.to_owned(), format!("  {command}")]);
    }
    let text = lines.join("\n");
    if unsupported { Failure::Unsupported(text) } else { Failure::Other(anyhow!(text)) }
}

/// An error proves nothing, so its report has no claims.
fn render(options: &Options, kind: &str, summary: &Summary, rows: &[Outcome]) -> Value {
    let claims = if summary.verdict == Verdict::Error { &[][..] } else { &summary.claims };
    let units: Vec<Value> = rows
        .iter()
        .map(|row| match row {
            Outcome::Refused(name, why, _) => report::refused(name, why),
            Outcome::Checked(unit, checks, _) => {
                report::unit(unit, checks, summary.verdict != Verdict::Error)
            }
        })
        .collect();
    let front = options.frontend.unwrap_or(Front::Native);
    let source = match kind {
        "contract class" => report::Source::Class,
        _ if front == Front::Upstream => report::Source::Official,
        _ => report::Source::Own,
    };
    // A list of gaps helps only next to a proof.
    let checked: Vec<_> = rows
        .iter()
        .filter_map(|row| match row {
            Outcome::Checked(_, _, notes) => Some(notes),
            Outcome::Refused(..) => None,
        })
        .collect();
    let mut notes: Vec<&str> = Vec::new();
    for note in checked.iter().copied().flatten() {
        if !notes.contains(note) {
            notes.push(note);
        }
    }
    let gaps = if checked.is_empty() { Vec::new() } else { report::gaps(claims, source, &notes) };
    json!({
        "format": report::FORMAT, "hc": env!("CARGO_PKG_VERSION"), "cairo": TARGET.version(),
        "input": {"path": options.path.display().to_string(), "kind": kind, "versions": null},
        "frontend": matches!(kind, "cairo file" | "scarb project").then(|| front.name()),
        "suggestion": suggestion(options, rows),
        "overrides": overrides(kind),
        "result": summary.verdict.name(), "exit_code": summary.verdict.code(),
        "reasons": summary.reasons,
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
        if let Outcome::Checked(unit, ..) = row {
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
    if let Some(path) = &options.report {
        let inputs = if options.path.is_file() { vec![options.path.clone()] } else { Vec::new() };
        let root = options.path.is_dir().then_some(options.path.as_path());
        let files = vec![(path.clone(), format!("{report}\n").into_bytes())];
        crate::output::write(&inputs, files, root).context("writing the report")?;
    }
    Ok(())
}

fn failure(options: &Options, kind: &str, error: &anyhow::Error) -> Value {
    let (verdict, reasons) = (Verdict::Error, vec![format!("{error:#}")]);
    render(options, kind, &Summary { verdict, reasons, claims: Vec::new() }, &[])
}

pub(crate) fn run(options: &Options) -> ExitCode {
    crate::process::set_limit(Duration::from_secs(options.timeout));
    let input = Input::read(&options.path);
    let kind = input.as_ref().map_or("unknown", Input::kind);
    let versions = input.as_ref().map_or(Value::Null, Input::versions);
    let rows = input.and_then(|input| examine(options, &input));
    let mut report = match &rows {
        Ok(rows) => render(options, kind, &summarize(options, rows), rows),
        Err(e) => failure(options, kind, e),
    };
    report["input"]["versions"] = versions.clone();
    if let Err(e) = publish(options, &report, rows.as_deref().unwrap_or_default()) {
        report = failure(options, kind, &e);
        report["input"]["versions"] = versions;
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
