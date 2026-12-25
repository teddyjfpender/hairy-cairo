//! Compile the input into private files that the checks can read.
//!
//! A program that the compiler refuses gives a `Refusal`. Every other failure is an error.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::{CairoTarget, sha256_hex};
use hc_sierra::SierraProgram;
use num_bigint::BigUint;
use serde_json::{Value, json};

use super::place::{File, Map, Place, declaration, position};
use super::premises::Premises;
use super::tree;
use crate::class::{Decoded, abi, decode, points, position as place_of};
use crate::names::{false_name, from_debug, interface, normal};
use crate::process::tool;
use crate::project::{Snapshot, Workspace};
use crate::run::Compiled;
use crate::scratch::Scratch;
use crate::{Failure, FrontInput, Frontend, NEWEST, Reading, Rejected, canonical, lir, oracle};

/// The stage of the front end in a report.
const FRONT: &str = "Cairo to Sierra";
pub(super) const TARGET: CairoTarget = CairoTarget::V2_22_0;
pub(super) const SOURCE: &str = "program.cairo";
pub(super) const SIERRA: &str = "sierra.json";
pub(super) const CASM: &str = "casm.json";
pub(super) const CERT: &str = "cert.json";
pub(super) const GAS: &str = "gas.json";
pub(super) const COSTS: &str = "costs.json";
pub(super) const LIR: &str = "lir.json";
pub(super) const LIR_CERT: &str = "lir-cert.json";
pub(super) const CLASS: &str = "input.contract_class.json";
pub(super) const ENTRIES: &str = "class-entries.json";

/// Why a program was not compiled.
#[derive(Debug)]
pub(super) struct Refusal {
    pub(super) stage: &'static str,
    pub(super) reason: String,
    pub(super) place: Option<Place>,
    pub(super) help: Option<Cow<'static, str>>,
    /// The edition in which the front end read the source.
    pub(super) edition: Option<String>,
}

impl Refusal {
    /// Whether the front end does not know a part of Cairo. This says nothing about the program.
    pub(super) fn unsupported(&self) -> bool {
        ["FE-SEM-0: ", "FE-LOW-0: "].iter().any(|code| {
            self.reason.strip_prefix(code).is_some_and(|text| !text.starts_with(NOTHING))
        })
    }
}

/// The end of an advice that needs the command for the official compiler.
const DECIDES: &str = "The official compiler decides:";

/// What the front end says about a program without a function to start from.
const NOTHING: &str = "no non-generic free function";

/// What the front end says about a program that it accepts.
pub(super) struct Warning {
    pub(super) text: String,
    pub(super) place: Option<Place>,
}

pub(super) enum Stop {
    Refused(Box<Refusal>),
    Error(anyhow::Error),
}

impl From<anyhow::Error> for Stop {
    fn from(e: anyhow::Error) -> Self {
        Self::Error(e)
    }
}

/// An entry point of a contract class.
pub(super) struct Entry {
    pub(super) kind: &'static str,
    pub(super) selector: String,
    /// The selector as a number.
    pub(super) number: BigUint,
    /// A name whose hash is the selector.
    pub(super) name: Option<String>,
    /// A name that the class gives the function, although its hash is another selector.
    pub(super) false_name: Option<String>,
    /// The Sierra function, by its position in the program.
    pub(super) function: usize,
    /// Where its CASM starts.
    pub(super) offset: u64,
}

pub(super) struct Unit {
    pub(super) name: String,
    pub(super) metered: bool,
    /// The edition of the Cairo source. A class does not name one.
    pub(super) edition: Option<String>,
    pub(super) warnings: Vec<Warning>,
    work: Scratch,
    files: BTreeMap<&'static str, Vec<u8>>,
    /// Digests of the user's source files. `hc` finds them, not the front end.
    pub(super) sources: BTreeMap<String, String>,
    pub(super) program: SierraProgram,
    pub(super) budgets: Option<BTreeMap<usize, i64>>,
    pub(super) map: Map,
    pub(super) entries: Vec<Entry>,
    /// The first word of each function in the CASM.
    pub(super) starts: Vec<usize>,
    /// For a contract class, the hashes of the compiled class that has this CASM.
    pub(super) compiled: Value,
    /// The places of the premises, after the complete check accepted the program.
    pub(super) premises: Option<Premises>,
}

impl Unit {
    /// The files with a Starknet contract. `hc` compiles their functions as an ordinary program.
    pub(super) fn contracts(&self) -> impl Iterator<Item = &str> {
        let contract = |line: &str| line.trim_start().starts_with("#[starknet::contract]");
        let files = self.map.files.iter().filter(move |file| file.text.lines().any(contract));
        files.map(|file| file.name.as_str())
    }

    /// What a runner needs.
    pub(super) fn code(self) -> Result<Compiled> {
        let bytes = |name| self.bytes(name).map(<[u8]>::to_vec).context("a file is missing");
        let (sierra, casm) = (bytes(SIERRA)?, bytes(CASM)?);
        Ok(Compiled { name: self.name, metered: self.metered, sierra, casm })
    }

    pub(super) fn path(&self, name: &str) -> PathBuf {
        self.work.path(name)
    }

    pub(super) fn work(&self) -> &Scratch {
        &self.work
    }

    pub(super) fn bytes(&self, name: &str) -> Option<&[u8]> {
        self.files.get(name).map(Vec::as_slice)
    }

    pub(super) fn digest(&self, name: &str) -> Value {
        self.bytes(name).map_or(Value::Null, |bytes| json!(sha256_hex(bytes)))
    }

    /// A program that is compiled with gas has no gas counter if nothing in it can run out of gas.
    pub(super) fn counter(&self) -> bool {
        self.program.types.iter().any(|t| t.long.generic == "GasBuiltin")
    }

    pub(super) fn files(&self) -> &BTreeMap<&'static str, Vec<u8>> {
        &self.files
    }

    pub(super) fn put(&mut self, name: &'static str, bytes: Vec<u8>) -> Result<()> {
        fs::write(self.path(name), &bytes)?;
        self.files.insert(name, bytes);
        Ok(())
    }

    /// The checkers read these files. A change under their hands makes every answer useless.
    pub(super) fn unchanged(&self) -> Result<()> {
        for (name, bytes) in &self.files {
            ensure!(fs::read(self.path(name))? == *bytes, "{name} changed during the checks");
        }
        Ok(())
    }

    /// Ask the oracle for the gas costs of this Sierra. An unmetered program needs them only
    /// for a check that asks for a cost table anyway.
    pub(super) fn costs(&mut self) -> Result<()> {
        if self.files.contains_key(COSTS) {
            return Ok(());
        }
        let mut command = Command::new(oracle());
        command.arg("gas-costs").arg(self.path(SIERRA)).arg("-o").arg(self.path(COSTS));
        if let Some(budgets) = &self.budgets {
            let file = self.path("budgets.json");
            fs::write(&file, serde_json::to_vec(budgets)?)?;
            command.arg("--entry-costs").arg(file);
        }
        tool(&mut command, "hc-oracle (set HC_ORACLE)")?;
        let bytes = fs::read(self.path(COSTS)).context("hc-oracle wrote no gas costs")?;
        let table: Value = serde_json::from_slice(&bytes).context("invalid gas costs")?;
        ensure!(
            table["upstream"] == TARGET.upstream() && table["sierra_sha256"] == self.digest(SIERRA),
            "the gas costs from hc-oracle belong to another program or Cairo version"
        );
        self.files.insert(COSTS, bytes);
        Ok(())
    }

    /// Give each entry point the offset that its function has in the CASM, and stage the tables of both
    /// classes for the checker. It has no model of a message from L1.
    fn tables(&mut self) -> Result<()> {
        let cert: Value = serde_json::from_slice(self.bytes(CERT).context("missing certificate")?)?;
        for entry in &mut self.entries {
            let start = cert["functions"][entry.function]["entry_pc"].as_u64();
            entry.offset = start.context("the certificate gives an entry point no offset")?;
        }
        let rows = |kind: &str| {
            let rows = self.entries.iter().filter(|e| e.kind == kind);
            rows.map(|e| json!([e.number.to_string(), e.function, e.offset])).collect::<Vec<_>>()
        };
        let tables = json!({"external": rows("external"), "constructor": rows("constructor")});
        self.put(ENTRIES, canonical(&tables)?)
    }

    /// Compile Sierra to CASM and stage every file.
    fn finish(mut self) -> Result<Self, Stop> {
        let sierra = self.bytes(SIERRA).context("missing Sierra")?;
        let compiled = crate::lower(&self.program, self.metered, self.budgets.as_ref()).map_err(
            |e| match e {
                Failure::Unsupported(reason) => Stop::Refused(Box::new(Refusal {
                    stage: "Sierra to CASM",
                    reason,
                    place: None,
                    edition: None,
                    help: Some(
                        "The compiler does not support an operation in this program.".into(),
                    ),
                })),
                Failure::Other(e) => Stop::Error(e.context("compiling Sierra to CASM")),
            },
        )?;
        let artifact = hc_compile::certificate::casm_artifact(&compiled, "hc 0.0.0")
            .map_err(|e| anyhow::anyhow!("{e}"))?;
        let claims = hc_compile::certificate::Claims::Registry;
        let cert = hc_compile::certificate::v1_for(TARGET, &self.program, &compiled, claims)
            .map_err(|e| anyhow::anyhow!("{e}"))?;
        let gas = hc_compile::certificate::gas_meta_for(TARGET, &self.program, &compiled, sierra);
        let start = |f: &hc_sierra::Function| compiled.statements.get(f.entry).map(|s| s.start);
        let starts: Option<_> = self.program.functions.iter().map(start).collect();
        self.starts = starts.context("a function has no code")?;
        let mut casm = serde_json::to_vec(&artifact).context("encoding CASM")?;
        casm.push(b'\n');
        self.put(CASM, casm)?;
        self.put(CERT, canonical(&cert)?)?;
        if self.metered {
            self.put(GAS, canonical(&gas)?)?;
            self.costs().map_err(|e| {
                e.context("no gas costs. Install hc-oracle, or use --no-gas to compile without a gas counter")
            })?;
        }
        Ok(self)
    }
}

/// Show a path the way the user would type it. `typed` is the directory of the input.
pub(super) fn display(path: &Path, typed: &Path) -> String {
    let full = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
    let near = if typed.as_os_str().is_empty() { Path::new(".") } else { typed };
    let rest = near.canonicalize().ok().and_then(|dir| full.strip_prefix(dir).ok());
    rest.map_or_else(|| full.clone(), |rest| typed.join(rest)).display().to_string()
}

/// A message without a place of its own gives bytes, but not the file. `file` is only the input.
/// Use it if it is the whole program. Otherwise the text must start with the name of a function,
/// and the file that holds its module must declare that function before the bytes.
fn outer(file: &Path, text: &str, start: usize, typed: &Path) -> Option<Place> {
    let cairo = file.extension().is_some_and(|x| x == "cairo");
    let main = if cairo { file.to_path_buf() } else { file.parent()?.join("src/lib.cairo") };
    let source = fs::read_to_string(&main).ok()?;
    let modules = source.lines().any(|line| line.contains("mod ") && line.contains(';'));
    let at = |path: &Path, source: &str, function: Option<&str>| {
        let (line, column) = position(source, start)?;
        let function = function.map(str::to_owned);
        Some(Place { file: Some(display(path, typed)), line, column, function, inside: None })
    };
    // The line `mod NAME;` with a missing file.
    let line = source.get(start..).and_then(|rest| rest.split_once(';')).map_or("", |x| x.0);
    let missing =
        line.rsplit_once("mod ").is_some_and(|(_, name)| text.contains(&format!("/{name}.cairo")));
    if cairo && (!modules || missing) {
        return at(&main, &source, None);
    }
    let function = text.split_once(": ")?.0;
    let names: Vec<&str> = function.split("::").skip(if cairo { 2 } else { 1 }).collect();
    let mut path = main.with_file_name("");
    let mut found = main.clone();
    for name in names.iter().take(names.len().checked_sub(1)?) {
        path.push(name);
        if path.with_extension("cairo").is_file() {
            found = path.with_extension("cairo");
        }
    }
    let source = fs::read_to_string(&found).ok()?;
    let declared = declaration(&source, function).is_some_and(|n| n <= start);
    declared.then(|| at(&found, &source, Some(function))).flatten()
}

/// Read `FILE: CODE (bytes S-E): FILE:LINE:COLUMN: TEXT`. The inner place can be absent.
fn message<'a>(message: &'a str, typed: &Path) -> Option<(&'a str, &'a str, Option<Place>)> {
    let (head, rest) = message.split_once(" (bytes ")?;
    let (file, code) = head.rsplit_once(": ")?;
    let (span, text) = rest.split_once("): ")?;
    let (start, stop) = span.split_once('-')?;
    let (start, stop) = (start.parse::<usize>().ok()?, stop.parse::<usize>().ok()?);
    if code == "FE-SYN-6" && start == stop {
        // A file is missing that no line of the program asked for. This is the installation.
        return None;
    }
    let inner = text.split_once(": ").and_then(|(at, text)| {
        let mut parts = at.rsplitn(3, ':');
        let (column, line) = (parts.next()?.parse().ok()?, parts.next()?.parse().ok()?);
        Some((display(Path::new(parts.next()?), typed), line, column, text))
    });
    let (place, text) = if let Some((file, line, column, text)) = inner {
        (Some(Place { file: Some(file), line, column, ..Place::default() }), text)
    } else {
        // An empty span means that the message has no place.
        let place = (start < stop).then(|| outer(Path::new(file), text, start, typed)).flatten();
        (place, text)
    };
    Some((code, text, place))
}

/// Read a refusal, and say what the user can do.
fn diagnostic(output: &str, typed: &Path) -> Option<Refusal> {
    let (code, text, place) = message(output, typed)?;
    let help = if text.starts_with(NOTHING) {
        "There is nothing to compile. The compiler starts from functions without generic \
         parameters, and compiles a generic function only where such a function calls it. Add a \
         function that calls your code with concrete types."
    } else if text.ends_with("--allow-warnings)") {
        "This is only a warning, but Scarb.toml has allow-warnings = false."
    } else if matches!(code, "FE-SEM-0" | "FE-LOW-0") {
        "The front end of hc does not support this part of Cairo yet. Your program can still be \
         right, and the official compiler may accept it."
    } else {
        "Look at this place first. If it is right, the fault can also be in the front end of hc, \
         which does not know all of Cairo. The official compiler decides:"
    };
    let reason = format!("{code}: {text}");
    Some(Refusal { stage: FRONT, reason, place, help: Some(help.into()), edition: None })
}

/// Separate a refusal of the program from a failure of the tool.
fn front(failure: Failure, typed: &Path) -> Stop {
    let (message, e) = match failure {
        Failure::Unsupported(message) => (Some(message.clone()), anyhow::anyhow!(message)),
        Failure::Other(e) => {
            let rejected = e.downcast_ref::<Rejected>().filter(|r| r.status.code() == Some(1));
            (rejected.map(|r| r.message.clone()), e)
        }
    };
    // An exit code alone is no refusal. The front end must say what is wrong with the program.
    match message.and_then(|message| diagnostic(&message, typed)) {
        Some(why) => Stop::Refused(Box::new(why)),
        None => {
            Stop::Error(e.context("the front end hc-hs gave no usable answer about the program"))
        }
    }
}

/// A warning in the same form. One of another form is shown as it is.
fn warning(line: &str, typed: &Path) -> Warning {
    let line = line.trim_start_matches("warning: ");
    let read = message(line, typed);
    let (text, place) = read.map_or((line, None), |(_, text, place)| (text, place));
    Warning { text: text.to_owned(), place }
}

/// What the front end made, in bytes, with the list of the files that it claims to have read.
struct Lowered {
    work: Scratch,
    sierra: Vec<u8>,
    lir: Vec<u8>,
    cert: Vec<u8>,
    sources: Vec<PathBuf>,
    warnings: Vec<Warning>,
}

impl Lowered {
    fn unit(self, input: &Program<'_>) -> Result<Unit, Stop> {
        let files: Vec<File> = input.files.iter().map(|(_, file)| file.clone()).collect();
        let program = hc_sierra::parse_json(&self.sierra).context("invalid Sierra from hc-hs")?;
        let lowered = (
            serde_json::from_slice(&self.lir).context("invalid lowered form from hc-hs")?,
            serde_json::from_slice(&self.cert).context("invalid lowered certificate from hc-hs")?,
        );
        let sources =
            files.iter().map(|f| (f.name.clone(), sha256_hex(f.text.as_bytes()))).collect();
        let only = <[File; 1]>::try_from(files);
        let source = only.as_ref().ok().map(|[file]| file.text.clone().into_bytes());
        let files = only.map_or_else(|files| files, Vec::from);
        let mut unit = Unit {
            name: input.name.clone(),
            metered: input.metered,
            edition: Some(input.edition.clone()),
            warnings: self.warnings,
            work: self.work,
            files: BTreeMap::new(),
            sources,
            program,
            budgets: None,
            map: Map { files, lowered: Some(lowered) },
            entries: Vec::new(),
            starts: Vec::new(),
            compiled: Value::Null,
            premises: None,
        };
        // The source checks read one file. A program with more files or crates does not reach them.
        // The text of that file is what `hc` read, whatever the front end compiled.
        if let Some(source) = source {
            unit.put(SOURCE, source)?;
        }
        unit.put(SIERRA, self.sierra)?;
        unit.put(LIR, self.lir)?;
        unit.put(LIR_CERT, self.cert)?;
        unit.finish()
    }
}

fn lowered(
    typed: &Path,
    run: impl FnOnce(&lir::Capture<'_>) -> Result<FrontInput, Failure>,
) -> Result<Lowered, Stop> {
    let work = Scratch::new(&std::env::temp_dir())?;
    let (output, witness) = (work.path("front.lir.json"), work.path("front.cert.json"));
    let capture = lir::Capture::new(&output, &witness)?;
    let FrontInput { bytes, sources, warnings } = run(&capture).map_err(|e| front(e, typed))?;
    let (lir, cert) = capture.read()?;
    // The first path is the input. `hc` puts it there, so it says nothing about the front end.
    let sources = sources.into_iter().skip(1).collect();
    let warnings = warnings.iter().map(|line| warning(line, typed)).collect();
    Ok(Lowered { work, sierra: bytes, lir, cert, sources, warnings })
}

/// The first file of each crate with the name of the crate. The crate to compile comes first.
type Crates = [(String, PathBuf)];

/// Compare the list of the front end with the files that `hc` found from the text of the program.
fn agree(
    sources: &[PathBuf],
    crates: &Crates,
    files: &[(PathBuf, File)],
    typed: &Path,
) -> Result<(), Stop> {
    let mut read = Vec::new();
    // The list also has the metadata of the project, which is a private file.
    for source in sources.iter().filter(|path| path.extension().is_some_and(|x| x == "cairo")) {
        read.push(source.canonicalize().with_context(|| format!("opening {}", source.display()))?);
    }
    let wrong = |path: &Path, why: &str| {
        let path = display(path, typed);
        let list = "the list of files from the front end hc-hs does not fit the program";
        Stop::Error(anyhow::anyhow!("{list}: {path} {why}"))
    };
    let main = &crates.first().context("the program has no crate")?.1;
    if !read.contains(main) {
        return Err(wrong(main, "is the first file, and the list lacks it"));
    }
    for path in read {
        if files.iter().all(|(file, _)| *file != path) {
            if crate::corelib(&path) {
                continue;
            }
            return Err(wrong(&path, "is in the list, but no `mod` line leads to it"));
        }
        let inside = |main: &Path| main.parent().is_some_and(|dir| path.starts_with(dir));
        if !crates.iter().any(|(_, main)| inside(main)) {
            return Err(Stop::Refused(Box::new(Refusal {
                stage: FRONT,
                reason: format!(
                    "the program reads {}, which is outside its directory",
                    display(&path, typed)
                ),
                place: None,
                edition: None,
                help: Some(
                    "A symbolic link or a `path` attribute leads to that file. Put the file itself \
                     into the directory of the program."
                        .into(),
                ),
            })));
        }
    }
    Ok(())
}

/// A program in Cairo. `hc` reads all its files before it starts any program except Scarb, so nothing
/// that `hc` starts later can choose the text that the report names.
pub(super) struct Program<'a> {
    name: String,
    metered: bool,
    edition: String,
    typed: &'a Path,
    crates: Vec<(String, PathBuf)>,
    files: Vec<(PathBuf, File)>,
    origin: Origin<'a>,
}

enum Origin<'a> {
    File(&'a Path),
    /// A target of a workspace, with the digests of its files and its dependencies.
    Target(&'a Workspace, &'a Value, Box<(Snapshot, Value)>),
}

fn load(crates: &Crates, typed: &Path) -> Result<Vec<(PathBuf, File)>> {
    let mut files = Vec::new();
    for (krate, main) in crates {
        files.extend(tree::read(krate, main, typed)?);
    }
    Ok(files)
}

impl<'a> Program<'a> {
    /// Read one Cairo file with the modules that it declares.
    pub(super) fn file(path: &'a Path, metered: bool, edition: &str) -> Result<Self> {
        let main = path.canonicalize().with_context(|| format!("opening {}", path.display()))?;
        let typed = path.parent().unwrap_or(Path::new(""));
        let stem = main.file_stem().context("missing file name")?.to_string_lossy();
        let dir = main.parent().and_then(Path::file_name).map(|name| name.to_string_lossy());
        let krate = match dir {
            // The crate of a file lib.cairo has the name of the directory.
            Some(dir) if stem == "lib" => dir.into_owned(),
            _ => format!("{stem}::{stem}"),
        };
        let crates = vec![(krate, main)];
        let files = load(&crates, typed)?;
        let (name, origin) = (path.display().to_string(), Origin::File(path));
        Ok(Self { name, metered, edition: edition.to_owned(), typed, crates, files, origin })
    }

    /// Read one target of a Scarb workspace.
    pub(super) fn target(
        workspace: &'a Workspace,
        key: &str,
        gas: bool,
        typed: &'a Path,
    ) -> Result<Self, Stop> {
        let scarb = &workspace.units[key];
        let help = if scarb["target"]["kind"] == crate::project::EXECUTABLE {
            "If the program is one file, you can also give that .cairo file to this command."
        } else {
            "This command compiles library targets without plugins. For a Starknet contract, build \
             it with Scarb and give the .contract_class.json file to this command."
        };
        crate::project::supported(key, scarb).map_err(|e| match e {
            Failure::Unsupported(reason) => Stop::Refused(Box::new(Refusal {
                stage: "Scarb project",
                reason,
                place: None,
                help: Some(help.into()),
                edition: None,
            })),
            Failure::Other(e) => Stop::Error(e),
        })?;
        let enabled = scarb["compiler_config"]["enable_gas"].as_bool();
        let metered = enabled.context("missing Scarb enable_gas")? && gas;
        let origin = Origin::Target(workspace, scarb, Box::new(workspace.snapshot(scarb)?));
        let crates = workspace.crates(scarb)?;
        let files = load(&crates, typed)?;
        let edition = workspace.edition(scarb)?;
        Ok(Self { name: key.to_owned(), metered, edition, typed, crates, files, origin })
    }

    /// Read everything again. A difference makes the whole run useless, whoever made it.
    pub(super) fn unchanged(&self) -> Result<()> {
        let same = load(&self.crates, self.typed)? == self.files
            && match &self.origin {
                // A link could now lead to another file.
                Origin::File(path) => path.canonicalize()? == self.crates[0].1,
                Origin::Target(workspace, scarb, before) => {
                    workspace.crates(scarb)? == self.crates
                        && workspace.snapshot(scarb)? == **before
                }
            };
        ensure!(same, "the source of {} changed during the run", self.name);
        Ok(())
    }

    /// Say in which edition the program was refused, and how to ask the official compiler with the same one.
    fn explain(&self, mut why: Refusal) -> Refusal {
        let edition = &self.edition;
        let asks = why.help.as_ref().is_some_and(|help| help.ends_with(DECIDES));
        let mut more = String::new();
        match self.origin {
            Origin::File(path) => {
                if asks {
                    let (file, out) = (path.display(), path.with_extension("sierra.json"));
                    let out = out.file_name().unwrap_or_default().to_string_lossy();
                    more = format!(" hc-oracle compile {file} --edition {edition} -o {out}");
                }
                // Since 2025_12 a member behind a snapshot has another type, so correct code of one side is
                // refused on the other.
                let other = if *edition == NEWEST { "2024_07" } else { NEWEST };
                let reading =
                    Reading { edition: Some(other), ..Reading::lenient(self.metered, TARGET) };
                if crate::frontend_bytes(path, Frontend::Native, &reading, None).is_ok() {
                    why.help = None;
                    more = format!(
                        "This file compiles in edition {other}. This run read it with edition \
                         {edition}. Give the edition of your Scarb.toml, for example --edition {other}."
                    );
                }
            }
            Origin::Target(..) if asks => more.push_str(" run scarb build in the project."),
            Origin::Target(..) => {}
        }
        why.help = Some((why.help.unwrap_or_default().into_owned() + &more).into());
        why.edition = Some(edition.clone());
        why
    }

    pub(super) fn compile(&self) -> Result<Unit, Stop> {
        self.compiled().map_err(|stop| match stop {
            Stop::Refused(why) if why.stage == FRONT => Stop::Refused(Box::new(self.explain(*why))),
            other => other,
        })
    }

    fn compiled(&self) -> Result<Unit, Stop> {
        let result = lowered(self.typed, |capture| match self.origin {
            Origin::File(path) => {
                let edition = Some(self.edition.as_str());
                let reading = Reading { edition, ..Reading::lenient(self.metered, TARGET) };
                crate::frontend_bytes(path, Frontend::Native, &reading, Some(capture))
            }
            Origin::Target(workspace, scarb, _) => {
                workspace.front(scarb, self.metered, Some(capture)).map(|(input, _)| input)
            }
        })?;
        agree(&result.sources, &self.crates, &self.files, self.typed)?;
        // `examine` compares once more after the last program. This one stops a bad run early.
        self.unchanged()?;
        result.unit(self)
    }
}

/// Compile the Sierra of a contract class. The Cairo source is not part of a class.
pub(super) fn class(path: &Path, bytes: Vec<u8>, class: &Value) -> Result<Unit, Stop> {
    let work = Scratch::new(&std::env::temp_dir())?;
    let (input, out) = (work.path(CLASS), work.path("class"));
    fs::write(&input, &bytes).context("staging the class")?;
    let Decoded { sierra, program, prices, .. } = decode(class, &input, &out)?;
    let mut unit = Unit {
        name: path.display().to_string(),
        metered: true,
        edition: None,
        warnings: Vec::new(),
        work,
        files: BTreeMap::new(),
        sources: BTreeMap::new(),
        program,
        budgets: Some(prices),
        map: Map { files: Vec::new(), lowered: None },
        entries: entries(class)?,
        starts: Vec::new(),
        compiled: Value::Null,
        premises: None,
    };
    unit.put(CLASS, bytes)?;
    unit.put(SIERRA, serde_json::to_vec(&sierra).context("encoding Sierra")?)?;
    let mut unit = unit.finish()?;
    unit.tables()?;
    Ok(unit)
}

fn entries(class: &Value) -> Result<Vec<Entry>> {
    let labels = class["sierra_program_debug_info"]["user_func_names"].as_array();
    let label = |index: usize| {
        labels?.iter().find(|row| row[0].as_u64() == u64::try_from(index).ok())?[1].as_str()
    };
    let names = interface(&abi(class));
    let entry = |(kind, point): (&'static str, &Value)| {
        let selector = point["selector"].as_str().context("missing selector")?.to_owned();
        let digits = selector.strip_prefix("0x").context("a selector does not start with 0x")?;
        let number = BigUint::parse_bytes(digits.as_bytes(), 16).context("a wrong selector")?;
        let function = place_of(point)?;
        let known = names.get(&normal(&selector)).cloned();
        let name = known.or_else(|| from_debug(label(function)?, &selector));
        let false_name = label(function).and_then(|label| false_name(label, &selector));
        Ok(Entry { kind, selector, number, name, false_name, function, offset: 0 })
    };
    points(class)?.into_iter().map(entry).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn read_front_end_messages() {
        let message = "a.cairo: FE-SEM-1 (bytes 36-45): /x/type.cairo:2:18: expected a, found b: c";
        let refusal = diagnostic(message, Path::new("")).expect("a diagnostic");
        assert_eq!(refusal.reason, "FE-SEM-1: expected a, found b: c");
        let place = refusal.place.expect("a place");
        assert_eq!(
            (place.file.as_deref(), place.line, place.column),
            (Some("/x/type.cairo"), 2, 18)
        );
        let refusal =
            diagnostic("e.cairo: FE-SEM-0 (bytes 0-0): no function", Path::new("")).expect("one");
        assert_eq!((refusal.reason.as_str(), refusal.place), ("FE-SEM-0: no function", None));
        assert!(diagnostic("hc-hs: internal error", Path::new("")).is_none());
    }
}
