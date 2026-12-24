//! Compile the input into private files that the checks can read.
//!
//! A program that the compiler refuses gives a `Refusal`. Every other failure is an error.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::{CairoTarget, sha256_hex};
use hc_sierra::SierraProgram;
use serde_json::{Value, json};

use super::place::{File, Map, Place, declaration, position};
use crate::project::Workspace;
use crate::scratch::Scratch;
use crate::{Failure, FrontInput, Frontend, Rejected, canonical, lir, oracle, process};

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

/// Why a program was not compiled.
#[derive(Debug)]
pub(super) struct Refusal {
    pub(super) stage: &'static str,
    pub(super) reason: String,
    pub(super) place: Option<Place>,
    pub(super) help: Option<&'static str>,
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

/// An entry point of a contract class. The name is debug information, and nothing checks it.
pub(super) struct Entry {
    pub(super) kind: &'static str,
    pub(super) selector: String,
    pub(super) name: Option<String>,
}

pub(super) struct Unit {
    pub(super) name: String,
    pub(super) metered: bool,
    work: Scratch,
    files: BTreeMap<&'static str, Vec<u8>>,
    /// Digests of the user's source files.
    pub(super) sources: BTreeMap<String, String>,
    pub(super) program: SierraProgram,
    pub(super) budgets: Option<BTreeMap<usize, i64>>,
    pub(super) map: Map,
    pub(super) entries: Vec<Entry>,
}

impl Unit {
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

    /// Compile Sierra to CASM and stage every file.
    fn finish(mut self) -> Result<Self, Stop> {
        let sierra = self.bytes(SIERRA).context("missing Sierra")?;
        let compiled = crate::lower(&self.program, self.metered, self.budgets.as_ref()).map_err(
            |e| match e {
                Failure::Unsupported(reason) => Stop::Refused(Box::new(Refusal {
                    stage: "Sierra to CASM",
                    reason,
                    place: None,
                    help: Some("The compiler does not support an operation in this program."),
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

/// Run a program of the toolchain that has no good reason to refuse.
fn tool(command: &mut Command, name: &str) -> Result<()> {
    let output = process::output(command).with_context(|| format!("cannot run {name}"))?;
    ensure!(
        output.status.success(),
        "{name} failed ({}): {}",
        output.status,
        String::from_utf8_lossy(&output.stderr).trim()
    );
    Ok(())
}

/// Show a path the way the user would type it. `typed` is the directory of the input.
fn display(path: &Path, typed: &Path) -> String {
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
fn diagnostic(message: &str, stage: &'static str, typed: &Path) -> Option<Refusal> {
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
    let help = if text.starts_with("no non-generic free function") {
        "There is nothing to compile. The compiler starts from functions without generic \
         parameters, and compiles a generic function only where such a function calls it. Add a \
         function that calls your code with concrete types."
    } else if matches!(code, "FE-SEM-0" | "FE-LOW-0") {
        "This compiler does not support this part of Cairo yet. The official compiler may accept \
         the program."
    } else {
        "Correct the program at this place. If the official compiler accepts it, the fault is in \
         this compiler."
    };
    Some(Refusal { stage, reason: format!("{code}: {text}"), place, help: Some(help) })
}

/// Separate a refusal of the program from a failure of the tool.
fn front(failure: Failure, typed: &Path) -> Stop {
    const STAGE: &str = "Cairo to Sierra";
    let (message, e) = match failure {
        Failure::Unsupported(message) => (Some(message.clone()), anyhow::anyhow!(message)),
        Failure::Other(e) => {
            let rejected = e.downcast_ref::<Rejected>().filter(|r| r.status.code() == Some(1));
            (rejected.map(|r| r.message.clone()), e)
        }
    };
    // An exit code alone is no refusal. The front end must say what is wrong with the program.
    match message.and_then(|message| diagnostic(&message, STAGE, typed)) {
        Some(why) => Stop::Refused(Box::new(why)),
        None => Stop::Error(e.context("the front end hc-hs gave no answer about the program")),
    }
}

/// What the front end made, in bytes, with the list of the files that it read.
struct Lowered {
    work: Scratch,
    sierra: Vec<u8>,
    lir: Vec<u8>,
    cert: Vec<u8>,
    sources: Vec<PathBuf>,
}

impl Lowered {
    fn unit(self, name: String, metered: bool, files: Vec<File>) -> Result<Unit, Stop> {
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
            name,
            metered,
            work: self.work,
            files: BTreeMap::new(),
            sources,
            program,
            budgets: None,
            map: Map { files, lowered: Some(lowered) },
            entries: Vec::new(),
        };
        // The source checks read one file. A program with more files does not reach them.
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
    let FrontInput { bytes, sources } = run(&capture).map_err(|e| front(e, typed))?;
    let (lir, cert) = capture.read()?;
    Ok(Lowered { work, sierra: bytes, lir, cert, sources })
}

/// The Cairo files that the front end read, without the core library.
fn read_by_user(sources: &[PathBuf]) -> Result<BTreeSet<PathBuf>> {
    let mut files = BTreeSet::new();
    // The list also has the metadata of the project, which is a private file.
    for source in sources.iter().filter(|path| path.extension().is_some_and(|x| x == "cairo")) {
        let path = source.canonicalize()?;
        if !path.ancestors().any(|dir| dir.ends_with("corelib/src")) {
            files.insert(path);
        }
    }
    Ok(files)
}

/// The report lists the files of the user. A file that a symbolic link brings in from another
/// directory would be missing there, so such a program is refused.
fn complete(sources: &[PathBuf], listed: &BTreeSet<PathBuf>, typed: &Path) -> Result<(), Stop> {
    let read = read_by_user(sources)?;
    let Some(path) = read.difference(listed).next() else { return Ok(()) };
    Err(Stop::Refused(Box::new(Refusal {
        stage: "Cairo to Sierra",
        reason: format!(
            "the program reads {}, which is outside its directory",
            display(path, typed)
        ),
        place: None,
        help: Some(
            "A symbolic link leads to that file. Put the file itself into the directory of the \
             program.",
        ),
    })))
}

/// The files of the user: the ones next to or below the given directory. The library is apart.
fn own(sources: &[PathBuf], root: &Path) -> Result<BTreeSet<PathBuf>> {
    let mut files = read_by_user(sources)?;
    files.retain(|path| path.starts_with(root));
    Ok(files)
}

/// The module that a file holds, below the crate whose first file is `main`.
fn module(krate: &str, main: &Path, path: &Path) -> String {
    let rest = main.parent().and_then(|dir| path.strip_prefix(dir).ok());
    let parts = rest.map(|rest| rest.with_extension("")).unwrap_or_default();
    let mut name = krate.to_owned();
    if path != main {
        for part in &parts {
            name += "::";
            name += &part.to_string_lossy();
        }
    }
    name
}

fn read(path: &Path, typed: &Path, module: String) -> Result<File> {
    let text = fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    Ok(File { name: display(path, typed), module, text })
}

/// Compile one Cairo file. The bytes on disk must be the same before and after, for every file
/// that the front end read.
pub(super) fn file(path: &Path, metered: bool) -> Result<Unit, Stop> {
    let main = path.canonicalize().with_context(|| format!("opening {}", path.display()))?;
    let root = main.parent().context("missing directory")?;
    let typed = path.parent().unwrap_or(Path::new(""));
    let stem = main.file_stem().context("missing file name")?.to_string_lossy().into_owned();
    let krate = format!("{stem}::{stem}");
    let compile = || {
        lowered(typed, |capture| {
            crate::frontend_bytes(path, Frontend::Native, metered, TARGET, Some(capture))
        })
    };
    let load = |paths: &BTreeSet<PathBuf>| -> Result<Vec<File>> {
        paths.iter().map(|path| read(path, typed, module(&krate, &main, path))).collect()
    };
    let texts = |files: &[File]| files.iter().map(|f| f.text.clone()).collect::<Vec<_>>();
    let mut files = load(&BTreeSet::from([main.clone()]))?;
    let mut result = compile()?;
    let paths = own(&result.sources, root)?;
    complete(&result.sources, &paths, typed)?;
    if paths.len() > 1 {
        // The list is known only now. Compile again between two readings of all files.
        files = load(&paths)?;
        let again = compile()?;
        if again.sierra != result.sierra || own(&again.sources, root)? != paths {
            return Err(anyhow::anyhow!("two runs of the front end gave different programs").into());
        }
        result = again;
    }
    if texts(&load(&paths)?) != texts(&files) {
        return Err(anyhow::anyhow!("the source changed during compilation").into());
    }
    result.unit(path.display().to_string(), metered, files)
}

fn text<'a>(value: &'a Value, key: &str) -> Result<&'a str> {
    value[key].as_str().with_context(|| format!("missing Scarb {key}"))
}

/// Compile one target of a Scarb workspace.
pub(super) fn target(
    workspace: &Workspace,
    key: &str,
    gas: bool,
    typed: &Path,
) -> Result<Unit, Stop> {
    let scarb = &workspace.units[key];
    crate::project::supported(key, scarb).map_err(|e| match e {
        Failure::Unsupported(reason) => Stop::Refused(Box::new(Refusal {
            stage: "Scarb project",
            reason,
            place: None,
            help: Some(
                "This command compiles library targets without plugins. For a Starknet contract, \
                 build it with Scarb and give the .contract_class.json file to this command.",
            ),
        })),
        Failure::Other(e) => Stop::Error(e),
    })?;
    let enabled = scarb["compiler_config"]["enable_gas"].as_bool();
    let metered = enabled.context("missing Scarb enable_gas")? && gas;
    let (before, graph) = workspace.snapshot(scarb)?;
    let result = lowered(typed, |capture| {
        workspace.front(scarb, metered, Some(capture)).map(|(input, _)| input)
    })?;
    let (mut files, mut listed) = (Vec::new(), BTreeSet::new());
    for item in scarb["components_data"].as_array().context("missing Scarb components")? {
        let main = Path::new(text(item, "source_path")?).canonicalize().context("Scarb source")?;
        let krate = text(item, "name")?;
        if krate == "core" {
            continue;
        }
        for path in own(&result.sources, main.parent().context("missing directory")?)? {
            files.push(read(&path, typed, module(krate, &main, &path))?);
            listed.insert(path);
        }
    }
    complete(&result.sources, &listed, typed)?;
    let (after, same) = workspace.snapshot(scarb)?;
    if before != after || graph != same {
        return Err(anyhow::anyhow!("the project changed during compilation").into());
    }
    result.unit(key.to_owned(), metered, files)
}

/// The gas that Starknet takes before it calls an entry point.
const ENTRY_POINT_COST: i64 = 10_000;

/// Read the Sierra and the entry points of a class without `hc-oracle`. The keys of the map are
/// the first statements of the functions that the entry points name.
fn decode(class: &Value) -> Result<(Value, SierraProgram, BTreeMap<usize, i64>)> {
    let sierra = hc_sierra::class_sierra(&class["sierra_program"]).map_err(anyhow::Error::msg)?;
    let program = hc_sierra::parse_json(&serde_json::to_vec(&sierra)?)?;
    let mut budgets = BTreeMap::new();
    for (_, point) in points(class)? {
        let index = point["function_idx"].as_u64().and_then(|n| usize::try_from(n).ok());
        let function = index.and_then(|n| program.functions.get(n));
        budgets
            .insert(function.context("an entry point names no function")?.entry, ENTRY_POINT_COST);
    }
    Ok((sierra, program, budgets))
}

/// Compile the Sierra of a contract class. The Cairo source is not part of a class.
///
/// Two programs read the class. The checks get what this one read, and `hc-oracle` must agree.
pub(super) fn class(path: &Path, bytes: Vec<u8>, class: &Value) -> Result<Unit, Stop> {
    let work = Scratch::new(&std::env::temp_dir())?;
    let (input, out) = (work.path(CLASS), work.path("class"));
    fs::write(&input, &bytes).context("staging the class")?;
    let mut command = Command::new(oracle());
    command.arg("class-inputs").arg(&input).arg("-o").arg(&out);
    tool(&mut command, "hc-oracle (set HC_ORACLE)")
        .context("reading the Sierra program of the class")?;
    let (sierra, program, entry_costs) =
        decode(class).context("reading the Sierra program of the class")?;
    let other = fs::read(out.join("input.sierra.json")).context("hc-oracle wrote no Sierra")?;
    let other: Value = serde_json::from_slice(&other).context("invalid Sierra from hc-oracle")?;
    let budgets = fs::read_to_string(out.join("input.entries.json"))
        .context("hc-oracle wrote no entry points")?;
    let budgets = hc_core::entry::parse(&budgets).map_err(anyhow::Error::msg)?;
    if other != sierra || budgets != entry_costs {
        return Err(anyhow::anyhow!(
            "hc-oracle gave another Sierra program or other entry points than the class has"
        )
        .into());
    }
    let mut unit = Unit {
        name: path.display().to_string(),
        metered: true,
        work,
        files: BTreeMap::new(),
        sources: BTreeMap::new(),
        program,
        budgets: Some(budgets),
        map: Map { files: Vec::new(), lowered: None },
        entries: entries(class)?,
    };
    unit.put(CLASS, bytes)?;
    unit.put(SIERRA, serde_json::to_vec(&sierra).context("encoding Sierra")?)?;
    unit.finish()
}

/// The rows of the three lists of entry points, with their kinds.
fn points(class: &Value) -> Result<Vec<(&'static str, &Value)>> {
    let mut rows = Vec::new();
    for (key, kind) in
        [("EXTERNAL", "external"), ("L1_HANDLER", "l1-handler"), ("CONSTRUCTOR", "constructor")]
    {
        let points = class["entry_points_by_type"][key].as_array();
        let points = points.with_context(|| format!("the class has no list {key}"))?;
        rows.extend(points.iter().map(|point| (kind, point)));
    }
    Ok(rows)
}

fn entries(class: &Value) -> Result<Vec<Entry>> {
    let names = class["sierra_program_debug_info"]["user_func_names"].as_array();
    let name = |index: &Value| {
        let full = names?.iter().find(|row| row[0] == *index)?[1].as_str()?;
        // Drop the generic arguments, then the modules.
        full.split("::<").next()?.rsplit("::").next().map(str::to_owned)
    };
    let entry = |(kind, point): (&'static str, &Value)| {
        let selector = point["selector"].as_str().context("missing selector")?.to_owned();
        Ok(Entry { kind, selector, name: name(&point["function_idx"]) })
    };
    points(class)?.into_iter().map(entry).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn read_front_end_messages() {
        let message = "a.cairo: FE-SEM-1 (bytes 36-45): /x/type.cairo:2:18: expected a, found b: c";
        let refusal = diagnostic(message, "s", Path::new("")).expect("a diagnostic");
        assert_eq!(refusal.reason, "FE-SEM-1: expected a, found b: c");
        let place = refusal.place.expect("a place");
        assert_eq!(
            (place.file.as_deref(), place.line, place.column),
            (Some("/x/type.cairo"), 2, 18)
        );
        let refusal = diagnostic("e.cairo: FE-SEM-0 (bytes 0-0): no function", "s", Path::new(""))
            .expect("one");
        assert_eq!((refusal.reason.as_str(), refusal.place), ("FE-SEM-0: no function", None));
        assert!(diagnostic("hc-hs: internal error", "s", Path::new("")).is_none());
    }

    #[test]
    fn module_names() {
        let main = Path::new("/p/src/lib.cairo");
        assert_eq!(module("a", main, main), "a");
        assert_eq!(module("a", main, Path::new("/p/src/b/c.cairo")), "a::b::c");
    }
}
