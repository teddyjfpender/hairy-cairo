//! A program in Cairo: its files, and the two front ends that can compile it.
//!
//! Our own front end `hc-hs` also gives the lowered form of the program, and the checks about the source
//! need its answer. The official front end gives only Sierra. A unit that it made has no source
//! file, so no check about the source can run on it.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use hc_core::sha256_hex;
use serde_json::{Value, json};

use super::front::{self, NOTHING, STAGE};
use super::place::{File, Map, Place};
use super::tree;
use super::unit::{LIR, LIR_CERT, Refusal, SIERRA, SOURCE, Stop, TARGET, Unit, Warning, display};
use crate::project::{Snapshot, Workspace};
use crate::scratch::Scratch;
use crate::upstream::{self, Answer, Message, Mounted};
use crate::{Failure, FrontInput, Frontend, NEWEST, Reading, lir};

/// The front end that compiles Cairo source.
#[derive(Debug, Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub(crate) enum Front {
    /// The one of hairy-cairo, in hc-hs. Only this one allows claims about the source.
    Native,
    /// The official Cairo 2.22.0 front end, in hc-oracle. The claims then start at Sierra.
    Upstream,
}

impl Front {
    pub(super) const fn name(self) -> &'static str {
        match self {
            Self::Native => "native",
            Self::Upstream => "upstream",
        }
    }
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
        let files: Vec<File> = input.texts().cloned().collect();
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
            official_refusal: None,
            premises: None,
            contracts: input.contracts(),
            official: false,
            asked: None,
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
    let FrontInput { bytes, sources, warnings } =
        run(&capture).map_err(|e| front::stop(e, typed))?;
    let (lir, cert) = capture.read()?;
    // The first path is the input. `hc` puts it there, so it says nothing about the front end.
    let sources = sources.into_iter().skip(1).collect();
    let warnings = warnings.iter().map(|line| front::warning(line, typed)).collect();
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
        inside(&path, crates, typed)?;
    }
    Ok(())
}

/// Refuse a file outside the directories of the program.
fn inside(path: &Path, crates: &Crates, typed: &Path) -> Result<(), Stop> {
    let own = |main: &Path| main.parent().is_some_and(|dir| path.starts_with(dir));
    if crates.iter().any(|(_, main)| own(main)) {
        return Ok(());
    }
    let path = display(path, typed);
    Err(Stop::Refused(Box::new(Refusal {
        stage: STAGE,
        reason: format!("the program reads {path}, which is outside its directory"),
        place: None,
        help: Some(
            "A symbolic link or a `path` attribute leads to that file. Put the file itself into the \
             directory of the program."
                .into(),
        ),
        edition: None,
        ask: false,
    })))
}

/// A program in Cairo. `hc` reads all its files before it starts any program except Scarb, so nothing
/// that `hc` starts later can choose the text that the report names.
pub(crate) struct Program<'a> {
    name: String,
    metered: bool,
    edition: String,
    front: Front,
    typed: &'a Path,
    crates: Vec<(String, PathBuf)>,
    /// The files of each crate.
    files: Vec<Vec<(PathBuf, File)>>,
    origin: Origin<'a>,
}

enum Origin<'a> {
    File(&'a Path),
    /// A target of a workspace, with the digests of its files and its dependencies.
    Target(&'a Workspace, &'a Value, Box<(Snapshot, Value)>),
}

fn load(crates: &Crates, typed: &Path) -> Result<Vec<Vec<(PathBuf, File)>>> {
    crates.iter().map(|(krate, main)| tree::read(krate, main, typed)).collect()
}

/// Whether this command can compile the target. The function that Scarb makes around an executable is
/// left out, and the report says so.
fn supported(key: &str, scarb: &Value) -> Result<(), Stop> {
    if crate::project::plain(scarb) {
        return Ok(());
    }
    crate::project::supported(key, scarb).map_err(|e| match e {
        Failure::Unsupported(reason) => Stop::Refused(Box::new(Refusal {
            stage: "Scarb project",
            reason,
            place: None,
            help: Some(
                "This command compiles libraries and executables without other plugins. For a \
                 Starknet contract, build it with Scarb and give the .contract_class.json file to \
                 hc certify."
                    .into(),
            ),
            edition: None,
            ask: false,
        })),
        Failure::Other(e) => Stop::Error(e),
    })
}

/// The help that no message of a front end gives for a contract.
const CONTRACT: &str = "This is a Starknet contract. Build it with Scarb and give the .contract_class.json file from \
     target/dev to hc certify.";

impl<'a> Program<'a> {
    /// Read one Cairo file with the modules that it declares.
    pub(crate) fn file(path: &'a Path, metered: bool, edition: &str, front: Front) -> Result<Self> {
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
        let edition = edition.to_owned();
        Ok(Self { name, metered, edition, front, typed, crates, files, origin })
    }

    /// Read one target of a Scarb workspace.
    pub(crate) fn target(
        workspace: &'a Workspace,
        key: &str,
        gas: bool,
        typed: &'a Path,
        front: Front,
    ) -> Result<Self, Stop> {
        let scarb = &workspace.units[key];
        supported(key, scarb)?;
        let enabled = scarb["compiler_config"]["enable_gas"].as_bool();
        let metered = enabled.context("missing Scarb enable_gas")? && gas;
        let origin = Origin::Target(workspace, scarb, Box::new(workspace.snapshot(scarb)?));
        let crates = workspace.crates(scarb)?;
        let files = load(&crates, typed)?;
        let edition = workspace.edition(scarb)?;
        Ok(Self { name: key.to_owned(), metered, edition, front, typed, crates, files, origin })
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

    fn texts(&self) -> impl Iterator<Item = &File> {
        self.files.iter().flatten().map(|(_, file)| file)
    }

    fn has(&self, attribute: &str) -> bool {
        self.texts().any(|file| tree::attribute(&file.text, attribute))
    }

    /// What Scarb would make from this source, and a report about the functions does not cover.
    pub(super) fn notes(&self) -> Vec<&'static str> {
        let mut rows = Vec::new();
        if self.has("executable") {
            rows.push(
                "The function that Scarb makes around each function with #[executable], and its \
                 outputs. The program has the functions of the source, and this attribute has no effect.",
            );
        }
        rows
    }

    /// The files with a Starknet contract. `hc` compiles their functions as an ordinary program.
    fn contracts(&self) -> Vec<String> {
        let contract = |file: &&File| tree::attribute(&file.text, "starknet::contract");
        self.texts().filter(contract).map(|file| file.name.clone()).collect()
    }

    pub(super) fn compile(&self) -> Result<Unit, Stop> {
        let unit = match self.front {
            Front::Native => self.native(),
            Front::Upstream => {
                self.official().and_then(|(sierra, warnings)| self.official_unit(sierra, &warnings))
            }
        };
        unit.map_err(|stop| match stop {
            Stop::Refused(mut why) if why.stage == STAGE => {
                why.edition = Some(self.edition.clone());
                Stop::Refused(why)
            }
            other => other,
        })
    }

    /// Since `2025_12` a member behind a snapshot has another type, so correct code of one side is refused on
    /// the other. Name the edition in which our front end takes a single file.
    fn other_edition(&self) -> Option<String> {
        let Origin::File(path) = self.origin else { return None };
        let edition = &self.edition;
        let other = if *edition == NEWEST { "2024_07" } else { NEWEST };
        let reading = Reading { edition: Some(other), ..Reading::lenient(self.metered, TARGET) };
        crate::frontend_bytes(path, Frontend::Native, &reading, None).ok()?;
        Some(format!(
            "This file compiles in edition {other}. This run read it with edition {edition}. Give the edition of \
             your Scarb.toml, for example --edition {other}."
        ))
    }

    fn native(&self) -> Result<Unit, Stop> {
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
        agree(&result.sources, &self.crates, &self.files.concat(), self.typed)?;
        // `examine` compares once more after the last program. This one stops a bad run early.
        self.unchanged()?;
        result.unit(self)
    }

    /// Give the text of all files to the official front end.
    fn ask(&self) -> Result<Answer> {
        let (cfg, settings) = match &self.origin {
            Origin::File(_) => (json!([]), vec![(Value::Null, upstream::plain(&self.edition))]),
            Origin::Target(workspace, scarb, _) => {
                let rows = workspace.components(scarb)?.into_iter();
                (scarb["cfg"].clone(), rows.map(|one| (one.discriminator, one.settings)).collect())
            }
        };
        let mut crates = Vec::new();
        for (((name, main), files), (discriminator, settings)) in
            self.crates.iter().zip(&self.files).zip(settings)
        {
            let mounted = files.iter().flat_map(|(_, file)| {
                file.mounts.iter().map(|path| Mounted {
                    path: path.clone(),
                    text: file.text.clone(),
                    name: file.name.clone(),
                })
            });
            let dir = display(main.parent().unwrap_or(main), self.typed);
            let (name, files) = (name.clone(), mounted.collect());
            crates.push(upstream::Crate { name, discriminator, settings, dir, files });
        }
        upstream::compile(&crates, &cfg, self.metered)
    }

    /// The Sierra of the official front end, with its warnings.
    pub(crate) fn official(&self) -> Result<(Vec<u8>, Vec<Message>), Stop> {
        let refusal = |reason, place, help: String, ask| {
            Stop::Refused(Box::new(Refusal {
                stage: STAGE,
                reason,
                place,
                help: Some(help),
                edition: None,
                ask,
            }))
        };
        for (path, _) in self.files.iter().flatten() {
            inside(path, &self.crates, self.typed)?;
        }
        match self.ask()? {
            Answer::Refused(messages) => {
                upstream::print(&messages);
                let first = messages.into_iter().find(|message| message.error);
                let first = first.context("no error in a refusal")?;
                let help = "The official Cairo 2.22.0 compiler refuses the program. Correct it at this \
                            place.";
                let place = first.place.as_ref().map(place);
                Err(refusal(first.summary, place, help.to_owned(), true))
            }
            Answer::Program(sierra, warnings) => {
                let program = hc_sierra::parse_json(&sierra)
                    .context("invalid Sierra from the official front end")?;
                if program.functions.is_empty() {
                    let reason =
                        "the program has no function without generic parameters".to_owned();
                    return Err(refusal(reason, None, NOTHING.to_owned(), false));
                }
                Ok((sierra, warnings))
            }
        }
    }

    fn official_unit(&self, sierra: Vec<u8>, warnings: &[Message]) -> Result<Unit, Stop> {
        self.unchanged()?;
        let digest = |file: &File| (file.name.clone(), sha256_hex(file.text.as_bytes()));
        let mut unit = Unit {
            name: self.name.clone(),
            metered: self.metered,
            edition: Some(self.edition.clone()),
            warnings: warnings.iter().map(shown).collect(),
            work: Scratch::new(&std::env::temp_dir())?,
            files: BTreeMap::new(),
            sources: self.texts().map(digest).collect(),
            program: hc_sierra::parse_json(&sierra).context("invalid Sierra from hc-oracle")?,
            budgets: None,
            map: Map { files: Vec::new(), lowered: None },
            entries: Vec::new(),
            starts: Vec::new(),
            compiled: Value::Null,
            official_refusal: None,
            premises: None,
            contracts: self.contracts(),
            official: true,
            asked: None,
        };
        unit.put(SIERRA, sierra)?;
        unit.finish()
    }

    /// Say more about a refusal of our front end, with the help of the official one. The answer is true if that
    /// one compiles the program. No claim depends on it, and a failure is no answer.
    pub(crate) fn explain(&self, why: &mut Refusal) -> bool {
        if !why.ask {
            return false;
        }
        if self.has("starknet") {
            why.help = Some(CONTRACT.to_owned());
            return false;
        }
        if self.front == Front::Upstream {
            return false;
        }
        let said = |message: &Message| {
            let at = message.place.as_ref();
            let at = at.map_or(String::new(), |(file, line, column)| {
                format!(" (at {file}:{line}:{column})")
            });
            format!("{}{at}", message.summary)
        };
        match self.ask() {
            Ok(Answer::Refused(messages)) => {
                if let Some(message) = messages.iter().find(|message| message.error) {
                    why.help = Some(format!(
                        "Correct the program. The official Cairo 2.22.0 compiler refuses it too: {}",
                        said(message)
                    ));
                }
                if let Some(help) = self.other_edition() {
                    why.help = Some(help);
                }
                false
            }
            Ok(Answer::Program(sierra, _)) => {
                if hc_sierra::parse_json(&sierra).map_or(true, |p| p.functions.is_empty()) {
                    return false;
                }
                if !front::unsupported(&why.reason) {
                    why.help = Some(
                        "The official Cairo 2.22.0 compiler accepts the program, so this is a fault \
                         or a gap in the front end of hairy-cairo."
                            .to_owned(),
                    );
                }
                true
            }
            Err(_) => false,
        }
    }
}

fn place((file, line, column): &(String, usize, usize)) -> Place {
    Place { file: Some(file.clone()), line: *line, column: *column, ..Place::default() }
}

fn shown(message: &Message) -> Warning {
    let text = message.summary.trim_start_matches("warning: ").to_owned();
    Warning { text, place: message.place.as_ref().map(place) }
}
