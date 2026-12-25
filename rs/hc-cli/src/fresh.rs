//! Does a file that Scarb built still belong to the source next to it?
//!
//! `snforge test` and an editor do not renew `target/dev/*.contract_class.json`, so a command that
//! reads such a file can give an answer about code that is gone. File times say when that is
//! possible. They also change when the text does not, and Scarb does not write its files again
//! then. So if a source file is newer, Scarb builds the source once more into a private directory,
//! and only another program counts as a difference.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

use anyhow::{Context, Result};
use serde_json::{Value, json};

use crate::problem::{Code, Problem};
use crate::process::{self, word};
use crate::scratch::Scratch;

mod scarb;

/// A build that takes longer is a fault.
const PATIENCE: Duration = Duration::from_secs(1800);
/// The parts of a contract class that the network sees. The rest is debug data.
const PROGRAM: [&str; 4] =
    ["sierra_program", "contract_class_version", "entry_points_by_type", "abi"];
/// Names in a message.
const SHOWN: usize = 3;

/// The option that all commands with a built file as input have.
#[derive(Clone, Debug, Default, clap::Args)]
pub(crate) struct Stale {
    /// Accept a class file that is older than its source, without a new build to compare with. The
    /// report then says so.
    #[arg(long)]
    allow_stale: bool,
}

/// Where Scarb wrote a file: `<output>/<profile>/<name>`. The output directory is `target` next to the
/// manifest, or one below it that the user chose, for example with `SCARB_TARGET_DIR`. Scarb leaves a tag
/// there. A copy in another directory was made on purpose, for example to compare with it, so nobody
/// expects the source as it is now in it.
struct Place {
    root: PathBuf,
    output: PathBuf,
    /// The directory is `target`. Another one with a tag can also be a copy of the whole directory.
    usual: bool,
    profile: String,
    name: PathBuf,
    /// Only a build for tests makes this file.
    test: bool,
}

impl Place {
    fn of(file: &Path) -> Option<Self> {
        let file = file.canonicalize().ok()?;
        let directory = file.parent()?;
        let output = directory.parent()?;
        let project = |root: &&Path| root.join("Scarb.toml").is_file();
        let usual = output.file_name() == Some(OsStr::new("target"));
        let root = match output.parent().filter(|_| usual).filter(project) {
            Some(root) => root,
            None if tagged(output) => output.ancestors().skip(1).find(project)?,
            None => return None,
        };
        Some(Self {
            root: root.to_path_buf(),
            output: output.to_path_buf(),
            usual,
            profile: directory.file_name().and_then(OsStr::to_str).unwrap_or("dev").to_owned(),
            name: file.file_name().map(PathBuf::from).unwrap_or_default(),
            test: file.file_name().is_some_and(|name| name.to_string_lossy().contains(".test.")),
        })
    }

    /// The command that makes this file again. Without the profile and the directory, Scarb would write
    /// another file, and this one would stay old. Another Scarb can have another compiler.
    fn build(&self) -> String {
        let mut command = String::new();
        if !self.usual {
            let output = self.output.display().to_string();
            command = format!("SCARB_TARGET_DIR={} ", word(&output));
        }
        command += &(scarb::command() + " ");
        if self.profile != "dev" {
            command = format!("{command}--profile {} ", word(&self.profile));
        }
        command + if self.test { "build --test" } else { "build" }
    }
}

/// Did Scarb make this directory for its output?
fn tagged(output: &Path) -> bool {
    fs::read_to_string(output.join("CACHEDIR.TAG"))
        .is_ok_and(|tag| tag.contains("created by scarb"))
}

fn changed(path: &Path) -> Option<SystemTime> {
    path.metadata().and_then(|meta| meta.modified()).ok()
}

/// The directories that a manifest names with `path = "..."`.
fn paths(manifest: &str) -> impl Iterator<Item = &str> {
    manifest.lines().filter_map(|line| {
        let line = line.split('#').next().unwrap_or_default();
        let at = line.find("path").filter(|&at| {
            !line[..at].ends_with(|c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        })?;
        let value = line[at + "path".len()..].trim_start().strip_prefix('=')?.trim_start();
        value.strip_prefix('"')?.split('"').next()
    })
}

/// The source files of a workspace that are newer than `built`, and of the packages that it names by
/// path. Tests in a directory of their own are not part of a class.
fn newer(root: &Path, output: &Path, built: SystemTime) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut seen = BTreeSet::from([output.to_path_buf()]);
    let mut todo = vec![root.to_path_buf()];
    while let Some(directory) = todo.pop() {
        if !seen.insert(directory.clone()) {
            continue;
        }
        let manifest = directory.join("Scarb.toml");
        let package = fs::read_to_string(&manifest).ok();
        for path in package.as_deref().into_iter().flat_map(paths) {
            todo.extend(directory.join(path).canonicalize().ok().filter(|path| path.is_dir()));
        }
        for entry in fs::read_dir(&directory).into_iter().flatten().flatten() {
            let (path, name) = (entry.path(), entry.file_name());
            let hidden = name.as_encoded_bytes().starts_with(b".");
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                let tests = package.is_some() && (name == "tests" || name == "target");
                if !hidden && !tests {
                    todo.push(path);
                }
            } else if (path == manifest || path.extension() == Some(OsStr::new("cairo")))
                && changed(&path).is_some_and(|time| time > built)
            {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

/// The source files of the workspace that a file of Scarb comes from.
pub(crate) fn sources(file: &Path) -> Vec<PathBuf> {
    Place::of(file).map_or_else(Vec::new, |p| newer(&p.root, &p.output, SystemTime::UNIX_EPOCH))
}

/// Is it the same program? Debug data can differ.
fn same(old: &[u8], new: &[u8]) -> bool {
    let read = |bytes| serde_json::from_slice::<Value>(bytes).ok();
    old == new
        || read(old).zip(read(new)).is_some_and(|(old, new)| {
            old.get("entry_points_by_type").is_some()
                && PROGRAM.iter().all(|part| old.get(part) == new.get(part))
        })
}

/// A new build of a workspace, for all files that come from it.
enum Build {
    Made(Scratch),
    /// The source does not compile now.
    Failed(String),
    /// Nobody knows what Scarb would make.
    Unknown(String),
}

impl Build {
    fn new(place: &Place) -> Result<Self> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let _locks = scarb::Locks::keep(&place.root);
        let mut command = Command::new(scarb::program());
        command.current_dir(&place.root).args(["--offline", "--profile", &place.profile]);
        command.arg("--target-dir").arg(scratch.path("target")).args(["build", "--workspace"]);
        if place.test {
            command.arg("--test");
        }
        let run = process::bounded(&mut command, PATIENCE).context(
            "a new build to compare with is not possible: cannot run scarb (set HC_SCARB)",
        );
        let run = match run {
            Ok(run) => run,
            Err(error) => return Ok(Self::Unknown(format!("{error:#}"))),
        };
        if run.status.success() {
            return Ok(Self::Made(scratch));
        }
        let text = String::from_utf8_lossy(&run.stdout).into_owned()
            + &String::from_utf8_lossy(&run.stderr);
        let error = text.lines().find(|line| line.trim_start().starts_with("error"));
        let error = error.map(|line| format!(": {}", line.trim())).unwrap_or_default();
        Ok(Self::Failed(format!("`scarb build` fails now{error}")))
    }

    /// Why the file is not what Scarb makes of the source now, or nothing if it is.
    fn differs(&self, place: &Place, bytes: &[u8]) -> Option<String> {
        let scratch = match self {
            Self::Made(scratch) => scratch,
            Self::Failed(why) | Self::Unknown(why) => return Some(why.clone()),
        };
        let path = scratch.path("target").join(&place.profile).join(&place.name);
        match fs::read(path) {
            Ok(new) if same(bytes, &new) => None,
            Ok(_) => Some("`scarb build` makes another class now".into()),
            Err(_) => Some("`scarb build` does not make this file now".into()),
        }
    }
}

fn listed(files: &[String]) -> String {
    let mut text = files[..files.len().min(SHOWN)].join(", ");
    if files.len() > SHOWN {
        text = format!("{text} and {} more", files.len() - SHOWN);
    }
    text
}

/// Compares the files of one command with their sources. It builds each workspace at most once.
pub(crate) struct Check {
    allow_stale: bool,
    builds: BTreeMap<(PathBuf, String, bool), Build>,
    /// The Cairo version that Scarb has in a project, if it says one.
    compilers: BTreeMap<PathBuf, Option<String>>,
}

impl Check {
    pub(crate) const fn new(options: &Stale) -> Self {
        Self {
            allow_stale: options.allow_stale,
            builds: BTreeMap::new(),
            compilers: BTreeMap::new(),
        }
    }

    /// Refuse a file that no longer belongs to its source. The answer is for the report: whether the
    /// file is `current` or that is `unknown`, how that is known, and which source files are newer.
    pub(crate) fn file(&mut self, file: &Path) -> Result<Value> {
        Place::of(file).map_or_else(
            || Ok(unknown("the file is not in the target directory of a Scarb project")),
            |place| self.compare(file, &place),
        )
    }

    /// The same for the old version in a comparison. It is not refused if it can be a copy that was kept
    /// for this.
    pub(crate) fn old(&mut self, file: &Path) -> Result<Value> {
        match Place::of(file) {
            Some(place) if !place.usual => Ok(unknown(
                "the directory of the file is not named target, so the file can be a copy that was kept",
            )),
            _ => self.file(file),
        }
    }

    fn compare(&mut self, file: &Path, place: &Place) -> Result<Value> {
        let since = changed(file).with_context(|| format!("reading {}", file.display()))?;
        let newer: Vec<String> = newer(&place.root, &place.output, since)
            .iter()
            .map(|path| path.strip_prefix(&place.root).unwrap_or(path).display().to_string())
            .collect();
        if newer.is_empty() {
            return Ok(json!({
                "result": "current", "newer": newer, "reason": "no source file is newer",
            }));
        }
        if self.allow_stale {
            return Ok(json!({
                "result": "unknown", "newer": newer,
                "reason": "--allow-stale: nothing compared the file with its source",
            }));
        }
        let bytes = fs::read(file).with_context(|| format!("reading {}", file.display()))?;
        self.comparable(file, place, &bytes, &newer)?;
        let made = match self.builds.entry((place.root.clone(), place.profile.clone(), place.test))
        {
            Entry::Occupied(made) => made.into_mut(),
            Entry::Vacant(free) => {
                eprintln!(
                    "note: {} is older than {}. To compare them, Scarb builds the project once more in a \
                     private directory, with its build plugins",
                    file.display(),
                    listed(&newer)
                );
                free.insert(Build::new(place)?)
            }
        };
        let Some(why) = made.differs(place, &bytes) else {
            return Ok(json!({
                "result": "current", "newer": newer,
                "reason": "scarb build makes the same class of the source as it is now",
            }));
        };
        let sure = if matches!(made, Build::Unknown(_)) { "might" } else { "would" };
        let reason = format!(
            "{} is older than {}, and {why}. An answer about this file {sure} not be about your source",
            file.display(),
            listed(&newer)
        );
        let next = format!(
            "run `{}` in {} and then this command again. To use the old file on purpose, \
             add --allow-stale",
            place.build(),
            place.root.display()
        );
        Err(Problem::new(Code::StaleClass, reason, next).into())
    }

    /// Refuse to compare the file with the build of another compiler. A class names its compiler, so that
    /// would make another class of any source.
    fn comparable(
        &mut self,
        file: &Path,
        place: &Place,
        bytes: &[u8],
        newer: &[String],
    ) -> Result<()> {
        let mut found = || scarb::compiler(&place.root);
        let compiler = self.compilers.entry(place.root.clone()).or_insert_with(&mut found);
        let (Some(now), Some(then)) = (compiler, scarb::made_with(bytes)) else { return Ok(()) };
        if *now == then {
            return Ok(());
        }
        let program = scarb::program();
        let program = program.display();
        let reason = format!(
            "{} is older than {}, and a new build cannot show whether it is still the class of your \
             source: the class names Cairo {then}, and `{program}` has Cairo {now}",
            file.display(),
            listed(newer)
        );
        let next = format!(
            "set HC_SCARB to the program of a Scarb with Cairo {then} and run this command again. If your \
             source is for Cairo {now} now, run `{}` in {} first. To use the old file on purpose, add \
             --allow-stale",
            place.build(),
            place.root.display()
        );
        Err(Problem::new(Code::StaleClass, reason, next).into())
    }
}

/// Nothing connects the file with a source.
fn unknown(reason: &str) -> Value {
    json!({ "result": "unknown", "newer": [], "reason": reason })
}

/// The line for a text report about a file that should be the source as it is now, if nothing shows that
/// it is.
pub(crate) fn unproved(file: &str, check: &Value) -> Option<String> {
    let reason = check["reason"].as_str()?;
    warning(file, check).or_else(|| {
        (check["result"] == "unknown")
            .then(|| format!("nothing shows that {file} is your source as it is now: {reason}"))
    })
}

/// The line for a text report about a file that `--allow-stale` let through.
pub(crate) fn warning(file: &str, check: &Value) -> Option<String> {
    let newer: Vec<String> =
        check["newer"].as_array()?.iter().filter_map(Value::as_str).map(str::to_owned).collect();
    (check["result"] == "unknown" && !newer.is_empty()).then(|| {
        format!(
            "{file} is older than {}. Nothing compared them, so this report might not be about the \
             source as it is now",
            listed(&newer)
        )
    })
}

#[cfg(test)]
mod tests {
    use std::fs::FileTimes;

    use super::*;

    fn write(path: &Path, text: &str, age: u64) -> Result<()> {
        fs::create_dir_all(path.parent().context("a parent")?)?;
        fs::write(path, text)?;
        let time = SystemTime::now() - Duration::from_secs(age);
        fs::File::options()
            .write(true)
            .open(path)?
            .set_times(FileTimes::new().set_modified(time))?;
        Ok(())
    }

    #[test]
    fn a_manifest_names_other_packages() {
        let text = "[dependencies]\na = { path = \"../a\" }\n# b = { path = \"../b\" }\n\
                    c = { version = \"1\" }\nsource-path = \"src/x.cairo\"\n[lib]\npath = \"d\"\n";
        assert_eq!(paths(text).collect::<Vec<_>>(), ["../a", "d"]);
    }

    #[test]
    fn only_source_files_of_the_program_count() -> Result<()> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let root = scratch.path("app");
        let class = root.join("target/dev/app_C.contract_class.json");
        write(&root.join("Scarb.toml"), "[dependencies]\nlib = { path = \"../lib\" }\n", 90)?;
        write(&root.join("src/lib.cairo"), "", 90)?;
        write(&scratch.path("lib/Scarb.toml"), "[package]\n", 90)?;
        write(&scratch.path("lib/src/lib.cairo"), "", 90)?;
        write(&class, "{}", 60)?;
        // None of these changes a class.
        for path in
            ["tests/a.cairo", "Scarb.lock", "README.md", "target/dev/x.cairo", ".git/a.cairo"]
        {
            write(&root.join(path), "", 30)?;
        }
        let check = Check::new(&Stale::default()).file(&class)?;
        assert_eq!(check["result"], "current");
        assert_eq!(check["reason"], "no source file is newer");
        let built = changed(&class).context("a time")?;
        let list = |root: &Path| newer(root, &root.join("target"), built).len();
        let root = root.canonicalize()?;
        assert_eq!(list(&root), 0);
        write(&root.join("src/a/b.cairo"), "", 30)?;
        assert_eq!(list(&root), 1);
        write(&scratch.path("lib/src/lib.cairo"), "", 30)?;
        assert_eq!(list(&root), 2);
        // A file without a project around it has no source to compare with.
        write(&scratch.path("loose/a/b/x.contract_class.json"), "{}", 60)?;
        let loose = scratch.path("loose/a/b/x.contract_class.json");
        let check = Check::new(&Stale::default()).file(&loose)?;
        assert_eq!(check["result"], "unknown");
        // The next step makes the file again that was read, and not one of another profile.
        for (file, command) in [
            ("dev/app_C.contract_class.json", "scarb build"),
            ("release/app_C.contract_class.json", "scarb --profile release build"),
            ("dev/app_C.test.contract_class.json", "scarb build --test"),
        ] {
            let file = root.join("target").join(file);
            write(&file, "{}", 60)?;
            let command = command.replace("scarb ", &(scarb::command() + " "));
            assert_eq!(Place::of(&file).context("the place")?.build(), command);
        }
        // Neither has a copy that was kept to compare with.
        let kept = root.join("before/dev/app_C.contract_class.json");
        write(&kept, "{}", 60)?;
        assert_eq!(Check::new(&Stale::default()).file(&kept)?["result"], "unknown");
        Ok(())
    }

    #[test]
    fn a_chosen_output_directory_belongs_to_its_project() -> Result<()> {
        let scratch = Scratch::new(&std::env::temp_dir())?;
        let root = scratch.path("app");
        write(&root.join("Scarb.toml"), "[package]\n", 90)?;
        write(&root.join("src/lib.cairo"), "", 30)?;
        for output in ["out", "build/cairo"] {
            let class = root.join(output).join("dev/app_C.contract_class.json");
            write(&class, "{}", 60)?;
            // Without the tag of Scarb it is a copy.
            assert!(Place::of(&class).is_none());
            let tag = "# This file is a cache directory tag created by scarb.\n";
            write(&root.join(output).join("CACHEDIR.TAG"), tag, 60)?;
            let place = Place::of(&class).context("the place")?;
            assert_eq!(place.root, root.canonicalize()?);
            assert_eq!((place.usual, place.profile.as_str()), (false, "dev"));
            let output = place.output.display();
            let scarb = scarb::command();
            assert_eq!(place.build(), format!("SCARB_TARGET_DIR={output} {scarb} build"));
            let built = changed(&class).context("a time")?;
            assert_eq!(newer(&place.root, &place.output, built).len(), 1);
            // The old version of a comparison can be a copy of the whole directory.
            let old = Check::new(&Stale::default()).old(&class)?;
            assert_eq!((&old["result"], &old["newer"]), (&json!("unknown"), &json!([])));
            assert!(unproved("x.json", &old).is_some());
            assert!(warning("x.json", &old).is_none());
        }
        Ok(())
    }

    #[test]
    fn debug_data_is_not_part_of_a_program() {
        let class = |program: &str, debug: &str| {
            format!(
                r#"{{"sierra_program":["{program}"],"entry_points_by_type":{{}},"debug":"{debug}"}}"#
            )
        };
        let old = class("0x1", "a");
        assert!(same(old.as_bytes(), class("0x1", "b").as_bytes()));
        assert!(!same(old.as_bytes(), class("0x2", "a").as_bytes()));
        assert!(!same(b"[1]", b"[2]"));
    }
}
