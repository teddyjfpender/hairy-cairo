//! The shared operation descriptions against upstream (ADR 0055).
//!
//! Both backends read `libfuncs/operations.sierra-ops`, so their agreement says nothing about it.
//! Here every declared operation of the given programs is specialised from the descriptions and
//! compared with upstream's signature, reference kinds, `ap` changes and prices. The corpus is
//! also compiled and compared word by word and hint by hint, which covers the code templates.
//!
//! With `--mutants` one change at a time is made to every operation, function and procedure. Each
//! mutant must be refused or differ from upstream on some program. A requirement on generic
//! arguments (`need`) is exposed by the generated declarations of [`crate::declarations`] instead.
//! What no comparison shows is not mutated: the facts (only the facts walk reads them), the slack
//! of buffers, the types' tags and the off-chain variants.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, anyhow, ensure};
use hc_compile::describe::{Descriptions, TEXT, expand};
use hc_compile::gas::{Token, local_prices};
use hc_compile::registry::{DeferredKind, RefInfo, Registry, SierraApChange};
use hc_compile::{ap_change, compiler};
use hc_oracle::operations::{Branch, Operation, operations};
use hc_oracle::{backend::Trial, sierra};
use hc_sierra::SierraProgram;

use crate::corpus::{SIERRA_JSON, programs};
use crate::declarations::Declarations;

/// A program with what upstream makes of it.
struct Case {
    name: String,
    program: SierraProgram,
    generics: BTreeSet<String>,
    /// `None` if upstream already refuses the declarations.
    operations: Option<Vec<Operation>>,
    /// The words and the hints, unless upstream refuses the program.
    code: Option<(Vec<String>, Hints)>,
}

/// Hints by offset.
type Hints = Vec<(usize, Vec<String>)>;

fn reference(info: RefInfo) -> String {
    match info {
        RefInfo::SameAsParam(i) => format!("same {i}"),
        RefInfo::PartialParam(i) => format!("part {i}"),
        RefInfo::NewTempVar(i) => format!("temp {i}"),
        RefInfo::NewLocalVar => "local".into(),
        RefInfo::Deferred(DeferredKind::Const) => "const".into(),
        RefInfo::Deferred(DeferredKind::AddConst) => "add".into(),
        RefInfo::Deferred(DeferredKind::Generic) => "generic".into(),
        RefInfo::SimpleDerefs => "cells".into(),
        RefInfo::ZeroSized => "none".into(),
    }
}

fn resource(token: Token) -> &'static str {
    match token {
        Token::Pedersen => "pedersen",
        Token::Poseidon => "poseidon",
        Token::Bitwise => "bitwise",
        Token::EcOp => "ecop",
        Token::AddMod => "addmod",
        Token::MulMod => "mulmod",
        Token::Blake => "blake",
        Token::Const => "const",
    }
}

/// The declared operations of `program` as the registry describes them.
fn described(program: &SierraProgram, registry: &Registry) -> Result<Vec<Operation>> {
    use ap_change::LibApChange as Ap;
    let mut out = Vec::with_capacity(program.libfuncs.len());
    for declaration in &program.libfuncs {
        let lf = registry.libfunc(declaration.id).context("missing libfunc")?;
        let changes = ap_change::libfunc_ap_changes(|_| 0, lf);
        let branches = lf
            .sig
            .branches
            .iter()
            .zip(changes)
            .zip(local_prices(lf))
            .map(|((signature, change), price)| Branch {
                outputs: signature.vars.iter().map(|v| (v.ty.0, reference(v.reference))).collect(),
                signature_ap: match signature.ap_change {
                    SierraApChange::Unknown => "unknown".into(),
                    SierraApChange::Known(only) => format!("known {only}"),
                    SierraApChange::BranchAlign => "align".into(),
                    SierraApChange::FunctionCall(f) => format!("call {}", f.0),
                },
                ap: match change {
                    Ap::Unknown => "unknown".into(),
                    Ap::Known(n) => format!("known {n}"),
                    Ap::FromMetadata => "align".into(),
                    Ap::AtLocalsFinalization(n) => format!("locals {n}"),
                    Ap::FunctionCall(f) => format!("call {}", f.0),
                    Ap::FinalizeLocals => "finalize".into(),
                    Ap::EnableApTracking => "enable".into(),
                    Ap::DisableApTracking => "disable".into(),
                },
                price: price.map(|p| p.into_iter().map(|(t, n)| (resource(t), n)).collect()),
            })
            .collect();
        out.push(Operation {
            id: declaration.id.0,
            generic: lf.generic.clone(),
            params: lf.sig.params.iter().map(|t| t.0).collect(),
            fallthrough: lf.sig.fallthrough,
            branches,
        });
    }
    Ok(out)
}

/// The first difference from upstream in the declarations, if any.
fn declarations(
    program: &SierraProgram,
    registry: &Registry,
    expected: &[Operation],
) -> Result<Option<String>> {
    let ours = described(program, registry)?;
    ensure!(ours.len() == expected.len(), "declaration counts differ");
    Ok(ours.iter().zip(expected).find(|(a, b)| a != b).map(|(a, b)| {
        let name = program.libfunc_name(hc_sierra::LibfuncId(a.id));
        format!("{name}:\n  described {a:?}\n  upstream  {b:?}")
    }))
}

impl Case {
    /// Reads Sierra text (`.sierra`) or versioned JSON.
    fn read(path: &Path, refused: bool) -> Result<Self> {
        let mut bytes = fs::read(path)?;
        if path.extension().is_some_and(|e| e == "sierra") {
            let text = std::str::from_utf8(&bytes)?;
            bytes = sierra::to_json(&sierra::from_text(text)?)?.into_bytes();
        }
        let stock = Trial::ordinary(bytes.clone())?.lower();
        ensure!(stock.is_err() == refused, "upstream lowers this program: {}", stock.is_ok());
        let code = stock.ok().map(|stock| {
            let words = stock.bytecode.iter().map(ToString::to_string).collect();
            let hints = stock.hints.iter();
            let text = |hints: &[_]| hints.iter().map(|h| format!("{h:?}")).collect();
            (words, hints.map(|(pc, hints)| (*pc, text(hints))).collect())
        });
        let program = hc_sierra::parse_json(&bytes)?;
        Ok(Self {
            name: path.display().to_string(),
            generics: program.libfuncs.iter().map(|d| d.long.generic.clone()).collect(),
            operations: match operations(&sierra::from_json_str(std::str::from_utf8(&bytes)?)?) {
                Err(_) if refused => None,
                found => Some(found?),
            },
            code,
            program,
        })
    }

    /// How the descriptions differ from upstream on this program. `None` if they do not.
    fn difference(&self, descriptions: &Descriptions) -> Result<Option<String>> {
        let registry = match Registry::described(&self.program, descriptions) {
            Ok(registry) => registry,
            Err(e) => return Ok(self.operations.is_some().then(|| format!("refused: {e}"))),
        };
        let Some(expected) = &self.operations else {
            return Ok(Some("upstream refuses the declarations".into()));
        };
        if let Some(why) = declarations(&self.program, &registry, expected)? {
            return Ok(Some(why));
        }
        let output = match compiler::compile_registry(&self.program, registry) {
            Ok(output) => output,
            Err(e) => return Ok(self.code.is_some().then(|| format!("refused: {e}"))),
        };
        let Some((words, expected)) = &self.code else {
            return Ok(Some("upstream refuses this program".into()));
        };
        if !output.bytecode.iter().map(ToString::to_string).eq(words.iter().cloned()) {
            return Ok(Some("the CASM words differ".into()));
        }
        let mut pc = 0;
        let mut hints = Vec::new();
        for instruction in &output.instructions {
            if !instruction.hints.is_empty() {
                hints.push((pc, instruction.hints.iter().map(hc_casm::Hint::debug).collect()));
            }
            pc += instruction.size();
        }
        Ok((hints != *expected).then(|| "the hints differ".into()))
    }
}

/// Whether a line uses a function.
fn calls(line: &str, name: &str) -> bool {
    line.match_indices(name).any(|(at, _)| {
        let part = |c: char| c.is_ascii_alphanumeric() || c == '_';
        !line[..at].ends_with(part) && !line[at + name.len()..].starts_with(part)
    })
}

/// A declaration's numbered lines.
type Text = Vec<(usize, String)>;

/// The expanded text of every operation, function and procedure.
fn texts() -> Result<Vec<Text>> {
    let mut out: Vec<Text> = Vec::new();
    let mut skipping = true;
    for (number, line) in expand(TEXT).map_err(|e| anyhow!(e))? {
        let word = line.split_whitespace().next().unwrap_or("");
        match word {
            "variant" => {
                // The off-chain variants are last in the file.
                break;
            }
            "tag" | "extension" => skipping = true,
            "op" | "fn" | "def" if !line.starts_with(' ') => {
                skipping = false;
                out.push(vec![(number, line)]);
            }
            _ if skipping || line.trim().is_empty() => {}
            _ => out.last_mut().context("text before a declaration")?.push((number, line)),
        }
    }
    Ok(out)
}

/// Byte ranges of the numbers in a line that are neither part of a name nor a buffer's slack.
fn numbers(line: &str) -> Vec<std::ops::Range<usize>> {
    let bytes = line.as_bytes();
    let part = |i: usize| bytes.get(i).is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let start = i;
        while part(i) {
            i += 1;
        }
        if i > start && bytes[start..i].iter().all(u8::is_ascii_digit) {
            out.push(start..i);
        }
        i += usize::from(i == start);
    }
    out
}

/// A change to a line: where (a word and the place in it) and the new line.
type Mutation = ((usize, usize), String);

/// What replaces what, at the start of a word or anywhere.
const SWAPS: [(&str, &str); 20] = [
    (" + ", " - "),
    (" - ", " + "),
    (" * ", " + "),
    (" / ", " * "),
    (" == ", " != "),
    ("if(", "if(!"),
    ("; newvars", ""),
    // Whole words of a signature.
    (" add", " gen"),
    (" gen", " add"),
    (" const", " gen"),
    (" cells", " gen"),
    (" same(", " part_of("),
    (" part_of(", " same("),
    (" none", " gen"),
    (" u8", " u16"),
    (" u32", " u64"),
    (" u128", " felt252"),
    (" felt252", " u128"),
    (" true", " false"),
    (" false", " true"),
];
/// The first of the [`SWAPS`] that name a whole word.
const WORDS: usize = 7;

/// More of them, for conditions on types and numbers.
const CONDITIONS: [(&str, &str); 6] = [
    (" < ", " <= "),
    (" <= ", " < "),
    (" >= ", " > "),
    (" > ", " >= "),
    (" && ", " || "),
    (" || ", " && "),
];

/// Every single change to a line that must show in an output or in what is accepted.
fn mutations(line: &str) -> Vec<Mutation> {
    let word = line.split_whitespace().next().unwrap_or("");
    if word == "need" {
        let condition = line.rfind(", \"").map_or(line, |end| &line[..end]);
        if condition.trim() == "need true" {
            return Vec::new();
        }
        let mut out = condition_mutations(condition);
        for (_, changed) in &mut out {
            changed.push_str(&line[condition.len()..]);
        }
        out.push(((0, 0), String::new()));
        return out;
    }
    if matches!(word, "op" | "def" | "fact" | "only" | "end" | "else" | "code") {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut put = |range: std::ops::Range<usize>, new: &str| {
        let before = &line[..=range.start.min(line.len() - 1)];
        let words = before.split_whitespace().count();
        let place = range.start - before.rfind(' ').unwrap_or(0).min(range.start);
        let mut changed = line.to_owned();
        changed.replace_range(range, new);
        out.push(((words, place), changed));
    };
    // The numbers of the inputs are the slack of buffers.
    if word != "in" {
        for range in numbers(line) {
            let next = line[range.clone()].parse::<u128>().map_or(1, |n| n + 1);
            put(range, &next.to_string());
        }
    }
    let signature = matches!(word, "in" | "out" | "branch" | "fn" | "native");
    for (i, (old, new)) in SWAPS.into_iter().enumerate() {
        for (at, _) in line.match_indices(old) {
            let end = at + old.len();
            let whole = line[end..].chars().next().is_none_or(|c| !c.is_alphanumeric() && c != '_');
            let applies = if i >= WORDS {
                signature && (whole || old.ends_with('('))
            } else if old == "if(" {
                word != "in" && !line[..at].ends_with(|c: char| c.is_alphanumeric())
            } else {
                word != "in"
            };
            if applies {
                put(at..end, new);
            }
        }
    }
    let end = line.len();
    if matches!(word, "out" | "branch") {
        if !line.contains("; ap ") {
            put(end..end, " ; ap 1");
        }
        if !line.contains("; cost ") {
            put(end..end, " ; cost 1");
        }
    } else if !matches!(word, "in" | "when" | "each" | "pad" | "fn" | "native") {
        put(0..end, "");
    }
    out
}

/// Changes one number, operator or comparison of a condition.
fn condition_mutations(line: &str) -> Vec<Mutation> {
    let mut out = Vec::new();
    let mut put = |range: std::ops::Range<usize>, new: &str| {
        let mut changed = line.to_owned();
        changed.replace_range(range.clone(), new);
        // Places in different copies of a line are told apart by their distance from the end.
        out.push(((1, line.len() - range.start), changed));
    };
    for range in numbers(line) {
        if let Ok(n) = line[range.clone()].parse::<u128>() {
            put(range, &(n + 1).to_string());
        }
    }
    for (old, new) in SWAPS[..WORDS].iter().chain(&CONDITIONS) {
        for (at, _) in line.match_indices(old) {
            put(at..at + old.len(), new);
        }
    }
    out
}

/// Tries every mutation. A line of a `for` block is mutated in each of its copies, and a change
/// counts as caught if a copy exposes it: the others may not use that part of the line.
fn mutate(cases: &[Case], declarations: &Declarations) -> Result<usize> {
    let shipped = Descriptions::read(TEXT).map_err(|e| anyhow!(e))?;
    let texts = texts()?;
    // The operations whose requirements a function decides, also through other functions.
    let dependents = |name: &str| {
        let mut names = vec![name.to_owned()];
        let mut operations = BTreeSet::new();
        let mut next = 0;
        while let Some(name) = names.get(next).cloned() {
            next += 1;
            for lines in &texts {
                let mut words = lines[0].1.split([' ', '(']);
                let (kind, user) = (words.next().unwrap_or(""), words.next().unwrap_or(""));
                let decides = |l: &str| l.trim_start().starts_with("need ") || kind == "fn";
                if user == name || !lines.iter().any(|(_, l)| decides(l) && calls(l, &name)) {
                    continue;
                }
                if kind == "op" {
                    operations.insert(user.to_owned());
                } else if !names.iter().any(|n| n == user) {
                    names.push(user.to_owned());
                }
            }
        }
        operations
    };
    let mut places: BTreeMap<(usize, usize, usize, usize), Option<String>> = BTreeMap::new();
    let mut total = 0;
    for lines in &texts {
        let head = &lines[0].1;
        let name = head.split_whitespace().nth(1).and_then(|w| w.split('(').next()).unwrap_or("");
        let related = if head.starts_with("fn ") {
            dependents(name)
        } else {
            BTreeSet::from([name.to_owned()])
        };
        for (i, (number, line)) in lines.iter().enumerate() {
            for (kind, ((word, place), changed)) in mutations(line).into_iter().enumerate() {
                total += 1;
                let mut text: Vec<_> = lines.iter().map(|(_, line)| line.as_str()).collect();
                text[i] = &changed;
                let mut mutant = shipped.clone();
                let mut exposed = mutant.replace(&text.join("\n")).is_err();
                for case in cases {
                    if exposed {
                        break;
                    }
                    if !head.starts_with("op ") || case.generics.contains(name) {
                        exposed = case.difference(&mutant)?.is_some();
                    }
                }
                if !exposed && (head.starts_with("fn ") || line.trim_start().starts_with("need ")) {
                    exposed = related.iter().any(|op| declarations.exposes(&mutant, op));
                }
                let kind = if place == 0 && word == 0 { kind } else { 0 };
                let site = places
                    .entry((*number, word, place, kind))
                    .or_insert_with(|| Some(format!("{name}: `{line}` -> `{changed}`")));
                if exposed {
                    *site = None;
                }
            }
        }
    }
    let survivors: Vec<_> =
        places.iter().filter_map(|(key, site)| Some((key.0, site.as_ref()?))).collect();
    for (number, survivor) in &survivors {
        println!("NOT CAUGHT line {number} {survivor}");
    }
    println!(
        "descriptions: {total} mutants of {} places, {} places not caught",
        places.len(),
        survivors.len()
    );
    Ok(survivors.len())
}

/// Compares the shipped descriptions with upstream. Returns the number of failures.
pub fn run(
    corpus: &Path,
    extra: &[PathBuf],
    refused: &[PathBuf],
    mutants: bool,
    haskell: Option<(&Path, &Path)>,
) -> Result<usize> {
    let shipped = Descriptions::read(TEXT).map_err(|e| anyhow!(e))?;
    let mut paths: Vec<_> = programs(corpus)?.iter().map(|d| d.join(SIERRA_JSON)).collect();
    paths.extend(extra.iter().chain(refused).cloned());
    let mut cases = Vec::new();
    let mut failures = 0;
    let mut instances: BTreeMap<String, usize> = BTreeMap::new();
    for path in &paths {
        let case =
            Case::read(path, refused.contains(path)).with_context(|| path.display().to_string())?;
        if let Some(why) = case.difference(&shipped)? {
            println!("FAIL {}: {why}", case.name);
            failures += 1;
        }
        for operation in case.operations.iter().flatten() {
            *instances.entry(operation.generic.clone()).or_default() += 1;
        }
        if mutants {
            cases.push(case);
        }
    }
    let unused: Vec<_> = shipped
        .ids()
        .filter(|(id, extension)| !extension && !instances.contains_key(*id))
        .map(|(id, _)| id)
        .collect();
    if !unused.is_empty() {
        println!("FAIL no instance of {}", unused.join(", "));
        failures += 1;
    }
    println!(
        "descriptions: {} programs, {} operations, {} instances compared, {failures} failures",
        paths.len(),
        instances.len(),
        instances.values().sum::<usize>()
    );
    let declarations = Declarations::generate(&shipped)?;
    failures += declarations.compare(&shipped, haskell)?;
    cases.sort_by_key(|case| case.program.statements.len());
    Ok(if mutants { failures + mutate(&cases, &declarations)? } else { failures })
}
