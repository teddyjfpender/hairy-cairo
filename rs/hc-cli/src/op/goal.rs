//! The Lean file of an operation: its code, its meaning and the goal that connects them.
//!
//! `HairyCairoSpec.Refine.Operation` defines the goal and reduces it to arithmetic. For code that
//! only adds, the tactic `operation_linear` also finishes the proof. For other code the file ends
//! where the engineer has to go on.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use hc_casm::{Body, CellRef, DerefOrImm, Operation, Register, ResOperand};
use hc_compile::describe::Descriptions;
use hc_compile::describe::meaning::{LeanMeaning, Meaning, Row};
use hc_compile::expression::{ApChange, CellExpr, CellOperator};
use num_bigint::BigInt;

use super::check::Branch;
use super::document::stem;
use super::harness::Harness;
use super::inputs::{Argument, Inputs, Outputs};
use super::lean::{Lean, STATEMENT};
use crate::scratch::Scratch;

type Ranges = std::collections::BTreeMap<String, (BigInt, BigInt)>;

/// A goal as Lean text.
#[derive(Debug, Clone)]
pub(super) struct Goal {
    /// Everything up to the goal.
    head: String,
    /// The start of a proof, up to the arithmetic.
    start: String,
}

const PROOF: &str = "  operation_linear\n";

fn cell(c: CellRef) -> String {
    let register = if c.register == Register::Ap { "ap" } else { "fp" };
    format!("⟨.{register}, {}⟩", c.offset)
}

fn operand(b: &DerefOrImm) -> String {
    match b {
        DerefOrImm::Deref(c) => format!("(.deref {})", cell(*c)),
        DerefOrImm::Imm(n) => format!("(.imm ({n}))"),
    }
}

fn result(r: &ResOperand) -> String {
    match r {
        ResOperand::Deref(c) => format!("(.deref {})", cell(*c)),
        ResOperand::DoubleDeref(c, k) => format!("(.doubleDeref {} ({k}))", cell(*c)),
        ResOperand::Imm(n) => format!("(.imm ({n}))"),
        ResOperand::BinOp(op, a, b) => {
            let op = match op {
                Operation::Add => "add",
                Operation::Mul => "mul",
            };
            format!("(.binOp .{op} {} {})", cell(*a), operand(b))
        }
    }
}

fn output(e: &CellExpr) -> Result<String> {
    Ok(match e {
        CellExpr::Deref(c) => format!(".deref {}", cell(*c)),
        CellExpr::Imm(n) => format!(".imm ({n})"),
        CellExpr::BinOp(op, a, b) => {
            let op = match op {
                CellOperator::Add => "add",
                CellOperator::Sub => "sub",
                CellOperator::Mul => "mul",
                CellOperator::Div => bail!("the goal has no form for a deferred quotient"),
            };
            format!(".binOp .{op} {} {}", cell(*a), operand(b))
        }
        CellExpr::DoubleDeref(..) => bail!("the goal has no form for an output behind a pointer"),
    })
}

/// The code as Lean, and for every branch the exits that lead to it.
fn code(h: &Harness, targets: &[usize]) -> Result<(String, Vec<Vec<String>>)> {
    let end = h.compiled.statements[0].end;
    let mut exits: Vec<Vec<String>> = targets
        .iter()
        .map(|t| if *t == end { vec![".fallthrough".into()] } else { vec![] })
        .collect();
    let mut lines = Vec::new();
    for (pc, i) in h.code() {
        let body = match &i.body {
            Body::AssertEq(a, r) => format!(".assertEq {} {}", cell(*a), result(r)),
            Body::AddAp(r) => format!(".addAp {}", result(r)),
            Body::Jnz { condition, target } => {
                format!(".jnz {} {}", operand(target), cell(*condition))
            }
            Body::Jump { relative: true, target } => format!(".jump {} true", operand(target)),
            _ => bail!("the goal has no form for this instruction"),
        };
        if let Body::Jnz { target: DerefOrImm::Imm(n), .. }
        | Body::Jump { target: DerefOrImm::Imm(n), .. } = &i.body
        {
            let to = BigInt::from(pc) + n;
            let branch = targets.iter().position(|t| *t != end && BigInt::from(*t) == to);
            if let Some(b) = branch {
                exits[b].push(format!(".jump {pc} ({n})"));
            }
        }
        lines.push(format!("  ⟨{body}, {}⟩", i.inc_ap));
    }
    Ok((format!("[\n{}]", lines.join(",\n")), exits))
}

/// Writes the goal. An error says why there is none, with a line if one is to blame.
pub(super) fn goal(
    h: &Harness,
    inputs: &Inputs,
    branches: &[Branch],
    meaning: &Meaning,
    ds: &Descriptions,
    ranges: &Ranges,
) -> std::result::Result<Goal, (Option<usize>, String)> {
    let labels: Vec<&str> = branches.iter().map(|b| b.label).collect();
    let lean = meaning
        .lean(ds, inputs.generics(), &inputs.input_names(), ranges, &labels)
        .map_err(|(line, why)| (Some(line), why))?;
    text(h, inputs, branches, &lean).map_err(|e| (None, e.to_string()))
}

/// Where the arguments are.
struct Frame {
    depth: usize,
    /// The offset of the range-check pointer from `fp`.
    pointer: Option<i64>,
    cells: Vec<String>,
}

fn frame(inputs: &Inputs) -> Result<Frame> {
    // The arguments end just below the return address.
    let (mut pointer, mut cells) = (None, Vec::new());
    let sizes = inputs.arguments.iter().map(|a| match a {
        Argument::Builtin(_) => 1,
        Argument::Cells { count, .. } => *count,
    });
    let depth = 2 + sizes.sum::<usize>();
    let mut at = -i64::try_from(depth)?;
    for a in &inputs.arguments {
        match a {
            Argument::Builtin(name) if name == "RangeCheck" && pointer.is_none() => {
                pointer = Some(at);
                at += 1;
            }
            Argument::Builtin(name) => bail!("the goal has no form for the builtin {name}"),
            Argument::Cells { count, .. } => {
                for _ in 0..*count {
                    cells.push(format!("⟨.fp, {at}⟩"));
                    at += 1;
                }
            }
        }
    }
    Ok(Frame { depth, pointer, cells })
}

fn text(h: &Harness, inputs: &Inputs, branches: &[Branch], meaning: &LeanMeaning) -> Result<Goal> {
    let statement = &h.compiled.statements[0];
    let targets: Vec<_> =
        statement.branches.iter().map(|b| h.compiled.statements[b.target].start).collect();
    let (code, exits) = code(h, &targets)?;
    let Frame { depth, pointer, cells } = frame(inputs)?;
    let mut out = String::new();
    let words: Vec<_> = h.compiled.bytecode[..h.compiled.statements[0].end]
        .iter()
        .map(ToString::to_string)
        .collect();
    let _ = write!(out, "/-- The emitted instructions. -/\ndef code : List Instr := {code}\n\n");
    let _ = write!(
        out,
        "-- They assemble to the words that both backends emit.\n\
         example : wordsOf code = [{}] := by decide\n\n",
        words.join(", ")
    );
    let mut ways = Vec::new();
    for (((branch, info), exits), builtins) in
        branches.iter().zip(&statement.branches).zip(&exits).zip(&h.builtins)
    {
        let ApChange::Known(ap) = info.ap_change else { bail!("a branch without an ap change") };
        let refs = info.refs.iter().enumerate().filter(|(i, _)| !builtins.contains(i));
        let next = match (pointer, builtins.first()) {
            (Some(_), Some(i)) => output(info.refs[*i].first().context("an empty pointer")?)?,
            (None, None) => ".deref ⟨.fp, -1⟩".to_owned(),
            _ => bail!("the goal needs the range-check pointer as input and output"),
        };
        let outs = refs.flat_map(|(_, r)| r).map(output).collect::<Result<Vec<_>>>()?;
        ways.push(format!(
            "    -- {}\n    ⟨[{}], {ap}, {}, {}, {next}, [{}]⟩",
            branch.name(),
            exits.join(", "),
            branch.steps[1],
            branch.checks,
            outs.join(", ")
        ));
    }
    let rc = pointer.unwrap_or(-1);
    let _ = write!(
        out,
        "/-- The code with its branches: exits, `ap` change, steps, range checks, the \
         range-check pointer and the other outputs. -/\n\
         def impl : Impl where\n  code := code\n  ways := [\n{}]\n  rc := ⟨.fp, {rc}⟩\n  \
         ins := [{}]\n  depth := {depth}\n\n",
        ways.join(",\n"),
        cells.join(", ")
    );
    let names = inputs.cell_names();
    let quoted: Vec<_> = names.iter().map(|n| format!("«{n}»")).collect();
    let list = quoted.join(", ");
    let mut given = inputs.lean_ranges(&quoted);
    given.extend(meaning.given.iter().cloned());
    let given = if given.is_empty() { "True".into() } else { given.join(" ∧\n      ") };
    let _ = write!(
        out,
        "/-- The meaning: which inputs there are, and what each branch returns. -/\n\
         def meaning : Meaning where\n  given\n    | [{list}] =>\n      {given}\n    \
         | _ => False\n  result\n"
    );
    for (b, rows) in meaning.branches.iter().enumerate() {
        let Some(Row { cells: n, .. }) = rows.first() else { continue };
        if rows.iter().any(|row| row.cells != *n) {
            bail!("two `take` rules of a branch have different numbers of outputs");
        }
        let outs: Vec<_> = (0..*n).map(|i| format!("out{i}")).collect();
        let types = Outputs::new(h, b)?;
        let row = |row: &Row| {
            let all: Vec<_> =
                [row.holds.clone()].into_iter().chain(types.lean(&row.owed)).collect();
            if all.len() == 1 { all[0].clone() } else { format!("({})", all.join(" ∧ ")) }
        };
        let rows: Vec<_> = rows.iter().map(row).collect();
        let _ = writeln!(
            out,
            "    | [{list}], {b}, [{}] =>\n      {}",
            outs.join(", "),
            rows.join(" ∨\n      ")
        );
    }
    let _ = write!(
        out,
        "    | _, _, _ => False\n\n\
         /-- What must be proved. -/\ndef Goal : Prop := Computes impl meaning\n"
    );
    let start = format!(
        "theorem proof : Goal := by\n  \
         refine Computes.of_tree (by decide) (by operation_tree) fun xs v given ins => ?_\n  \
         match xs, given with\n  | [{list}], given =>\n  \
         operation_facts [code, impl, meaning] at given ins\n"
    );
    Ok(Goal { head: out, start })
}

/// What every Lean file opens.
const OPEN: &str = "open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Operation\n";

/// What came of a goal.
pub(super) enum Attempt {
    /// This proof holds.
    Holds(String),
    /// The automatic proof does not get through. What Lean says about it.
    Open(String),
}

/// The first and the last line of what `hc op` writes before a proof.
const FIRST: &str = "/-- The emitted instructions. -/";
const LAST: &str = "def Goal : Prop := Computes impl meaning";

/// What an engineer wrote, and the generated text around it that is no longer like today's.
struct Written {
    /// With an empty line for each line left out, so that the others keep their numbers.
    proof: String,
    stale: bool,
}

/// Takes the generated text out of a finished file. The proof has to be about the goal of today,
/// so this text is written again and never read. `head` is the goal of today. A file with only the
/// proof stays as it is.
fn written(text: &str, head: &str) -> Written {
    let lines: Vec<&str> = text.lines().collect();
    let first = lines.iter().position(|l| l.trim_end() == FIRST);
    let last = lines.iter().position(|l| l.trim_end() == LAST);
    let (Some(first), Some(last)) = (first, last) else {
        return Written { proof: text.to_owned(), stale: false };
    };
    let own = |l: &&str| !l.trim().is_empty();
    let old = lines[first..=last].iter().map(|l| l.trim_end());
    let stale = !old.eq(head.trim_end().lines().map(str::trim_end));
    let end = lines.iter().rposition(own).filter(|i| lines[*i].trim_end() == "end Operation");
    let mut proof = String::new();
    for (i, line) in lines.iter().enumerate() {
        // The imports of the engineer are above the generated text.
        if i > last && Some(i) != end || i < first && line.starts_with("import ") {
            proof.push_str(line);
        }
        proof.push('\n');
    }
    Written { proof, stale }
}

/// A proof by hand and where it is.
pub(super) struct Supplied {
    pub(super) path: PathBuf,
    pub(super) text: String,
}

impl Goal {
    /// The file, with an accepted proof or the start of one in a comment. A supplied proof may
    /// import more of the specification.
    pub(super) fn file(&self, name: &str, proof: Option<&str>) -> String {
        let title = if proof.is_some() {
            "Lean checks the proof at the end. It says that no run which leaves the code has a wrong \
             result, for\nevery input that `meaning` allows and whatever the prover writes. It does \
             not say that each input has\nsuch a run, and nothing about an output marked `owed(..)`. \
             The arguments\nare in the parameter cells of a function. No certificate uses it."
        } else {
            "Nothing here is proved. `Goal` says what must be proved. The comment at the end starts \
             a proof."
        };
        let start = format!(
            "/- `trace_state` shows the arithmetic that is left.\n\n{}  trace_state\n-/\n",
            self.start
        );
        let (imports, end) = parts(proof.unwrap_or(&start));
        let head = format!(
            "import HairyCairoSpec.Refine.Operation\n{imports}\n{OPEN}\n/-! # `{name}`\n\n\
             Written by `hc op`. {title}\n-/\n\nnamespace Operation\n\n{}\n",
            self.head,
        );
        head + &end + "\n\nend Operation\n"
    }

    /// The proof as a module of its own, up to the proof and from there on. The statement is in another
    /// module, so nothing in the proof can change what the statement means.
    fn module(proof: &str) -> (String, String) {
        let (imports, end) = parts(proof);
        let head = format!("import {STATEMENT}\n{imports}\n{OPEN}\nnamespace Operation\n\n");
        (head, end + "\n\nend Operation\n")
    }

    /// Lets Lean check the goal, and then the supplied or the automatic proof. A supplied proof
    /// that does not hold is an error with the lines of its file.
    pub(super) fn prove(
        &self,
        name: &str,
        supplied: Option<&Supplied>,
        spec: &Path,
        dir: &Path,
    ) -> Result<Attempt> {
        // Code in a proof runs while Lean reads it. What it writes here must not reach the next operation.
        let own = Scratch::new(dir)?;
        let lean = Lean::new(spec, &own.path(""))?;
        let goal = &format!("{}.lean", stem(name));
        let (stated, out) = lean.compile(STATEMENT, &self.file(name, None))?;
        ensure!(
            stated,
            "Lean refuses the goal: {}",
            lean.located(&out, STATEMENT, usize::MAX, goal, goal)
        );
        let Written { proof, stale } = supplied.map_or_else(
            || Written { proof: format!("{}{PROOF}", self.start), stale: false },
            |by_hand| written(&by_hand.text, &self.head),
        );
        let (head, end) = Self::module(&proof);
        let refusal =
            lean.refusal("HcProof", &(head.clone() + &end), "Operation.Goal", "Operation.proof")?;
        let Some(out) = refusal else { return Ok(Attempt::Holds(proof)) };
        let shown =
            supplied.map_or_else(|| "the automatic proof".into(), |p| p.path.display().to_string());
        let out = lean.located(&out, "HcProof", head.lines().count(), goal, &shown);
        let note = if stale {
            " The code or the meaning in this file is not that of today. The proof was checked against \
             today's."
        } else {
            ""
        };
        ensure!(supplied.is_none(), "Lean refuses the supplied proof.{note} It says: {out}");
        Ok(Attempt::Open(out))
    }
}

/// The imports of a proof, and the rest with its own line numbers.
fn parts(proof: &str) -> (String, String) {
    let (mut imports, mut end) = (String::new(), Vec::new());
    for line in proof.lines() {
        let import = line.starts_with("import ");
        if import {
            let _ = writeln!(imports, "{line}");
        }
        // An empty line keeps the numbers of the others.
        end.push(if import { "" } else { line });
    }
    (imports, end.join("\n").trim_end().to_owned())
}

#[cfg(test)]
mod tests {
    use super::{Goal, written};

    #[test]
    fn a_finished_file_gives_its_proof() {
        let head = "/-- The emitted instructions. -/\ndef code := 1\n\n/-- What must be proved. -/\n\
                    def Goal : Prop := Computes impl meaning\n";
        let goal = Goal { head: head.into(), start: "theorem proof : Goal := by\n".into() };
        let proof = "import Other\n\ntheorem proof : Goal := by\n  exact h\n";
        let file = goal.file("x", Some(proof));
        let back = written(&file, head);
        assert!(!back.stale);
        let at = |text: &str| text.lines().position(|l| l == "  exact h");
        assert_eq!(at(&back.proof), at(&file));
        assert!(!back.proof.contains("Goal : Prop") && !back.proof.contains("end Operation"));
        assert!(back.proof.contains("import Other\n"));
        // Another code in the file is not the code that is proved.
        assert!(written(&file.replace(":= 1", ":= 2"), head).stale);
        // A file with only the proof is that.
        assert_eq!(written(proof, head).proof, proof);
    }

    #[test]
    fn a_proof_keeps_the_numbers_of_its_lines() {
        let proof = "import HairyCairoSpec.Lemmas\n\ntheorem proof : Goal :=\n  wrong\n";
        let (head, end) = Goal::module(proof);
        assert!(head.starts_with("import HcStatement\nimport HairyCairoSpec.Lemmas\n"));
        assert_eq!(end.lines().position(|l| l == "  wrong"), Some(3));
        let goal = Goal { head: "def Goal : Prop := True\n".into(), start: String::new() };
        let text = goal.file("x", Some(proof));
        assert!(
            text.starts_with(
                "import HairyCairoSpec.Refine.Operation\nimport HairyCairoSpec.Lemmas\n"
            )
        );
    }
}
