//! The Lean file of an operation: its code, its meaning and the goal that connects them.
//!
//! `HairyCairoSpec.Refine.Operation` defines the goal and reduces it to arithmetic. For code that
//! only adds, the tactic `operation_linear` also finishes the proof. For other code the file ends
//! where the engineer has to go on.

use std::fmt::Write as _;
use std::path::Path;
use std::process::Command as Process;

use anyhow::{Context, Result, bail, ensure};
use hc_casm::{Body, CellRef, DerefOrImm, Operation, Register, ResOperand};
use hc_compile::describe::Descriptions;
use hc_compile::describe::meaning::{LeanMeaning, Meaning};
use hc_compile::expression::{ApChange, CellExpr, CellOperator};
use num_bigint::BigInt;

use super::check::Branch;
use super::harness::Harness;
use super::inputs::{Argument, Inputs};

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
const AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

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
        .lean(ds, inputs.generics(), ranges, &labels)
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
        let Some((n, _)) = rows.first() else { continue };
        if rows.iter().any(|(m, _)| m != n) {
            bail!("two `take` rules of a branch have different numbers of outputs");
        }
        let outs: Vec<_> = (0..*n).map(|i| format!("out{i}")).collect();
        let rows: Vec<_> = rows.iter().map(|(_, p)| p.as_str()).collect();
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

impl Goal {
    /// The file, with an accepted proof or the start of one in a comment. A supplied proof may
    /// import more of the specification.
    pub(super) fn file(&self, name: &str, proof: Option<&str>) -> String {
        let title = if proof.is_some() {
            "Lean checks the proof at the end. It says that no run which leaves the code has a wrong \
             result, whatever the prover\nwrites, for the inputs in `meaning`. It does not say that \
             each input has a run. The arguments are in the parameter\ncells of a function. No \
             certificate uses it."
        } else {
            "Nothing here is proved. `Goal` says what must be proved. The comment at the end starts \
             a proof."
        };
        let start = format!(
            "/- `trace_state` shows the arithmetic that is left.\n\n{}  trace_state\n-/\n",
            self.start
        );
        let (imports, end): (Vec<_>, Vec<_>) =
            proof.unwrap_or(&start).lines().partition(|l| l.starts_with("import "));
        let mut imports = imports.join("\n");
        if !imports.is_empty() {
            imports.push('\n');
        }
        format!(
            "import HairyCairoSpec.Refine.Operation\n{imports}\n{OPEN}\n/-! # `{name}`\n\n\
             Written by `hc op`. {title}\n-/\n\nnamespace Operation\n\n{}\n{}\n\nend Operation\n",
            self.head,
            end.join("\n").trim()
        )
    }

    /// Lets Lean check the goal, and then the supplied or the automatic proof. Returns the proof
    /// if it holds. A supplied proof that does not hold is an error.
    pub(super) fn prove(
        &self,
        name: &str,
        supplied: Option<&str>,
        spec: &Path,
        dir: &Path,
    ) -> Result<Option<String>> {
        let check = |text: String| -> Result<(bool, String)> {
            let path = dir.join("Goal.lean");
            std::fs::write(&path, text)?;
            let spec = std::fs::canonicalize(spec)
                .with_context(|| format!("no Lean project at {}", spec.display()))?;
            let mut lake = Process::new("lake");
            lake.current_dir(spec).args(["env", "lean"]).arg(std::path::absolute(&path)?);
            let done = lake.output().context("running lake")?;
            Ok((done.status.success(), String::from_utf8_lossy(&done.stdout).into_owned()))
        };
        let first = |out: &str| out.lines().take(12).collect::<Vec<_>>().join("\n");
        let (stated, out) = check(self.file(name, None))?;
        ensure!(stated, "Lean refuses the goal: {}", first(&out));
        let proof = supplied.map_or_else(|| format!("{}{PROOF}", self.start), str::to_owned);
        // The proof must be one of this goal, and Lean names its axioms, `sorryAx` among them.
        let file = self.file(name, Some(&proof));
        let answer = unused(&file);
        let end = format!(
            "\ntheorem {answer} : Operation.Goal := Operation.proof\n#print axioms {answer}\n"
        );
        let (holds, out) = check(file + &end)?;
        let trusted = trusted(&out, &answer);
        ensure!(
            supplied.is_none() || (holds && trusted),
            "Lean refuses the supplied proof: {}",
            first(&out)
        );
        Ok((holds && trusted).then_some(proof))
    }
}

/// A name that is not in the text.
fn unused(text: &str) -> String {
    let mut name = "answer".to_owned();
    while text.contains(&name) {
        name.push('_');
    }
    name
}

/// Whether Lean says that this theorem needs no axiom but those of Lean. A proof can print the axioms
/// of its lemmas too, and these say nothing about the theorem.
fn trusted(said: &str, theorem: &str) -> bool {
    let Some((_, says)) = said.split_once(&format!("'{theorem}' ")) else { return false };
    if says.starts_with("does not depend on any axioms") {
        return true;
    }
    let list = says.strip_prefix("depends on axioms: [").and_then(|list| list.split_once(']'));
    list.is_some_and(|(axioms, _)| axioms.split(',').all(|a| AXIOMS.contains(&a.trim())))
}

#[cfg(test)]
mod tests {
    use super::{trusted, unused};

    #[test]
    fn only_the_axioms_of_the_proof_count() {
        let lemma = "'lemma' depends on axioms: [propext]\n'other' does not depend on any axioms\n";
        assert!(trusted(
            &format!("{lemma}'answer' depends on axioms: [propext,\n Quot.sound]"),
            "answer"
        ));
        assert!(trusted("'answer' does not depend on any axioms", "answer"));
        assert!(!trusted(
            &format!("{lemma}'answer' depends on axioms: [propext, sorryAx]"),
            "answer"
        ));
        // A file that ends early gets no answer.
        assert!(!trusted(lemma, "answer"));
        assert_eq!(unused("theorem answer : True"), "answer_");
    }
}
