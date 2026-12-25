//! The question whether a rule is wrong, for an SMT solver.
//!
//! It is about one use with its types and constants: is there an input that gets to the last line, and
//! for which the rule gives another branch or another result than the operation?

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context, Result, bail, ensure};
use num_bigint::BigInt;

use super::number::{Sign, Term, Way, When, ways};
use super::text::{Arg, Num, Rule, Shape, Then, Word};
use super::{Info, Types, Use};
use crate::smt::{all, number};

/// A way that a calculation can go: when it does, the branch and the results.
struct Case {
    when: String,
    branch: usize,
    outs: Vec<String>,
}

fn term(t: &Term, args: &[String]) -> Result<String> {
    Ok(match t {
        Term::Operand(i) => args.get(*i).context("an operand is missing")?.clone(),
        Term::Is(n) => number(n),
        Term::Pair(sign, a, b) => {
            let sign = match sign {
                Sign::Add => "+",
                Sign::Sub => "-",
                Sign::Mul => "*",
                Sign::Div => "div",
                Sign::Rem => "mod",
                Sign::And | Sign::Xor | Sign::Or => {
                    bail!("the question has no form for operations on bits")
                }
            };
            format!("({sign} {} {})", term(a, args)?, term(b, args)?)
        }
    })
}

/// The ways of an operation on these operands. The conditions exclude each other.
fn cases(name: &str, fits: Option<&(BigInt, BigInt)>, args: &[String]) -> Result<Vec<Case>> {
    let table: Vec<Way> =
        ways(name, fits).with_context(|| format!("the question has no form for {name}"))?;
    let mut before: Vec<String> = Vec::new();
    let mut out = Vec::new();
    for way in table {
        let holds = match &way.when {
            When::Always => "true".to_owned(),
            When::Less(a, b) => format!("(< {} {})", term(a, args)?, term(b, args)?),
            When::Equal(a, b) => format!("(= {} {})", term(a, args)?, term(b, args)?),
            When::Within(a, lo, hi) => {
                format!("(<= {} {} {})", number(lo), term(a, args)?, number(hi))
            }
        };
        let mut parts = before.clone();
        parts.push(holds.clone());
        before.push(format!("(not {holds})"));
        let outs = way.outs.iter().map(|t| term(t, args)).collect::<Result<_>>()?;
        out.push(Case { when: all("and", "true", &parts), branch: way.branch, outs });
    }
    Ok(out)
}

/// The range of the first result of an operation.
pub(super) fn fits<'t>(info: &Info, types: &'t Types) -> Option<&'t (BigInt, BigInt)> {
    let outs = info.outs.first()?;
    types.ranges.get(outs.get(types.lead(outs))?)
}

/// The names of a rule in the question.
struct Names<'a> {
    of: &'a Use,
    values: BTreeMap<u32, String>,
    /// Results of new operations.
    made: BTreeMap<String, String>,
}

impl Names<'_> {
    fn value(&self, x: u32) -> Result<String> {
        match self.of.constants.get(&x) {
            Some(n) => Ok(number(n)),
            None => self.values.get(&x).cloned().context("a value of the rule has no source"),
        }
    }

    fn number(&self, n: &Num) -> Result<BigInt> {
        Ok(match n {
            Num::Is(n) => n.clone(),
            Num::Of(name) => {
                let constant = self.of.names.get(name).and_then(|v| self.of.constants.get(&v.0));
                constant.with_context(|| format!("the question has no form for {name}"))?.clone()
            }
            Num::Pair(sign @ ('+' | '-' | '*'), a, b) => {
                let (a, b) = (self.number(a)?, self.number(b)?);
                match sign {
                    '+' => a + b,
                    '-' => a - b,
                    _ => a * b,
                }
            }
            _ => bail!("the question has no form for a computed number of the rule"),
        })
    }

    fn arg(&self, arg: &Arg) -> Result<String> {
        match arg {
            Arg::Number(n) => Ok(number(&self.number(n)?)),
            Arg::One(name) => match (self.made.get(name), self.of.names.get(name)) {
                (Some(made), _) => Ok(made.clone()),
                (None, Some((x, _))) => self.value(*x),
                _ => bail!("{name} has no value"),
            },
            Arg::Rest(name) => bail!("the question has no form for *{name}"),
        }
    }

    fn args(&self, args: &[Arg]) -> Result<Vec<String>> {
        args.iter().map(|a| self.arg(a)).collect()
    }

    fn cases(&self, shape: &Shape) -> Result<Vec<Case>> {
        let Word::Is(name) = &shape.op else { bail!("an open operation") };
        // The types of a new operation are not known here, and only a few need them.
        cases(name, None, &self.args(&shape.args)?)
    }
}

/// What the rule says that the operation does.
fn claims(rule: &Rule, names: &mut Names<'_>) -> Result<Vec<Case>> {
    for (name, shape) in &rule.with {
        let made = names.cases(shape)?;
        let [Case { outs, .. }] = made.as_slice() else { bail!("{name} has several cases") };
        let [out] = outs.as_slice() else { bail!("{name} is not one result") };
        names.made.insert(name.clone(), out.clone());
    }
    match &rule.then {
        Then::Known(arm) => {
            let Word::Is(branch) = arm.branch else { bail!("an open branch") };
            let outs = names.args(&arm.outs)?;
            Ok(vec![Case { when: "true".into(), branch, outs }])
        }
        Then::Compute => bail!("every operand is a constant, and the run has the answer"),
        Then::Op(shape, arms) => names
            .cases(shape)?
            .into_iter()
            .map(|case| {
                let arm = arms.iter().find(|a| a.0.branch == Word::Is(case.branch));
                let (_, to) = arm.context("a branch without a goal")?;
                let Word::Is(branch) = to.branch else { bail!("an open branch") };
                Ok(Case { branch, ..case })
            })
            .collect(),
    }
}

/// The conditions on an input for which the rule is wrong. `inputs` are the values that no line makes, with
/// their types. Input `i` is called `xi`.
pub(in crate::engine) fn question(
    rule: &Rule,
    of: &Use,
    types: &Types,
    inputs: &[(u32, u64)],
) -> Result<String> {
    let mut out = String::new();
    let mut names = Names { of, values: BTreeMap::new(), made: BTreeMap::new() };
    for (i, (x, t)) in inputs.iter().enumerate() {
        let (lo, hi) = types.ranges.get(t).context("an input that is no number")?;
        let _ = writeln!(out, "(declare-const x{i} Int)");
        let _ = writeln!(out, "(assert (<= {} x{i} {}))", number(lo), number(hi));
        names.values.insert(*x, format!("x{i}"));
    }
    let (last, given) = of.steps.split_last().context("an empty use")?;
    let mut found = Vec::new();
    for (k, step) in of.steps.iter().enumerate() {
        let info = &step.info;
        let lead = types.lead(&info.params);
        let args = step.args[lead..].iter().map(|x| names.value(*x)).collect::<Result<Vec<_>>>()?;
        for (arg, t) in args.iter().zip(&info.params[lead..]) {
            if types.positive.contains_key(t) {
                let _ = writeln!(out, "(assert (not (= {arg} 0)))");
            }
        }
        let all = cases(&info.name, fits(info, types), &args)?;
        if k == given.len() {
            found = all;
            break;
        }
        let taken = step.branch.context("a line without a branch")?;
        let way = all.into_iter().find(|c| c.branch == taken).context("no such branch")?;
        let _ = writeln!(out, "(assert {})", way.when);
        let results = &step.outs[taken][types.lead(&info.outs[taken])..];
        ensure!(results.len() == way.outs.len(), "{} has other results", info.name);
        for (j, (x, text)) in results.iter().zip(&way.outs).enumerate() {
            let _ = writeln!(out, "(define-fun y{k}_{j} () Int {text})");
            names.values.entry(*x).or_insert_with(|| format!("y{k}_{j}"));
        }
    }
    let says = claims(rule, &mut names)?;
    let mut wrong = Vec::new();
    for (a, b) in found.iter().flat_map(|a| says.iter().map(move |b| (a, b))) {
        let mut parts = vec![a.when.clone(), b.when.clone()];
        if a.branch == b.branch {
            ensure!(a.outs.len() == b.outs.len(), "{} has other results", last.info.name);
            let differ = a.outs.iter().zip(&b.outs).map(|(x, y)| format!("(not (= {x} {y}))"));
            parts.push(all("or", "false", &differ.collect::<Vec<_>>()));
        }
        wrong.push(all("and", "true", &parts));
    }
    let _ = writeln!(out, "(assert {})", all("or", "false", &wrong));
    Ok(out)
}
