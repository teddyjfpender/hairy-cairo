//! Rewrites of Sierra that a text describes (docs/optimization-lab.md).
//!
//! A rule names operations that have already run, one operation to replace, and conditions on
//! constants and types. Operands match by value, so moves, copies and stores in between do not
//! matter. Results of earlier lines are carried to the place where the rule needs them.
//!
//! Nothing here is trusted. A rule says what an engineer believes, and only the improvement
//! checker decides about each use.

mod equation;
mod names;
mod number;
mod question;
mod scan;
mod sketch;
mod text;

use std::collections::BTreeMap;

use anyhow::{Context, Result, anyhow, bail, ensure};
use hc_compile::describe::{Descriptions, TEXT};
use hc_compile::registry::{Registry, RegistryError};
use hc_sierra::{GenericArg, SierraProgram, TypeId};
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use serde_json::{Value, json};

use super::body::{Body, From, Info, Line, Pass, finish, moves, setup};
use super::emit::{number, ty};
use super::inline::{Costs, Product, valid};
use super::keep::Keep;
pub(super) use equation::Equation;
pub(crate) use names::check;
pub(super) use number::outcome;
pub(super) use question::question;
use scan::{Facts, Place};
pub(super) use scan::{Readers, Scan, Trace, Types, settled};
pub(super) use sketch::{Sketch, sketches};
use text::{Arg, Arm, Num, Order, Shape, Test, Then, TypeArg, Word};
pub(crate) use text::{Rule, read};

/// A place where a rule applies.
#[derive(Clone)]
pub(crate) struct Site {
    /// The line that the rule replaces.
    pub(crate) call: usize,
    /// The earlier lines, with their branches.
    pub(crate) given: Vec<(usize, usize)>,
    bind: Binding,
}

/// What the names of a rule stand for at a site.
#[derive(Clone, Default)]
struct Binding {
    ops: BTreeMap<String, String>,
    branches: BTreeMap<String, usize>,
    types: BTreeMap<String, Vec<GenericArg>>,
    /// Values with their types.
    values: BTreeMap<String, Vec<(u32, u64)>>,
}

/// A value on its way into the replacement.
#[derive(Clone)]
enum Item {
    Value(u32),
    Number(BigInt),
    /// A result of a new operation.
    Made(u64, u64),
}

/// How to place the new values. The later ways cost more and work in more places.
#[derive(Clone, Copy)]
struct Way {
    /// Write constants to memory.
    stored: bool,
    /// Carry values in local cells.
    local: bool,
}

const WAYS: [Way; 3] = [
    Way { stored: false, local: false },
    Way { stored: true, local: false },
    Way { stored: true, local: true },
];

struct Engine<'a> {
    pass: Pass<'a>,
    types: Types,
    rule: &'a Rule,
    way: Way,
    signatures: BTreeMap<u64, Info>,
    input: &'a Value,
    /// A line of `given` with an open branch may have taken different branches on the paths that lead
    /// to the use. Its results are then whatever came from any of them. This finds places. No rewrite can
    /// use it.
    loose: bool,
}

impl Binding {
    /// The names of single values.
    fn single(&self) -> BTreeMap<String, (u32, u64)> {
        let one = |(name, all): (&String, &Vec<_>)| match all.as_slice() {
            [one] => Some((name.clone(), *one)),
            _ => None,
        };
        self.values.iter().filter_map(one).collect()
    }

    fn word(&mut self, word: &Word<String>, is: &str) -> bool {
        match word {
            Word::Is(name) => name == is,
            Word::Any(var) => self.ops.entry(var.clone()).or_insert_with(|| is.into()) == is,
        }
    }

    fn types(&mut self, types: &Types, wanted: &[TypeArg], args: &[GenericArg]) -> bool {
        let mut args = args;
        for t in wanted {
            if let TypeArg::Rest(var) = t {
                let rest = std::mem::take(&mut args);
                return self.types.entry(var.clone()).or_insert_with(|| rest.to_vec()) == rest;
            }
            let Some((first, rest)) = args.split_first() else { return false };
            args = rest;
            let fits = match (t, first) {
                (TypeArg::Any(var), arg) => {
                    let arg = std::slice::from_ref(arg);
                    self.types.entry(var.clone()).or_insert_with(|| arg.to_vec()) == arg
                }
                (TypeArg::Number(n), GenericArg::Value(v)) => n == v,
                (TypeArg::Is(name, inner), GenericArg::Type(t)) => {
                    let Some((is, args)) = types.long.get(&t.0) else { return false };
                    is == name && (inner.is_empty() || self.types(types, inner, args))
                }
                _ => false,
            };
            if !fits {
                return false;
            }
        }
        args.is_empty()
    }

    fn list(&mut self, scan: &Scan, types: &Types, wanted: &[Arg], values: &[(u32, u64)]) -> bool {
        let mut values = values;
        for arg in wanted {
            if let Arg::Rest(var) = arg {
                let rest = std::mem::take(&mut values);
                let known = self.values.entry(var.clone()).or_insert_with(|| rest.to_vec());
                return known.iter().map(|v| v.0).eq(rest.iter().map(|v| v.0));
            }
            let Some((first, rest)) = values.split_first() else { return false };
            values = rest;
            let fits = match arg {
                Arg::Number(n) => {
                    let is = scan.constants.get(&first.0);
                    is.is_some() && self.number(scan, types, n).as_ref() == is
                }
                Arg::One(var) => {
                    self.values.entry(var.clone()).or_insert_with(|| vec![*first])[0].0 == first.0
                }
                Arg::Rest(_) => false,
            };
            if !fits {
                return false;
            }
        }
        values.is_empty()
    }

    /// The range of the type of a value, or of a type.
    fn range<'t>(&self, types: &'t Types, var: &str) -> Option<&'t (BigInt, BigInt)> {
        let t = match (self.values.get(var).map(Vec::as_slice), self.types.get(var)) {
            (Some([(_, t)]), _) => *t,
            (_, Some(args)) => match args.as_slice() {
                [GenericArg::Type(TypeId(t))] => *t,
                _ => return None,
            },
            _ => return None,
        };
        types.ranges.get(&t)
    }

    fn number(&self, scan: &Scan, types: &Types, n: &Num) -> Option<BigInt> {
        Some(match n {
            Num::Is(n) => n.clone(),
            Num::Of(var) => match (self.values.get(var).map(Vec::as_slice), self.types.get(var)) {
                (Some([(x, _)]), _) => scan.constants.get(x)?.clone(),
                (_, Some(args)) => match args.as_slice() {
                    [GenericArg::Value(n)] => n.clone(),
                    _ => return None,
                },
                _ => return None,
            },
            Num::Min(var) => self.range(types, var)?.0.clone(),
            Num::Max(var) => self.range(types, var)?.1.clone(),
            Num::Pair(sign, a, b) => {
                let (a, b) = (self.number(scan, types, a)?, self.number(scan, types, b)?);
                match sign {
                    '+' => a + b,
                    '-' => a - b,
                    '*' => a * b,
                    '^' => a.pow(b.to_u32().filter(|n| *n <= 1024)?),
                    _ if b == BigInt::ZERO => return None,
                    '/' => a / b,
                    _ => a % b,
                }
            }
        })
    }

    fn holds(&self, scan: &Scan, types: &Types, test: &Test) -> bool {
        match test {
            Test::Among(var, names) => self.ops.get(var).is_some_and(|op| names.contains(op)),
            Test::Constant(args) => args.iter().all(|arg| match arg {
                Arg::Number(_) => true,
                Arg::One(var) | Arg::Rest(var) => self
                    .values
                    .get(var)
                    .is_some_and(|all| all.iter().all(|x| scan.constants.contains_key(&x.0))),
            }),
            Test::Compare(a, order, b) => {
                let (Some(a), Some(b)) = (self.number(scan, types, a), self.number(scan, types, b))
                else {
                    return false;
                };
                match order {
                    Order::Less => a < b,
                    Order::AtMost => a <= b,
                    Order::Equal => a == b,
                    Order::Other => a != b,
                }
            }
        }
    }
}

/// What the last lines of a use do on numbers, for a search.
pub(super) fn run(info: &Info, types: &Types, args: &[BigInt]) -> Option<(usize, Vec<BigInt>)> {
    outcome(&info.name, args, question::fits(info, types))
}

/// The values of an operation with their types, without the cursors.
fn typed(types: &Types, params: &[u64], values: &[u32]) -> Vec<(u32, u64)> {
    values.iter().copied().zip(params.iter().copied()).skip(types.lead(params)).collect()
}

/// Match the operands of one shape.
fn fits(
    bind: &mut Binding,
    scan: &Scan,
    types: &Types,
    shape: &Shape,
    (info, args): (&Info, &[u32]),
) -> bool {
    bind.word(&shape.op, &info.name)
        && shape.types.as_ref().is_none_or(|wanted| bind.types(types, wanted, &info.args))
        && bind.list(scan, types, &shape.args, &typed(types, &info.params, args))
}

/// Match the results of one branch.
fn gives(
    bind: &mut Binding,
    scan: &Scan,
    types: &Types,
    arm: &Arm,
    (info, trace, branch): (&Info, &Trace, usize),
) -> bool {
    let known = match &arm.branch {
        Word::Is(b) => *b == branch,
        Word::Any(var) => *bind.branches.entry(var.clone()).or_insert(branch) == branch,
    };
    let (Some(outs), Some(values)) = (info.outs.get(branch), trace.outs.get(branch)) else {
        return false;
    };
    // A sequence of results may be empty, but a shorter list is a mistake in the rule.
    known && bind.list(scan, types, &arm.outs, &typed(types, outs, values))
}

/// Match the results of a line that took any branch.
fn merges(
    bind: &mut Binding,
    scan: &Scan,
    types: &Types,
    arm: &Arm,
    (info, trace): (&Info, &Trace),
) -> bool {
    let all: Vec<_> = info
        .outs
        .iter()
        .zip(&trace.outs)
        .map(|(outs, values)| typed(types, outs, values))
        .collect();
    if let [Arg::Rest(_)] = arm.outs.as_slice() {
        return true;
    }
    all.iter().all(|outs| outs.len() == arm.outs.len())
        && arm.outs.iter().enumerate().all(|(j, arg)| {
            let Arg::One(var) = arg else { return false };
            let known = bind.values.entry(var.clone()).or_insert_with(|| vec![all[0][j]]);
            let made = |x: &u32| all.iter().any(|outs| outs[j].0 == *x);
            scan.origins(known[0].0).iter().all(made)
        })
}

impl Engine<'_> {
    /// The uses of the rule in a function, with what is known there.
    fn sites(&self, body: &Body) -> (Vec<Site>, Scan) {
        let rule = self.rule;
        let named = |word: &Word<String>, name: &str| match word {
            Word::Is(is) => is == name,
            Word::Any(var) => rule.when.iter().all(|t| match t {
                Test::Among(v, names) if v == var => names.iter().any(|n| n == name),
                _ => true,
            }),
        };
        let mut scan = Scan::default();
        let mut sites = Vec::new();
        let marks: BTreeMap<_, _> = body.lines.iter().map(|l| (l.mark, l)).collect();
        scan.walk(
            &self.pass,
            &self.types,
            body,
            |info| {
                named(&rule.find.op, &info.name)
                    || rule.given.iter().any(|g| named(&g.1.op, &info.name))
            },
            |scan, i, info, args, facts| {
                if !named(&rule.find.op, &info.name) {
                    return;
                }
                let line = &body.lines[i];
                let mut bind = Binding::default();
                if !fits(&mut bind, scan, &self.types, &rule.find, (info, args)) {
                    return;
                }
                let mut site = Site { call: line.mark, given: vec![], bind };
                if self.earlier(scan, &marks, facts, &mut site) {
                    sites.push(site);
                }
            },
        );
        (sites, scan)
    }

    /// Find the earlier operations one after the other. The last line that fits is tried first.
    fn earlier(
        &self,
        scan: &Scan,
        marks: &BTreeMap<usize, &Line>,
        facts: &Facts,
        site: &mut Site,
    ) -> bool {
        let Some((arm, shape)) = self.rule.given.get(site.given.len()) else {
            return self.rule.when.iter().all(|t| site.bind.holds(scan, &self.types, t));
        };
        let open = self.loose && matches!(arm.branch, Word::Any(_));
        let passed = facts.passed.iter().map(|mark| (*mark, 0)).filter(|_| open);
        let ran = facts.ran.iter().copied().filter(|_| !open);
        for (mark, branch) in ran.rev().chain(passed.rev()) {
            let (Some(info), Some(trace)) =
                (marks.get(&mark).and_then(|l| self.pass.info(l)), scan.traces.get(&mark))
            else {
                continue;
            };
            let mut bind = site.bind.clone();
            if fits(&mut bind, scan, &self.types, shape, (info, &trace.args))
                && if open {
                    merges(&mut bind, scan, &self.types, arm, (info, trace))
                } else {
                    gives(&mut bind, scan, &self.types, arm, (info, trace, branch))
                }
            {
                let mut next = Site { call: site.call, given: site.given.clone(), bind };
                next.given.push((mark, branch));
                if self.earlier(scan, marks, facts, &mut next) {
                    *site = next;
                    return true;
                }
            }
        }
        false
    }

    /// The signature of an operation that the program may not declare yet.
    fn signature(&mut self, name: &str, args: &[GenericArg]) -> Result<(u64, Info)> {
        let values = args
            .iter()
            .map(|a| match a {
                GenericArg::Type(t) => Ok(ty(t.0)),
                GenericArg::Value(n) => Ok(number(n)),
                _ => bail!("{name}: unsupported argument"),
            })
            .collect::<Result<Vec<_>>>()?;
        let lib = self.pass.sheet.lib(name, &values);
        if let Some(info) = self.pass.info.get(&lib).or_else(|| self.signatures.get(&lib)) {
            return Ok((lib, info.clone()));
        }
        let mut info = loop {
            let mut doc = self.input.clone();
            self.pass.sheet.clone().finish(&mut doc)?;
            let p = hc_sierra::parse_json(&serde_json::to_vec(&doc)?)?;
            match setup(&doc, &p) {
                Ok(pass) => break pass.info,
                Err(why) => self.declare_missing(&p)?.then_some(()).ok_or(why)?,
            }
        };
        let info = info.remove(&lib).with_context(|| format!("no operation {name}"))?;
        self.signatures.insert(lib, info.clone());
        self.pass.info.insert(lib, info.clone());
        Ok((lib, info))
    }

    /// Declare the first type that an operation of the program needs and that is missing. False if
    /// something else is wrong.
    fn declare_missing(&mut self, p: &SierraProgram) -> Result<bool> {
        let Err(RegistryError::MissingDeclaration(_, long)) = Registry::new(p) else {
            return Ok(false);
        };
        let ds = Descriptions::read(TEXT).map_err(|e| anyhow!(e))?;
        let is = Registry::type_properties(p, &ds, &long).map_err(|e| anyhow!("{e}"))?;
        let info = json!({"storable": is.storable, "droppable": is.droppable,
            "duplicatable": is.duplicatable, "zero_sized": is.zero_sized});
        let args = long.args.iter().map(|a| match a {
            GenericArg::Type(t) => Ok(ty(t.0)),
            GenericArg::Value(n) => Ok(number(n)),
            _ => bail!("the program does not declare the type {}", long.generic),
        });
        let args = args.collect::<Result<Vec<_>>>()?;
        let t = self.pass.sheet.declare(&long.generic, &args, &info);
        self.types.add(t, &long.generic, &long.args);
        Ok(true)
    }

    /// The type of a constant of type `t`.
    fn constant(&mut self, t: u64, n: &BigInt) -> Result<u64> {
        let (lo, hi) = self
            .types
            .ranges
            .get(&t)
            .with_context(|| format!("no constant of type {}", self.types.name(t)))?;
        ensure!(lo <= n && n <= hi, "{n} is not a value of {}", self.types.name(t));
        let inner = match self.types.positive.get(&t).copied() {
            Some(u) => ty(self.constant(u, n)?),
            None => number(n),
        };
        Ok(self.pass.sheet.constant(&[ty(t), inner]))
    }

    /// Where a value of the site can be taken from.
    fn places(&self, body: &Body, scan: &Scan, site: &Site, x: u32) -> Vec<(Place, u64, u64)> {
        let mut out = Vec::new();
        let mut look =
            |vars: &[u64], params: &[u64], values: &[u32], place: &dyn Fn(usize) -> Place| {
                for (j, ((&var, &t), &v)) in vars.iter().zip(params).zip(values).enumerate() {
                    if v == x && j >= self.types.lead(params) {
                        out.push((place(j), var, t));
                    }
                }
            };
        let line = |mark: usize| body.at(mark).map(|i| &body.lines[i]);
        for &(mark, branch) in site.given.iter().rev() {
            let (Some(line), Some(trace)) = (line(mark), scan.traces.get(&mark)) else { continue };
            let Some(info) = self.pass.info(line) else { continue };
            let after = From::After(mark, branch);
            look(&line.branches[branch].1, &info.outs[branch], &trace.outs[branch], &|_| {
                Place::There(after)
            });
            look(&line.args, &info.params, &trace.args, &|_| Place::There(From::Before(mark)));
        }
        out
    }

    /// Lines that put these values into variables of these types just before the line `call`, and
    /// the variables. Operands of the old line that are left over go to `spare`.
    fn supply(
        &mut self,
        body: &mut Body,
        scan: &Scan,
        site: &Site,
        wanted: &[(Item, u64)],
        spare: &mut Vec<(u64, u64)>,
    ) -> Result<(Vec<Line>, Vec<u64>)> {
        let old = body.lines[body.at(site.call).context("missing line")?].clone();
        let info = self.pass.info(&old).context("missing declaration")?.clone();
        let here: Vec<_> = scan.traces.get(&site.call).map(|t| t.args.clone()).unwrap_or_default();
        let lead = self.types.lead(&info.params);
        let mut lines = Vec::new();
        // The place of each value and how often it is used.
        let mut chosen: BTreeMap<u32, (Place, u64, u64, Vec<u64>)> = BTreeMap::new();
        for (item, to) in wanted {
            let Item::Value(x) = item else { continue };
            if let Some(c) = chosen.get_mut(x) {
                c.3.push(0);
                continue;
            }
            let own = (lead..old.args.len()).filter(|&i| here.get(i) == Some(x));
            let own = own.map(|i| (Place::Here(i), old.args[i], info.params[i]));
            let all: Vec<_> = own.chain(self.places(body, scan, site, *x)).collect();
            // The same number can be there in several types.
            let (place, var, t) = *all
                .iter()
                .find(|(_, _, t)| self.fits(*t, *to))
                .or(all.first())
                .context("a value of the rule is not available")?;
            chosen.insert(*x, (place, var, t, vec![0]));
        }
        let mut groups: BTreeMap<From, Vec<(u32, u64, u64)>> = BTreeMap::new();
        for (x, (place, var, t, _)) in &chosen {
            if let Place::There(from) = place {
                groups.entry(*from).or_default().push((*x, *var, *t));
            }
        }
        for (from, all) in groups {
            let copied: Vec<_> = all.iter().map(|a| (a.1, a.2)).collect();
            let kept = self
                .pass
                .carry(body, from, site.call, &copied, self.way.local)
                .context("no place to carry a value")?;
            for ((x, ..), var) in all.iter().zip(kept) {
                if let Some(c) = chosen.get_mut(x) {
                    c.1 = var;
                }
            }
        }
        spare.extend(old.args.iter().zip(&info.params).enumerate().skip(lead).filter_map(
            |(i, (&x, &t))| {
                let used = chosen.values().any(|c| c.0 == Place::Here(i));
                (!used).then_some((x, t))
            },
        ));
        // One copy for each use.
        for (_, var, t, uses) in chosen.values_mut() {
            let mut var = *var;
            for k in 0..uses.len() {
                if k + 1 == uses.len() {
                    uses[k] = var;
                } else {
                    let lib = self.pass.declare("dup", Some(*t), &[*t], &[*t, *t]);
                    let (a, b) = (self.pass.variable(), self.pass.variable());
                    lines.push(self.pass.line(lib, &[var], &[a, b]));
                    uses[k] = a;
                    var = b;
                }
            }
        }
        let mut vars = Vec::new();
        for (item, t) in wanted {
            let (var, from) = match item {
                Item::Number(n) => {
                    vars.push(self.number(&mut lines, *t, n)?);
                    continue;
                }
                Item::Made(var, from) => (*var, *from),
                Item::Value(x) => {
                    let c = chosen.get_mut(x).context("missing value")?;
                    (c.3.pop().context("missing copy")?, c.2)
                }
            };
            vars.push(self.convert(&mut lines, var, from, *t)?);
        }
        Ok((lines, vars))
    }

    fn number(&mut self, lines: &mut Vec<Line>, t: u64, n: &BigInt) -> Result<u64> {
        let kind = self.constant(t, n)?;
        let lib = self.pass.sheet.lib("const_as_immediate", &[ty(kind)]);
        self.pass.info.entry(lib).or_insert_with(|| Info {
            name: "const_as_immediate".into(),
            spelling: format!("const {t} {n}"),
            args: vec![GenericArg::Type(TypeId(kind))],
            params: vec![],
            outs: vec![vec![t]],
        });
        self.types.long.entry(kind).or_insert_with(|| {
            let args = vec![GenericArg::Type(TypeId(t)), GenericArg::Value(n.clone())];
            ("Const".into(), args)
        });
        let mut var = self.pass.variable();
        lines.push(self.pass.line(lib, &[], &[var]));
        if self.way.stored {
            let lib = self.pass.declare("store_temp", Some(t), &[t], &[t]);
            let cell = self.pass.variable();
            lines.push(self.pass.line(lib, &[var], &[cell]));
            var = cell;
        }
        Ok(var)
    }

    /// Every number of the type `from` is one of the type `to`.
    fn fits(&self, from: u64, to: u64) -> bool {
        let range = |t: u64| self.types.ranges.get(&t);
        let inside =
            matches!((range(from), range(to)), (Some(a), Some(b)) if b.0 <= a.0 && a.1 <= b.1);
        from == to || (inside && !self.types.positive.contains_key(&to))
    }

    /// The same number in another type.
    fn convert(&mut self, lines: &mut Vec<Line>, x: u64, from: u64, to: u64) -> Result<u64> {
        if from == to {
            return Ok(x);
        }
        ensure!(
            self.fits(from, to),
            "a value of type {} does not fit where the program needs {}",
            self.types.name(from),
            self.types.name(to)
        );
        let args = [from, to].map(|t| GenericArg::Type(TypeId(t)));
        let (lib, _) = self.signature("upcast", &args)?;
        let y = self.pass.variable();
        lines.push(self.pass.line(lib, &[x], &[y]));
        Ok(y)
    }

    /// The values that a list of the rule stands for.
    fn items(
        &self,
        scan: &Scan,
        bind: &Binding,
        made: &BTreeMap<String, (u64, u64)>,
        args: &[Arg],
    ) -> Result<Vec<Item>> {
        let mut out = Vec::new();
        for arg in args {
            match arg {
                Arg::Number(n) => out.push(Item::Number(
                    bind.number(scan, &self.types, n)
                        .context("a constant of the rule is unknown")?,
                )),
                Arg::One(var) | Arg::Rest(var) => {
                    if let Some(&(x, t)) = made.get(var) {
                        out.push(Item::Made(x, t));
                    } else {
                        let all = bind.values.get(var).with_context(|| format!("unknown {var}"))?;
                        out.extend(all.iter().map(|v| Item::Value(v.0)));
                    }
                }
            }
        }
        Ok(out)
    }

    /// The branch that the operation takes and its results.
    fn known(&self, scan: &Scan, site: &Site, info: &Info) -> Result<(usize, Vec<Item>)> {
        let bind = &site.bind;
        match &self.rule.then {
            Then::Known(arm) => {
                let branch = match &arm.branch {
                    Word::Is(b) => *b,
                    Word::Any(var) => *bind.branches.get(var).context("unknown branch")?,
                };
                Ok((branch, self.items(scan, bind, &BTreeMap::new(), &arm.outs)?))
            }
            Then::Compute => {
                let lead = self.types.lead(&info.params);
                let args = scan.traces.get(&site.call).context("missing operands")?;
                let args = args.args[lead..]
                    .iter()
                    .map(|x| scan.constants.get(x).cloned())
                    .collect::<Option<Vec<_>>>()
                    .context("an operand is not a constant")?;
                let fits = info.outs[0].get(lead).and_then(|t| self.types.ranges.get(t));
                let (branch, outs) = outcome(&info.name, &args, fits)
                    .with_context(|| format!("cannot compute {}", info.name))?;
                Ok((branch, outs.into_iter().map(Item::Number).collect()))
            }
            Then::Op(..) => bail!("the outcome is not known"),
        }
    }

    /// Rewrite one use.
    fn replace(&mut self, body: &mut Body, scan: &Scan, site: &Site) -> Result<()> {
        if matches!(self.rule.then, Then::Op(..)) || !self.rule.with.is_empty() {
            return self.exchange(body, scan, site);
        }
        let at = body.at(site.call).context("missing line")?;
        let old = body.lines[at].clone();
        let info = self.pass.info(&old).context("missing declaration")?.clone();
        let (branch, items) = self.known(scan, site, &info)?;
        let types = info.outs.get(branch).context("the operation has no such branch")?.clone();
        let (to, outs) = old.branches[branch].clone();
        let lead = self.types.lead(&types);
        ensure!(
            items.len() == outs.len() - lead,
            "the rule gives {} results and branch {branch} of {} has {}",
            items.len(),
            info.name,
            outs.len() - lead
        );
        // A result that is dropped at once is not made, unless it shows that the branch is right.
        let next = to.map_or(Some(at + 1), |mark| body.at(mark)).context("missing target")?;
        let enters = body
            .lines
            .iter()
            .filter(|l| l.branches.iter().any(|b| b.0 == Some(body.lines[next].mark)));
        let sole = enters.count() <= usize::from(to.is_some());
        let mut wanted = Vec::new();
        for (j, item) in items.iter().enumerate() {
            let (x, t) = (outs[lead + j], types[lead + j]);
            if !(sole && self.pass.forget(body, next, x)) {
                wanted.push((item.clone(), t, Some(x)));
            }
        }
        if info.outs.len() > 1
            && !wanted.iter().any(|w| matches!(w.0, Item::Value(_)))
            && let Some(first) = items.iter().find(|i| matches!(i, Item::Value(_)))
            && let Item::Value(x) = first
            && let Some(&(_, _, t)) = self.places(body, scan, site, *x).first()
        {
            wanted.push((first.clone(), t, None));
        }
        let mut spare = Vec::new();
        let list: Vec<_> = wanted.iter().map(|w| (w.0.clone(), w.1)).collect();
        let (mut lines, vars) = self.supply(body, scan, site, &list, &mut spare)?;
        for i in 0..lead {
            lines.push(self.pass.rename(old.args[i], outs[i], types[i]));
        }
        for ((_, t, out), x) in wanted.iter().zip(vars) {
            lines.push(match out {
                Some(y) => self.pass.rename(x, *y, *t),
                None => self.pass.drop(x, *t),
            });
        }
        if let Some(mark) = to {
            lines.push(self.jump(mark));
        }
        self.put(body, site.call, lines, &spare)
    }

    fn put(
        &mut self,
        body: &mut Body,
        call: usize,
        lines: Vec<Line>,
        spare: &[(u64, u64)],
    ) -> Result<()> {
        let at = body.at(call).context("missing line")?;
        body.lines[at].dead = true;
        body.lines.splice(at + 1..=at, lines);
        self.pass.sweep(body, spare.iter().map(|&(x, t)| (at, x, t)).collect());
        body.prune();
        Ok(())
    }

    /// The generic arguments of a new operation.
    fn arguments(&mut self, bind: &Binding, args: &[TypeArg]) -> Result<Vec<GenericArg>> {
        let mut out = Vec::new();
        for arg in args {
            match arg {
                TypeArg::Number(n) => out.push(GenericArg::Value(n.clone())),
                TypeArg::Any(var) | TypeArg::Rest(var) => {
                    out.extend(
                        bind.types.get(var).with_context(|| format!("unknown {var}"))?.clone(),
                    );
                }
                TypeArg::Is(name, inner) => {
                    let inner = self.arguments(bind, inner)?;
                    let known = self
                        .types
                        .long
                        .iter()
                        .find(|(_, long)| long.0 == *name && long.1 == inner)
                        .map(|(t, _)| *t);
                    let t = if let Some(t) = known {
                        t
                    } else {
                        let args = inner
                            .iter()
                            .map(|a| match a {
                                GenericArg::Type(t) => Ok(ty(t.0)),
                                GenericArg::Value(n) => Ok(number(n)),
                                _ => bail!("unsupported argument of {name}"),
                            })
                            .collect::<Result<Vec<_>>>()?;
                        let t = self.pass.sheet.plain(name, &args);
                        self.types.add(t, name, &inner);
                        t
                    };
                    out.push(GenericArg::Type(TypeId(t)));
                }
            }
        }
        Ok(out)
    }

    /// Give a new result to each of its uses.
    fn spread(&mut self, lines: &mut Vec<Line>, mut x: u64, t: u64, uses: &[u64]) {
        let Some((last, others)) = uses.split_last() else {
            lines.push(self.pass.drop(x, t));
            return;
        };
        if self.way.stored {
            let lib = self.pass.declare("store_temp", Some(t), &[t], &[t]);
            let cell = self.pass.variable();
            lines.push(self.pass.line(lib, &[x], &[cell]));
            x = cell;
        }
        for y in others {
            let lib = self.pass.declare("dup", Some(t), &[t], &[t, t]);
            let rest = self.pass.variable();
            lines.push(self.pass.line(lib, &[x], &[*y, rest]));
            x = rest;
        }
        lines.push(self.pass.rename(x, *last, t));
    }

    /// Put other operations in place of the old one.
    fn exchange(&mut self, body: &mut Body, scan: &Scan, site: &Site) -> Result<()> {
        let rule = self.rule;
        let at = body.at(site.call).context("missing line")?;
        let old = body.lines[at].clone();
        let info = self.pass.info(&old).context("missing declaration")?.clone();
        let lead = self.types.lead(&info.params);
        let mut cursors: BTreeMap<u64, u64> =
            info.params.iter().copied().zip(old.args.iter().copied()).take(lead).collect();
        // Take the values that the whole replacement needs from the program at once.
        let mut steps = Vec::new();
        for (out, shape) in &rule.with {
            steps.push((Some(out), shape));
        }
        if let Then::Op(shape, _) = &rule.then {
            steps.push((None, shape));
        }
        let mut plan = Vec::new();
        let mut wanted: Vec<(Item, u64)> = Vec::new();
        let mut made: BTreeMap<String, (u64, u64)> = BTreeMap::new();
        for (out, shape) in steps {
            let Word::Is(name) = &shape.op else { bail!("a new operation needs a name") };
            let args = self.arguments(&site.bind, shape.types.as_deref().unwrap_or_default())?;
            let (lib, sig) = self.signature(name, &args)?;
            let k = self.types.lead(&sig.params);
            let items = self.items(scan, &site.bind, &made, &shape.args)?;
            ensure!(items.len() == sig.params.len() - k, "{name} takes other operands");
            let first = wanted.len();
            wanted.extend(items.into_iter().zip(sig.params[k..].iter().copied()));
            if let Some(out) = out {
                ensure!(
                    sig.outs.len() == 1 && sig.outs[0].len() == self.types.lead(&sig.outs[0]) + 1,
                    "{name} does not have one result"
                );
                let t = *sig.outs[0].last().context("no result")?;
                made.insert(out.clone(), (self.pass.variable(), t));
            }
            plan.push((out, name.clone(), lib, sig, k, first..wanted.len()));
        }
        let ends = match &rule.then {
            Then::Op(..) => None,
            Then::Known(arm) => {
                let Word::Is(branch) = arm.branch else { bail!("the branch has to be a number") };
                let items = self.items(scan, &site.bind, &made, &arm.outs)?;
                let types = info.outs.get(branch).context("the operation has no such branch")?;
                let k = self.types.lead(types);
                ensure!(items.len() == types.len() - k, "branch {branch} has other results");
                let first = wanted.len();
                wanted.extend(items.into_iter().zip(types[k..].iter().copied()));
                Some((branch, first))
            }
            Then::Compute => bail!("`compute` needs no new operations"),
        };
        // Results of new operations are not there yet, so they are filled in as they are.
        let outer: Vec<_> =
            wanted.iter().filter(|w| !matches!(w.0, Item::Made(..))).cloned().collect();
        let mut spare = Vec::new();
        let (mut lines, vars) = self.supply(body, scan, site, &outer, &mut spare)?;
        let mut vars = vars.into_iter();
        let mut filled = Vec::new();
        // A variable for each use of a new result.
        let mut used: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
        for (item, t) in &wanted {
            filled.push(match item {
                Item::Made(x, from) => {
                    ensure!(from == t, "a new result has the wrong type");
                    let y = self.pass.variable();
                    used.entry(*x).or_default().push(y);
                    y
                }
                _ => vars.next().context("missing value")?,
            });
        }
        for (out, name, lib, sig, k, range) in plan {
            let mut args = Vec::new();
            for t in &sig.params[..k] {
                let x = cursors.get(t).copied();
                args.push(x.with_context(|| format!("{name} needs a builtin that is not here"))?);
            }
            args.extend(&filled[range]);
            let Some(out) = out else {
                self.branch(body, &old, (lib, &sig), &args, &mut lines)?;
                break;
            };
            let mut outs = Vec::new();
            for t in &sig.outs[0][..self.types.lead(&sig.outs[0])] {
                let x = self.pass.variable();
                cursors.insert(*t, x);
                outs.push(x);
            }
            let (x, t) = made[out];
            outs.push(x);
            lines.push(self.pass.line(lib, &args, &outs));
            let copies = used.remove(&x).unwrap_or_default();
            self.spread(&mut lines, x, t, &copies);
        }
        if let Some((branch, first)) = ends {
            self.end(&old, (branch, &info.outs[branch]), &cursors, &filled[first..], &mut lines)?;
        }
        self.put(body, site.call, lines, &spare)
    }

    /// Go on at one branch of the old operation with these results.
    fn end(
        &mut self,
        old: &Line,
        (branch, types): (usize, &[u64]),
        cursors: &BTreeMap<u64, u64>,
        values: &[u64],
        lines: &mut Vec<Line>,
    ) -> Result<()> {
        let (to, outs) = &old.branches[branch];
        let k = self.types.lead(types);
        for (y, t) in outs.iter().zip(types).take(k) {
            let x = *cursors.get(t).context("missing builtin")?;
            lines.push(self.pass.rename(x, *y, *t));
        }
        for ((x, y), t) in values.iter().zip(&outs[k..]).zip(&types[k..]) {
            lines.push(self.pass.rename(*x, *y, *t));
        }
        if let Some(mark) = to {
            lines.push(self.jump(*mark));
        }
        Ok(())
    }

    fn jump(&mut self, to: usize) -> Line {
        let lib = self.pass.declare("jump", None, &[], &[]);
        let mut jump = self.pass.line(lib, &[], &[]);
        jump.branches[0].0 = Some(to);
        jump
    }

    /// The last operation of a replacement. Each branch goes on where the rule says.
    fn branch(
        &mut self,
        body: &Body,
        old: &Line,
        (lib, sig): (u64, &Info),
        args: &[u64],
        lines: &mut Vec<Line>,
    ) -> Result<()> {
        let Then::Op(_, arms) = &self.rule.then else { bail!("missing branches") };
        ensure!(
            arms.len() == sig.outs.len(),
            "the rule has {} branches and {} has {}",
            arms.len(),
            sig.name,
            sig.outs.len()
        );
        let at = body.at(old.mark).context("missing line")?;
        let next = body.lines.get(at + 1).context("nothing follows")?.mark;
        let mut line = self.pass.line(lib, args, &[]);
        line.branches.clear();
        let mut first = None;
        for (b, outs) in sig.outs.iter().enumerate() {
            let arm = arms.iter().find(|a| a.0.branch == Word::Is(b)).context("missing branch")?;
            let Word::Is(goes) = arm.1.branch else { bail!("missing branch") };
            let (to, vars) = old.branches.get(goes).context("the operation has no such branch")?;
            ensure!(
                vars.len() == outs.len() && outs.len() == self.types.lead(outs) + arm.0.outs.len(),
                "branch {b} of {} has other results",
                sig.name
            );
            let to = to.unwrap_or(next);
            if b == 0 {
                first = Some(to);
                line.branches.push((None, vars.clone()));
            } else {
                line.branches.push((Some(to), vars.clone()));
            }
        }
        let single = line.branches.len() == 1;
        lines.push(line);
        if let Some(to) = first.filter(|to| *to != next) {
            if !single {
                let lib = self.pass.declare("branch_align", None, &[], &[]);
                let align = self.pass.line(lib, &[], &[]);
                lines.push(align);
            }
            lines.push(self.jump(to));
        }
        Ok(())
    }
}

/// A use that was not made, with the reason.
pub(crate) type Declined = Vec<(usize, String)>;

/// Rewrite every use that `keep` allows, the last one of each function first.
fn rewrite(
    rule: &Rule,
    input: &Value,
    entries: &Costs,
    keep: &Keep,
    way: Way,
) -> Result<(Product, Declined)> {
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let pass = setup(input, &p)?;
    let types = Types::new(&p);
    let signatures = BTreeMap::new();
    let mut engine = Engine { pass, types, rule, way, signatures, input, loose: false };
    let mut bodies = BTreeMap::new();
    let mut made = Vec::new();
    let mut declined = Vec::new();
    for f in 0..p.functions.len() {
        let Some(mut body) = engine.pass.body(f) else { continue };
        let mut done = std::collections::BTreeSet::new();
        let mut changed = false;
        loop {
            let (sites, scan) = engine.sites(&body);
            let Some(site) = sites.into_iter().rfind(|s| {
                s.call < p.statements.len() && keep.allows(s.call) && !done.contains(&s.call)
            }) else {
                break;
            };
            done.insert(site.call);
            let lines = body.lines.clone();
            match engine.replace(&mut body, &scan, &site) {
                Ok(()) => {
                    made.push(json!({"call": site.call, "given": site.given}));
                    changed = true;
                }
                Err(why) => {
                    body.lines = lines;
                    declined.push((site.call, format!("{why:#}")));
                }
            }
        }
        if changed {
            bodies.insert(f, body);
        }
    }
    let cert = json!({"format": "hc-rewrite/v1", "rule": rule.name, "sites": made});
    if bodies.is_empty() {
        return Ok(((input.clone(), entries.clone(), cert), declined));
    }
    let (doc, moved) = finish(engine.pass, input, entries, &bodies)?;
    Ok(((doc, moved, cert), declined))
}

/// All uses of a rule that the caller allows, in the cheapest way that compiles.
pub(super) fn apply(rule: &Rule, input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    Ok(explained(rule, input, entries, keep)?.0)
}

/// The same with the uses that were not made.
pub(super) fn explained(
    rule: &Rule,
    input: &Value,
    entries: &Costs,
    keep: &Keep,
) -> Result<(Product, Declined)> {
    let mut last = None;
    for way in WAYS {
        let (product, declined) = rewrite(rule, input, entries, keep, way)?;
        if product.2["sites"].as_array().is_none_or(Vec::is_empty) {
            return Ok((product, declined));
        }
        match valid(&product) {
            Ok(()) => return Ok((product, declined)),
            Err(why) => last = Some(why),
        }
    }
    Err(last.unwrap_or_else(|| anyhow!("no way to write the replacement")))
        .context("the rewritten program does not compile")
}

/// A line of a use: what it runs, on which values, and the values of its results.
#[derive(Clone)]
pub(super) struct Step {
    pub(super) info: Info,
    pub(super) args: Vec<u32>,
    pub(super) outs: Vec<Vec<u32>>,
    /// The branch that the rule asks for. The last line of a use has none.
    pub(super) branch: Option<usize>,
}

/// A use in a program, by itself.
#[derive(Clone)]
pub(super) struct Use {
    /// The lines that fit `given`, in the order of the rule.
    pub(super) given: Vec<usize>,
    /// Position of the function.
    pub(super) function: usize,
    pub(super) call: usize,
    pub(super) steps: Vec<Step>,
    pub(super) constants: BTreeMap<u32, BigInt>,
    /// What the names of single values in the rule stand for, with their types.
    pub(super) names: BTreeMap<String, (u32, u64)>,
}

/// Every use of a rule in a program as it is, before any rewrite.
pub(super) fn uses(rule: &Rule, input: &Value) -> Result<Vec<Use>> {
    found(rule, input, false)
}

/// The same, where a line of `given` with an open branch may have taken any of them.
pub(super) fn loose_uses(rule: &Rule, input: &Value) -> Result<Vec<Use>> {
    found(rule, input, true)
}

fn found(rule: &Rule, input: &Value, loose: bool) -> Result<Vec<Use>> {
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let pass = setup(input, &p)?;
    let types = Types::new(&p);
    let signatures = BTreeMap::new();
    let engine = Engine { pass, types, rule, way: WAYS[0], signatures, input, loose };
    let mut out = Vec::new();
    for function in 0..p.functions.len() {
        let Some(body) = engine.pass.body(function) else { continue };
        let (sites, scan) = engine.sites(&body);
        for site in sites {
            let mut lines: Vec<_> = site.given.iter().map(|g| (g.0, Some(g.1))).collect();
            lines.sort_unstable();
            lines.dedup();
            lines.push((site.call, None));
            let steps = lines
                .into_iter()
                .map(|(mark, branch)| {
                    let line = &body.lines[body.at(mark)?];
                    let trace = scan.traces.get(&mark)?;
                    Some(Step {
                        info: engine.pass.info(line)?.clone(),
                        args: trace.args.clone(),
                        outs: trace.outs.clone(),
                        branch,
                    })
                })
                .collect::<Option<Vec<Step>>>()
                .context("a line of the use has no values")?;
            let values = steps.iter().flat_map(|s| s.args.iter().chain(s.outs.iter().flatten()));
            let constants =
                values.filter_map(|x| scan.constants.get(x).map(|n| (*x, n.clone()))).collect();
            let given = site.given.iter().map(|g| g.0).collect();
            let names = site.bind.single();
            out.push(Use { given, function, call: site.call, steps, constants, names });
        }
    }
    Ok(out)
}

/// What takes each value, for every function of a program. The numbers are those of `uses`.
pub(super) fn readers(input: &Value) -> Result<Vec<Readers>> {
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let pass = setup(input, &p)?;
    let types = Types::new(&p);
    let empty = Body { lines: vec![], params: vec![] };
    Ok((0..p.functions.len())
        .map(|f| Readers::new(&pass, &types, pass.body(f).as_ref().unwrap_or(&empty)))
        .collect())
}

/// The uses that a search may try. They need not fit together or compile.
pub(super) fn candidates(rule: &Rule, input: &Value, entries: &Costs) -> Result<Vec<usize>> {
    super::keep::calls(&rewrite(rule, input, entries, &Keep::default(), WAYS[0])?.0.2)
}

/// The rules that ship with the compiler.
pub(crate) fn library() -> Result<Vec<Rule>> {
    read(include_str!("../library.rules"))
}

pub(super) fn shipped(name: &str) -> Result<Rule> {
    library()?.into_iter().find(|r| r.name == name).with_context(|| format!("no rule {name}"))
}
