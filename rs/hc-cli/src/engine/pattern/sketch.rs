//! Uses that are made from the text of a rule. They test a rule that no program has a use of.
//!
//! Types, constants and branches that the text leaves open are tried one after the other.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, anyhow, bail, ensure};
use hc_compile::describe::{Descriptions, TEXT};
use hc_compile::registry::prime;
use hc_sierra::{Function, FunctionId, GenericArg, LibfuncId, Statement, TypeId, to_json};
use num_bigint::BigInt;
use serde_json::Value;

use super::super::body::{Info, setup};
use super::text::{Arg, Arm, Num, Rule, Shape, Test, TypeArg, Word};
use super::{Binding, Scan, Step, Types, Use, typed};
use crate::op::pool::Pool;

/// Tries for each choice of the operations.
const TRIES: usize = 400;

/// A use and a program with its types.
pub(in crate::engine) struct Sketch {
    pub(in crate::engine) doc: Value,
    pub(in crate::engine) types: Types,
    pub(in crate::engine) of: Use,
}

/// Choices, the last of which changes first.
#[derive(Default)]
struct Choices {
    /// Each choice with the number of possibilities.
    made: Vec<(usize, usize)>,
    at: usize,
}

impl Choices {
    fn of<'t, T>(&mut self, all: &'t [T]) -> Result<&'t T> {
        if self.at == self.made.len() {
            self.made.push((0, all.len()));
        }
        self.at += 1;
        all.get(self.made[self.at - 1].0).context("nothing to choose from")
    }

    /// The next choices. False if there are no others.
    fn next(&mut self) -> bool {
        self.made.truncate(self.at);
        self.at = 0;
        while let Some((i, n)) = self.made.pop() {
            if i + 1 < n {
                self.made.push((i + 1, n));
                return true;
            }
        }
        false
    }
}

/// Up to `most` uses that are `good`, or the reason why there is none.
pub(in crate::engine) fn sketches(
    rule: &Rule,
    most: usize,
    good: impl Fn(&Sketch) -> Result<()>,
) -> Result<Vec<Sketch>> {
    let ds = Descriptions::read(TEXT).map_err(|e| anyhow!(e))?;
    let mut out = Vec::new();
    // The reason of the try that got furthest.
    let mut failed: Option<(usize, anyhow::Error)> = None;
    for ops in operations(rule)?.into_iter().take(most) {
        let mut choices = Choices::default();
        for _ in 0..TRIES {
            let mut maker =
                Maker { ds: &ds, rule, ops: &ops, choices: &mut choices, stage: 0, next: 0 };
            let made = maker.sketch().and_then(|s| good(&s).map(|()| s));
            let stage = maker.stage;
            match made {
                Ok(sketch) => {
                    out.push(sketch);
                    break;
                }
                Err(why) if failed.as_ref().is_none_or(|f| f.0 < stage) => {
                    failed = Some((stage, why));
                }
                Err(_) => {}
            }
            if !choices.next() {
                break;
            }
        }
    }
    match failed {
        Some((_, why)) if out.is_empty() => Err(why),
        _ => Ok(out),
    }
}

/// What the open names of operations can stand for.
fn operations(rule: &Rule) -> Result<Vec<BTreeMap<String, String>>> {
    let shapes = rule.given.iter().map(|g| &g.1).chain([&rule.find]);
    let open: BTreeSet<_> = shapes
        .filter_map(|s| if let Word::Any(var) = &s.op { Some(var.as_str()) } else { None })
        .collect();
    let mut all = vec![BTreeMap::new()];
    for var in open {
        let names = rule.when.iter().find_map(|t| match t {
            Test::Among(v, names) if v == var => Some(names),
            _ => None,
        });
        let names = names.with_context(|| format!("{var} can be any operation"))?;
        let with = |ops: &BTreeMap<String, String>, name: &String| {
            let mut ops = ops.clone();
            ops.insert(var.to_owned(), name.clone());
            ops
        };
        all = all.iter().flat_map(|ops| names.iter().map(|n| with(ops, n))).collect();
    }
    Ok(all)
}

/// The lines of `given`, each behind those that make its operands.
pub(super) fn ordered(rule: &Rule) -> Result<Vec<(&Arm, &Shape)>> {
    fn names(args: &[Arg]) -> impl Iterator<Item = &String> {
        args.iter().filter_map(|a| match a {
            Arg::One(s) | Arg::Rest(s) => Some(s),
            Arg::Number(_) => None,
        })
    }
    let mut left: Vec<_> = rule.given.iter().collect();
    let mut out = Vec::new();
    while !left.is_empty() {
        let made: BTreeSet<_> = left.iter().flat_map(|(arm, _)| names(&arm.outs)).collect();
        let free = |(_, shape): &&(Arm, Shape)| !names(&shape.args).any(|s| made.contains(s));
        let i = left.iter().position(free).context("a line needs its own result")?;
        let (arm, shape) = left.remove(i);
        out.push((arm, shape));
    }
    Ok(out)
}

struct Maker<'a> {
    ds: &'a Descriptions,
    rule: &'a Rule,
    ops: &'a BTreeMap<String, String>,
    choices: &'a mut Choices,
    /// How far this try got.
    stage: usize,
    next: u32,
}

impl<'a> Maker<'a> {
    fn fresh(&mut self) -> u32 {
        self.next += 1;
        self.next
    }

    fn sketch(&mut self) -> Result<Sketch> {
        let given = ordered(self.rule)?.into_iter().map(|(arm, shape)| (Some(arm), shape));
        let lines: Vec<_> = given.chain([(None, &self.rule.find)]).collect();
        let mut pool = Pool::new(self.ds);
        let mut bind = Binding { ops: self.ops.clone(), ..Binding::default() };
        let mut libs = Vec::new();
        for (_, shape) in &lines {
            let name = self.name(shape)?;
            let args = self.generics(&mut pool, &mut bind, name, shape.types.as_deref())?;
            libs.push(pool.libfunc(name, args)?);
        }
        pool.registry().map_err(|e| anyhow!(e.why))?;
        self.stage = 1;
        // A program needs a function. This one does nothing.
        pool.program.statements.push(Statement::Return(vec![]));
        pool.program.functions.push(Function {
            id: FunctionId(0),
            param_types: vec![],
            ret_types: vec![],
            params: vec![],
            entry: 0,
        });
        let text = to_json(&pool.program);
        let (doc, p) = (serde_json::from_str(&text)?, hc_sierra::parse_json(text.as_bytes())?);
        let pass = setup(&doc, &p)?;
        let types = Types::new(&p);
        let mut scan = Scan::default();
        let mut steps = Vec::new();
        for ((arm, shape), LibfuncId(lib)) in lines.into_iter().zip(libs) {
            let info = pass.info.get(&lib).context("missing declaration")?.clone();
            let mut args = Vec::new();
            for _ in 0..types.lead(&info.params) {
                args.push(self.fresh());
            }
            args.extend(self.operands(&mut bind, &mut scan, &types, &info, &shape.args)?);
            let mut outs: Vec<Vec<u32>> = Vec::new();
            for branch in &info.outs {
                outs.push(branch.iter().map(|_| self.fresh()).collect());
            }
            let branch = arm.map(|arm| self.results(&mut bind, &types, &info, &outs, arm));
            steps.push(Step { info, args, outs, branch: branch.transpose()? });
        }
        self.stage = 2;
        let holds = self.rule.when.iter().all(|t| bind.holds(&scan, &types, t));
        ensure!(holds, "no types and constants were found that meet `when`");
        self.stage = 3;
        let constants = scan.constants;
        let names = bind.single();
        let of = Use { given: vec![], function: 0, call: 0, steps, constants, names };
        Ok(Sketch { doc, types, of })
    }

    fn name(&self, shape: &'a Shape) -> Result<&'a str> {
        Ok(match &shape.op {
            Word::Is(name) => name,
            Word::Any(var) => self.ops.get(var).context("an open operation")?,
        })
    }

    /// The generic arguments of an operation.
    fn generics(
        &mut self,
        pool: &mut Pool<'_>,
        bind: &mut Binding,
        name: &str,
        wanted: Option<&[TypeArg]>,
    ) -> Result<Vec<GenericArg>> {
        let kinds = self.ds.shape(name).with_context(|| format!("no operation {name}"))?;
        let mut kinds = kinds.chars();
        let Some(wanted) = wanted else {
            return kinds.map(|k| self.any(pool, name, k)).collect();
        };
        let mut out = Vec::new();
        for arg in wanted {
            match arg {
                TypeArg::Rest(var) | TypeArg::Any(var) if bind.types.contains_key(var) => {
                    out.extend(bind.types[var].clone());
                    kinds = kinds.as_str().get(bind.types[var].len()..).unwrap_or("").chars();
                }
                TypeArg::Rest(var) => {
                    let rest: Vec<_> =
                        kinds.by_ref().map(|k| self.any(pool, name, k)).collect::<Result<_>>()?;
                    bind.types.insert(var.clone(), rest.clone());
                    out.extend(rest);
                }
                TypeArg::Any(var) => {
                    let kind = kinds.next().context("too many generic arguments")?;
                    let one = self.any(pool, name, kind)?;
                    bind.types.insert(var.clone(), vec![one.clone()]);
                    out.push(one);
                }
                TypeArg::Number(_) | TypeArg::Is(..) => {
                    kinds.next();
                    out.push(self.exact(pool, bind, arg)?);
                }
            }
        }
        Ok(out)
    }

    /// A type or number that the text spells out.
    fn exact(
        &mut self,
        pool: &mut Pool<'_>,
        bind: &mut Binding,
        arg: &TypeArg,
    ) -> Result<GenericArg> {
        match arg {
            TypeArg::Number(n) => Ok(GenericArg::Value(n.clone())),
            TypeArg::Is(name, inner) => {
                let mut args = Vec::new();
                for arg in inner {
                    if let TypeArg::Any(var) = arg {
                        if !bind.types.contains_key(var) {
                            let one = self.any(pool, name, 'T')?;
                            bind.types.insert(var.clone(), vec![one]);
                        }
                        args.extend(bind.types[var].clone());
                    } else {
                        args.push(self.exact(pool, bind, arg)?);
                    }
                }
                Ok(GenericArg::Type(pool.ty(name, args)?))
            }
            TypeArg::Any(_) | TypeArg::Rest(_) => bail!("an open type inside another one"),
        }
    }

    /// Something for an argument that the text leaves open.
    fn any(&mut self, pool: &mut Pool<'_>, name: &str, kind: char) -> Result<GenericArg> {
        const TYPES: [&str; 9] =
            ["u128", "u8", "felt252", "bool", "byte", "above a byte", "u32", "i8", "NonZero"];
        Ok(match kind {
            'n' => GenericArg::Value((*self.choices.of(&[1u32, 2, 0, 128])?).into()),
            'T' => {
                let number = |n: u32| GenericArg::Value(n.into());
                GenericArg::Type(match *self.choices.of(&TYPES)? {
                    "bool" => boolean(self.ds, pool)?,
                    "byte" => pool.ty("BoundedInt", vec![number(0), number(255)])?,
                    "above a byte" => pool.ty("BoundedInt", vec![number(256), number(1000)])?,
                    "NonZero" => {
                        let inner = GenericArg::Type(pool.ty("u128", vec![])?);
                        pool.ty("NonZero", vec![inner])?
                    }
                    plain => pool.ty(plain, vec![])?,
                })
            }
            _ => bail!("no sample for the generic arguments of {name}"),
        })
    }

    /// Names of values that have to be constants.
    fn constant(&self, var: &str) -> bool {
        fn mentions(n: &Num, var: &str) -> bool {
            match n {
                Num::Of(s) => s == var,
                Num::Pair(_, a, b) => mentions(a, var) || mentions(b, var),
                Num::Is(_) | Num::Min(_) | Num::Max(_) => false,
            }
        }
        self.rule.when.iter().any(|t| match t {
            Test::Constant(args) => args.iter().any(|a| match a {
                Arg::One(s) | Arg::Rest(s) => s == var,
                Arg::Number(_) => false,
            }),
            Test::Compare(a, _, b) => mentions(a, var) || mentions(b, var),
            Test::Among(..) => false,
        })
    }

    /// A new value under a name.
    fn value(&mut self, scan: &mut Scan, types: &Types, var: &str, t: u64) -> Result<(u32, u64)> {
        let x = self.fresh();
        if self.constant(var) {
            let (lo, hi) = types.ranges.get(&t).context("no constant of this type")?;
            let near = [1u32, 0, 2, 3, 7, 10, 255, 256].map(BigInt::from);
            let far = [64u32, 128].map(|bits| BigInt::from(1) << bits);
            let ends = [lo.clone(), hi.clone(), hi - 1, prime() / 2];
            let mut all: Vec<_> = near.into_iter().chain(far).chain(ends).collect();
            all.retain(|n| lo <= n && n <= hi);
            scan.constants.insert(x, self.choices.of(&all)?.clone());
        }
        Ok((x, t))
    }

    fn operands(
        &mut self,
        bind: &mut Binding,
        scan: &mut Scan,
        types: &Types,
        info: &Info,
        wanted: &[Arg],
    ) -> Result<Vec<u32>> {
        let mut params = &info.params[types.lead(&info.params)..];
        let total = params.len();
        let mut out = Vec::new();
        for arg in wanted {
            let (var, rest) = match arg {
                Arg::One(var) => (var, false),
                Arg::Rest(var) => (var, true),
                Arg::Number(n) => {
                    let n = bind.number(scan, types, n).context("an unknown constant")?;
                    let x = self.fresh();
                    scan.constants.insert(x, n);
                    out.push(x);
                    params = params.get(1..).unwrap_or_default();
                    continue;
                }
            };
            if !bind.values.contains_key(var) {
                let mut new = Vec::new();
                for t in params.iter().take(if rest { params.len() } else { 1 }) {
                    new.push(self.value(scan, types, var, *t)?);
                }
                bind.values.insert(var.clone(), new);
            }
            let values = &bind.values[var];
            out.extend(values.iter().map(|v| v.0));
            params = params.get(values.len()..).unwrap_or_default();
        }
        ensure!(
            out.len() == total,
            "{} takes {total} values without builtins, and the rule names {}",
            info.name,
            out.len()
        );
        Ok(out)
    }

    /// The branch of an earlier line, whose results get their names.
    fn results(
        &mut self,
        bind: &mut Binding,
        types: &Types,
        info: &Info,
        outs: &[Vec<u32>],
        arm: &Arm,
    ) -> Result<usize> {
        let branch = match &arm.branch {
            Word::Is(b) => *b,
            Word::Any(var) => {
                let all: Vec<_> = (0..outs.len()).collect();
                let b = *self.choices.of(&all)?;
                *bind.branches.entry(var.clone()).or_insert(b)
            }
        };
        let missing = || format!("{} has no branch {branch}", info.name);
        let kinds = info.outs.get(branch).with_context(missing)?;
        let mut values = typed(types, kinds, &outs[branch]);
        let total = values.len();
        for arg in &arm.outs {
            let (var, n) = match arg {
                Arg::One(var) => (var, 1),
                Arg::Rest(var) => (var, values.len()),
                Arg::Number(_) => bail!("a sample cannot promise a constant result"),
            };
            ensure!(
                n <= values.len(),
                "branch {branch} of {} has {total} results without builtins, and the rule names more",
                info.name
            );
            let rest = values.split_off(n);
            let new = bind.values.insert(var.clone(), std::mem::replace(&mut values, rest));
            ensure!(new.is_none(), "a sample cannot promise that a result equals an earlier value");
        }
        ensure!(
            values.is_empty(),
            "branch {branch} of {} has {total} results without builtins, and the rule names {}",
            info.name,
            total - values.len()
        );
        Ok(branch)
    }
}

fn boolean(ds: &Descriptions, pool: &mut Pool<'_>) -> Result<TypeId> {
    let tag = |name| ds.tag(name).cloned().map(GenericArg::UserType).context("missing tag");
    let unit = GenericArg::Type(pool.ty("Struct", vec![tag("tuple")?])?);
    pool.ty("Enum", vec![tag("bool")?, unit.clone(), unit])
}
