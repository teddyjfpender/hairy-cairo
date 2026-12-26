//! One use of a rule as a program of its own: the lines that the rule names, with every other value
//! as an argument. It returns the branch and the results of the last line and gives back unused
//! gas, so a run shows what a use changes and what each path costs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use hc_compile::registry::variant_selector;
use hc_sierra::GenericArg;
use num_bigint::BigInt;
use serde_json::{Value, json};

use super::super::emit::{Sheet, id, number, ty};
use super::super::pattern::{Step, Types, Use};
use super::aim::Aim;
use crate::tool;

/// The budget of each run.
const GAS: u32 = 10_000_000;
/// Runs to make a counterexample smaller.
const SHRINKS: usize = 40;
/// Inputs for one use.
const RUNS: usize = 48;
/// More inputs for each branch of its last line.
const AIMED: usize = 8;
/// Constants of a use whose sums and products are inputs too.
const PAIRS: usize = 4;

pub(super) struct Fragment {
    pub(super) doc: Value,
    /// The arguments: the type, and a letter for a report.
    inputs: Vec<(u64, String)>,
    /// Numbers that the use depends on.
    edges: BTreeSet<BigInt>,
    /// The values that the arguments are, with their types.
    pub(super) arguments: Vec<(u32, u64)>,
    /// The branches of the last line, and the variants of what the program returns.
    pub(super) branches: usize,
    variants: usize,
}

struct Builder<'a> {
    types: &'a Types,
    of: &'a Use,
    sheet: Sheet,
    next: u64,
    result: u64,
    structs: Vec<u64>,
    /// The builtins in the order in which they come back, and the gas counter.
    cursors: Vec<u64>,
    gas: u64,
}

/// The variables on one path.
#[derive(Clone)]
struct Route {
    values: BTreeMap<u32, (u64, u64)>,
    cursors: BTreeMap<u64, u64>,
}

impl Builder<'_> {
    fn fresh(&mut self) -> u64 {
        self.next += 1;
        self.next - 1
    }

    fn one(&mut self, name: &str, params: &[Value], args: &[u64]) -> u64 {
        let out = self.fresh();
        self.sheet.op(name, params, args, &[out]);
        out
    }

    /// The value `x` as a variable of type `t`. The last taker gets the variable itself, as in a
    /// program from Cairo. A copy would keep alive what a rule makes needless.
    fn take(&mut self, path: &mut Route, x: u32, t: u64, last: bool) -> Result<u64> {
        if let Some(n) = self.of.constants.get(&x) {
            let kind = self.constant(t, n);
            let var = self.one("const_as_immediate", &[ty(kind)], &[]);
            return Ok(self.one("store_temp", &[ty(t)], &[var]));
        }
        let (var, from) = *path.values.get(&x).context("a value without a source")?;
        if last {
            path.values.remove(&x);
            return self.convert(var, from, t);
        }
        let (kept, copy) = (self.fresh(), self.fresh());
        self.sheet.op("dup", &[ty(from)], &[var], &[kept, copy]);
        path.values.insert(x, (kept, from));
        self.convert(copy, from, t)
    }

    fn constant(&mut self, t: u64, n: &BigInt) -> u64 {
        let inner = match self.types.positive.get(&t) {
            Some(u) => ty(self.constant(*u, n)),
            None => number(n),
        };
        self.sheet.constant(&[ty(t), inner])
    }

    fn convert(&mut self, x: u64, from: u64, to: u64) -> Result<u64> {
        if from == to {
            return Ok(x);
        }
        if let Some(inner) = self.types.positive.get(&from).copied() {
            let y = self.one("unwrap_non_zero", &[ty(inner)], &[x]);
            return self.convert(y, inner, to);
        }
        let (a, b) = (self.types.ranges.get(&from), self.types.ranges.get(&to));
        ensure!(
            matches!((a, b), (Some(a), Some(b)) if b.0 <= a.0 && a.1 <= b.1)
                && !self.types.positive.contains_key(&to),
            "{} is not {}",
            self.types.name(from),
            self.types.name(to)
        );
        Ok(self.one("upcast", &[ty(from), ty(to)], &[x]))
    }

    /// Go on only if the value `x` is not zero, as `NonZero` needs it. In a program such a test ran
    /// before, but the rule need not name it.
    fn nonzero(&mut self, path: &mut Route, x: u32, t: u64) -> Result<()> {
        let types = self.types;
        let Some(&inner) = types.positive.get(&t) else { return Ok(()) };
        let from = path.values.get(&x).map(|v| v.1);
        if self.of.constants.contains_key(&x)
            || from.is_none_or(|from| types.positive.contains_key(&from))
        {
            return Ok(());
        }
        let copy = self.take(path, x, inner, false)?;
        let name = types.long.get(&inner).map_or("", |long| long.0.as_str());
        let (name, args) = match name {
            "BoundedInt" => ("bounded_int_is_zero".to_owned(), vec![ty(inner)]),
            "felt252" | "u8" | "u16" | "u32" | "u64" | "u128" => {
                (format!("{name}_is_zero"), vec![])
            }
            _ => bail!("no sample values of type {}", types.name(t)),
        };
        let row = self.sheet.rows.len();
        self.sheet.op(&name, &args, &[copy], &[]);
        self.sheet.op("branch_align", &[], &[], &[]);
        self.leave(path, self.structs.len() - 1, &[]);
        let (some, here) = (self.fresh(), self.sheet.rows.len());
        if let Some(edges) = self.sheet.rows[row]["Invocation"]["branches"].as_array_mut() {
            edges.push(json!({"target": {"Statement": here}, "results": [id(some)]}));
        }
        self.sheet.op("branch_align", &[], &[], &[]);
        if let Some((old, from)) = path.values.insert(x, (some, t)) {
            self.sheet.op("drop", &[ty(from)], &[old], &[]);
        }
        Ok(())
    }

    /// Return variant `branch` with these results.
    fn leave(&mut self, path: &Route, branch: usize, outs: &[u64]) {
        for (var, t) in path.values.values() {
            self.sheet.op("drop", &[ty(*t)], &[*var], &[]);
        }
        let packed = self.one("struct_construct", &[ty(self.structs[branch])], outs);
        let index = json!({"Value": [i32::from(branch > 0), if branch > 0 { vec![branch] } else { vec![] }]});
        let chosen = self.one("enum_init", &[ty(self.result), index], &[packed]);
        let gas = self.one("redeposit_gas", &[], &[path.cursors[&self.gas]]);
        let mut last = Vec::new();
        for t in self.cursors.clone() {
            last.push(self.one("store_temp", &[ty(t)], &[path.cursors[&t]]));
        }
        last.push(self.one("store_temp", &[ty(self.gas)], &[gas]));
        last.push(self.one("store_temp", &[ty(self.result)], &[chosen]));
        self.sheet.ret(&last);
    }

    /// The lines from number `k` on.
    fn steps(&mut self, mut path: Route, k: usize) -> Result<()> {
        let of = self.of;
        let step = &of.steps[k];
        let info = &step.info;
        let lead = self.types.lead(&info.params);
        for (x, t) in step.args.iter().zip(&info.params).skip(lead) {
            self.nonzero(&mut path, *x, *t)?;
        }
        let mut args = Vec::new();
        for t in &info.params[..lead] {
            args.push(*path.cursors.get(t).context("missing builtin")?);
        }
        for (i, (x, t)) in step.args.iter().zip(&info.params).enumerate().skip(lead) {
            let mut later =
                of.steps[k + 1..].iter().flat_map(|s| &s.args).chain(&step.args[i + 1..]);
            let last = !later.any(|y| y == x);
            args.push(self.take(&mut path, *x, *t, last)?);
        }
        let params = info
            .args
            .iter()
            .map(|a| match a {
                GenericArg::Type(t) => Ok(ty(t.0)),
                GenericArg::Value(n) => Ok(number(n)),
                _ => bail!("{} names a function", info.name),
            })
            .collect::<Result<Vec<_>>>()?;
        let outs: Vec<Vec<u64>> =
            info.outs.iter().map(|outs| outs.iter().map(|_| self.fresh()).collect()).collect();
        let row = self.sheet.rows.len();
        self.sheet.op(&info.name, &params, &args, &outs[0]);
        for (b, outs) in outs.iter().enumerate() {
            if b > 0 {
                let list: Vec<_> = outs.iter().copied().map(id).collect();
                let here = self.sheet.rows.len();
                if let Some(edges) = self.sheet.rows[row]["Invocation"]["branches"].as_array_mut() {
                    edges.push(json!({"target": {"Statement": here}, "results": list}));
                }
            }
            if info.outs.len() > 1 {
                self.sheet.op("branch_align", &[], &[], &[]);
            }
            let mut path = path.clone();
            let types = &info.outs[b];
            let lead = self.types.lead(types);
            for (x, t) in outs.iter().zip(types).take(lead) {
                path.cursors.insert(*t, *x);
            }
            let Some(taken) = step.branch else {
                self.leave(&path, b, &outs[lead..]);
                continue;
            };
            let results = outs.iter().zip(types).zip(&step.outs[b]).skip(lead);
            if taken != b {
                for ((x, t), _) in results {
                    self.sheet.op("drop", &[ty(*t)], &[*x], &[]);
                }
                self.leave(&path, self.structs.len() - 1, &[]);
                continue;
            }
            for ((x, t), value) in results {
                let x = self.one("store_temp", &[ty(*t)], &[*x]);
                if self.of.constants.contains_key(value) || path.values.contains_key(value) {
                    self.sheet.op("drop", &[ty(*t)], &[x], &[]);
                } else {
                    path.values.insert(*value, (x, *t));
                }
            }
            self.steps(path, k + 1)?;
        }
        Ok(())
    }
}

/// The types that these types are made of, in the order of the program.
fn closure(input: &Value, types: &Types, wanted: impl Iterator<Item = u64>) -> Result<Vec<Value>> {
    let mut seen = BTreeSet::new();
    let mut todo: Vec<u64> = wanted.collect();
    while let Some(t) = todo.pop() {
        if seen.insert(t)
            && let Some((_, args)) = types.long.get(&t)
        {
            todo.extend(args.iter().filter_map(|a| match a {
                GenericArg::Type(t) => Some(t.0),
                _ => None,
            }));
        }
    }
    let all = input["type_declarations"].as_array().context("missing types")?;
    Ok(all
        .iter()
        .filter(|d| d["id"]["id"].as_u64().is_some_and(|t| seen.contains(&t)))
        .cloned()
        .collect())
}

/// Whether the fragment can be given values of this type.
fn numeric(types: &Types, t: u64) -> bool {
    types.ranges.contains_key(&t)
        || matches!(types.long.get(&t), Some((name, args)) if name == "Enum"
            && args.len() == 3
            && args[1..].iter().all(|a| matches!(a, GenericArg::Type(u) if unit(types, u.0))))
}

fn unit(types: &Types, t: u64) -> bool {
    matches!(types.long.get(&t), Some((name, args)) if name == "Struct" && args.len() == 1)
}

/// Values at which the lines of a use can change their behaviour.
fn edges(types: &Types, of: &Use) -> BTreeSet<BigInt> {
    let used = of.steps.iter().flat_map(|s| &s.args);
    let mut edges: BTreeSet<_> = used.filter_map(|x| of.constants.get(x).cloned()).collect();
    // `a / 1000 == 777` needs a product of both constants. Sums reach a limit behind an offset.
    let written: Vec<BigInt> = edges.iter().take(PAIRS).cloned().collect();
    for (i, a) in written.iter().enumerate() {
        edges.extend(written[i..].iter().flat_map(|b| [a * b, a + b]));
    }
    for step in &of.steps {
        for t in step.info.params.iter().chain(step.info.outs.iter().flatten()) {
            if let Some((lo, hi)) = types.ranges.get(t) {
                edges.extend([lo.clone(), hi.clone()]);
            }
        }
    }
    edges
}

/// The program for a use, or the reason why there is none.
pub(super) fn build(input: &Value, types: &Types, of: &Use) -> Result<Fragment> {
    let last = of.steps.last().context("an empty use")?;
    // Values that no line of the use makes are arguments.
    let mut params: Vec<(u32, u64)> = Vec::new();
    let mut made: BTreeSet<u32> = of.constants.keys().copied().collect();
    let mut cursors = Vec::new();
    let mut needed: BTreeSet<u64> = BTreeSet::new();
    for step in &of.steps {
        needed.extend(step.info.params.iter().chain(step.info.outs.iter().flatten()));
        needed.extend(step.info.args.iter().filter_map(|a| match a {
            GenericArg::Type(t) => Some(t.0),
            _ => None,
        }));
        let lead = types.lead(&step.info.params);
        for t in &step.info.params[..lead] {
            ensure!(
                !["GasBuiltin", "System"].contains(&types.name(*t).as_str()),
                "{} uses gas or the system",
                step.info.name
            );
            if !cursors.contains(t) {
                cursors.push(*t);
            }
        }
        for (x, t) in step.args.iter().zip(&step.info.params).skip(lead) {
            if made.insert(*x) {
                ensure!(numeric(types, *t), "no sample values of type {}", types.name(*t));
                params.push((*x, *t));
            }
        }
        if let Some(b) = step.branch {
            made.extend(&step.outs[b]);
        }
    }
    let mut doc = json!({"version": input["version"], "type_declarations": closure(input, types, needed.into_iter())?,
        "libfunc_declarations": [], "statements": [], "funcs": []});
    let mut sheet = Sheet::new(&doc)?;
    let gas = sheet.builtin("GasBuiltin");
    // The runner reads the name of the enum that a function returns.
    let named = |n: u32| json!({"UserType": {"id": [n], "debug_name": "rule::Outcome"}});
    let mut structs = Vec::new();
    for outs in &last.info.outs {
        let mut args = vec![named(1)];
        args.extend(outs[types.lead(outs)..].iter().map(|t| ty(*t)));
        let empty = outs[types.lead(outs)..].iter().all(|t| unit(types, *t));
        structs.push(if empty { sheet.unit(&args) } else { sheet.plain("Struct", &args) });
    }
    // The variant for runs that do not get to the last line.
    let divides = |s: &Step| s.info.params.iter().any(|t| types.positive.contains_key(t));
    let escapes =
        of.steps.iter().any(|s| (s.branch.is_some() && s.info.outs.len() > 1) || divides(s));
    if escapes {
        structs.push(sheet.unit(&[named(1)]));
    }
    let variants = structs.len();
    let mut shape = vec![named(2)];
    shape.extend(structs.iter().map(|t| ty(*t)));
    let result = sheet.plain("Enum", &shape);
    let kinds: Vec<u64> =
        cursors.iter().copied().chain([gas]).chain(params.iter().map(|p| p.1)).collect();
    let mut b = Builder {
        types,
        of,
        sheet,
        next: u64::try_from(kinds.len())?,
        result,
        structs,
        cursors: cursors.clone(),
        gas,
    };
    let first = cursors.len() as u64 + 1;
    let path = Route {
        values: (first..).zip(&params).map(|(var, &(x, t))| (x, (var, t))).collect(),
        cursors: (0..).zip(cursors.iter().copied().chain([gas])).map(|(x, t)| (t, x)).collect(),
    };
    b.steps(path, 0)?;
    doc["statements"] = Value::Array(b.sheet.finish(&mut doc)?);
    let ids = |ts: &[u64]| ts.iter().copied().map(id).collect::<Vec<_>>();
    let out: Vec<u64> = cursors.iter().copied().chain([gas, result]).collect();
    let list_in: Vec<_> =
        (0u64..).zip(&kinds).map(|(x, t)| json!({"id": id(x), "ty": id(*t)})).collect();
    doc["funcs"] = json!([{"id": {"id": 0, "debug_name": "rule::main"}, "entry_point": 0,
        "signature": {"param_types": ids(&kinds), "ret_types": ids(&out)}, "params": list_in}]);
    let letters = ('a'..='z').map(String::from).chain((0..).map(|n| format!("x{n}")));
    Ok(Fragment {
        doc,
        inputs: params.iter().map(|p| p.1).zip(letters).collect(),
        edges: edges(types, of),
        branches: last.info.outs.len(),
        arguments: params,
        variants,
    })
}

/// One run: what it returned, and the gas that it used.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Run {
    pub(super) values: Vec<String>,
    pub(super) gas: i64,
}

fn run(program: &Path, input: &[BigInt]) -> Result<Run> {
    let mut cmd = Command::new(tool("HC_ORACLE", "hc-oracle"));
    cmd.arg("run").arg(program).args(["--available-gas", &GAS.to_string()]);
    for n in input {
        cmd.arg(format!("--arg={n}"));
    }
    let done = cmd.output().context("cannot run hc-oracle (set HC_ORACLE)")?;
    ensure!(
        done.status.success(),
        "hc-oracle run: {}",
        String::from_utf8_lossy(&done.stderr).trim()
    );
    let report: Value = serde_json::from_slice(&done.stdout)?;
    let left = report["gas"].as_str().and_then(|s| s.parse::<i64>().ok());
    let used = i64::from(GAS) - left.context("no gas in the report")?;
    let values = report["values"].as_array().context("no values in the report")?;
    let values = values.iter().filter_map(Value::as_str).map(ToOwned::to_owned).collect();
    Ok(Run { values, gas: used })
}

/// An input with the runs before and after.
pub(super) struct Sample {
    pub(super) input: Vec<BigInt>,
    pub(super) old: Run,
    pub(super) new: Run,
}

impl Fragment {
    /// Run both programs on an input. The first value of each run is the number of the branch.
    fn sample(&self, [old, new]: [&Path; 2], input: Vec<BigInt>) -> Result<Sample> {
        let run = |program: &Path| -> Result<Run> {
            let mut run = run(program, &input)?;
            let selector = |i: &usize| variant_selector(self.variants, *i).to_string();
            let first = run.values.first().context("a run without a result")?;
            let branch = (0..self.variants).find(|i| selector(i) == *first);
            run.values[0] = branch.context("a run with another result")?.to_string();
            Ok(run)
        };
        let (old, new) = (run(old)?, run(new)?);
        Ok(Sample { input, old, new })
    }

    /// Small inputs first: the ends of each range, the constants of the use and their neighbours.
    fn samples(&self, types: &Types) -> Vec<Vec<BigInt>> {
        let choices: Vec<Vec<BigInt>> = self
            .inputs
            .iter()
            .map(|(t, _)| {
                let Some((lo, hi)) = types.ranges.get(t) else {
                    return vec![BigInt::ZERO, 1.into()];
                };
                let near = [0, 1, 2, 3, 7].map(BigInt::from);
                let mut all: BTreeSet<_> = near.into_iter().collect();
                for n in self.edges.iter().chain([lo, hi]) {
                    all.extend([n - 1, n.clone(), n + 1]);
                }
                all.into_iter().filter(|n| lo <= n && n <= hi).collect()
            })
            .collect();
        let total = choices.iter().try_fold(1usize, |n, c| n.checked_mul(c.len()));
        let mut out: Vec<Vec<BigInt>> = Vec::new();
        let pick = |mut n: usize| -> Vec<BigInt> {
            choices
                .iter()
                .map(|c| {
                    let x = c[n % c.len()].clone();
                    n /= c.len();
                    x
                })
                .collect()
        };
        if let Some(n) = total.filter(|n| *n <= RUNS) {
            out.extend((0..n).map(pick));
        } else {
            // The first combinations, equal choices, and others by a fixed sequence.
            let most = choices.iter().map(Vec::len).max().unwrap_or(1);
            let equal = |i: usize| choices.iter().map(|c| c[i % c.len()].clone()).collect();
            out.extend((0..most).map(equal));
            let mut state = 1usize;
            let mut any = |c: &Vec<BigInt>| {
                state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                c[(state >> 33) % c.len()].clone()
            };
            while out.len() < RUNS {
                out.push(choices.iter().map(&mut any).collect());
            }
        }
        out.sort_by_key(|input| {
            input.iter().map(|n| n.magnitude().clone()).sum::<num_bigint::BigUint>()
        });
        out.dedup();
        out
    }

    /// The branch of the last line that a run took, where the two programs differ. `None` if it left
    /// before, at a line of `given`.
    pub(super) fn end(&self, run: &Run) -> Option<usize> {
        run.values.first()?.parse().ok().filter(|branch| *branch < self.branches)
    }

    /// Run both programs on the same inputs: samples, others that `aim` finds from these, and `more`.
    pub(super) fn compare(
        &self,
        aim: &Aim<'_>,
        files: [&Path; 2],
        more: Option<Vec<BigInt>>,
    ) -> Result<Vec<Sample>> {
        let mut inputs = self.samples(aim.types);
        inputs.extend(aim.inputs(&inputs, AIMED));
        inputs.extend(more);
        inputs.into_iter().map(|input| self.sample(files, input)).collect()
    }

    /// Make an input smaller while `bad` holds.
    pub(super) fn shrink(
        &self,
        types: &Types,
        files: [&Path; 2],
        mut worst: Sample,
        bad: impl Fn(&Sample) -> bool,
    ) -> Result<Sample> {
        let mut left = SHRINKS;
        let mut again = true;
        while again && left > 0 {
            again = false;
            for i in 0..worst.input.len() {
                let now = worst.input[i].clone();
                let lo = types.ranges.get(&self.inputs[i].0).map_or(BigInt::ZERO, |r| r.0.clone());
                let lo = lo.max(BigInt::ZERO.min(now.clone()));
                for n in [lo.clone(), &lo + 1, (&lo + &now) / 2, &now - 1] {
                    if left == 0 || n.magnitude() >= now.magnitude() || n < lo {
                        continue;
                    }
                    left -= 1;
                    let mut input = worst.input.clone();
                    input[i] = n;
                    let next = self.sample(files, input)?;
                    if bad(&next) {
                        (worst, again) = (next, true);
                        break;
                    }
                }
            }
        }
        Ok(worst)
    }

    /// An input for a reader.
    pub(super) fn show(&self, input: &[BigInt]) -> String {
        let all: Vec<_> =
            self.inputs.iter().zip(input).map(|((_, name), n)| format!("{name} = {n}")).collect();
        if all.is_empty() { "no input".into() } else { all.join(", ") }
    }
}

/// The lines of a use for a reader, with a letter for each argument.
pub(super) fn text(types: &Types, of: &Use) -> Vec<String> {
    let mut names: BTreeMap<u32, String> = BTreeMap::new();
    let mut letters = ('a'..='z').map(String::from).chain((0..).map(|n| format!("x{n}")));
    let mut made = 0;
    let mut out = Vec::new();
    for step in &of.steps {
        let info = &step.info;
        let lead = types.lead(&info.params);
        let args: Vec<_> = step.args[lead..]
            .iter()
            .map(|x| match of.constants.get(x) {
                Some(n) => n.to_string(),
                None => {
                    names.entry(*x).or_insert_with(|| letters.next().unwrap_or_default()).clone()
                }
            })
            .collect();
        let mut line = info.name.clone();
        if !info.args.is_empty() {
            let shown: Vec<_> = info.args.iter().map(|a| types.arg(a)).collect();
            let _ = write!(line, "<{}>", shown.join(", "));
        }
        let _ = write!(line, "({})", args.join(", "));
        if let Some(b) = step.branch {
            let outs: Vec<_> = step.outs[b][types.lead(&info.outs[b])..]
                .iter()
                .map(|x| {
                    names
                        .entry(*x)
                        .or_insert_with(|| {
                            made += 1;
                            format!("r{made}")
                        })
                        .clone()
                })
                .collect();
            line = format!("{b}({}) = {line}", outs.join(", "));
        }
        out.push(line);
    }
    out
}

/// What a run returned, for a reader: the branch and the other cells.
pub(super) fn outcome(run: &Run) -> String {
    format!("({})", run.values.join(", "))
}
