//! Inputs for an operation: the edges of its types and of its constants, related values, and
//! random ones. The same seed gives the same inputs.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail};
use hc_casm::{Body, DerefOrImm, ResOperand};
use hc_compile::describe::ParameterName;
use hc_compile::describe::meaning::{Names, Number, is_output};
use hc_compile::registry::{CoreType, variant_selector};
use hc_sierra::{GenericArg, TypeId};
use num_bigint::{BigInt, Sign};
use num_traits::{One, Signed, Zero};

use super::harness::{Harness, is_builtin};
use super::path::{Code, Linear, P, Path, Value, reduce};

/// One cell of an argument.
#[derive(Debug, Clone)]
struct Cell {
    /// The values, the upper end not included. `None` if only `choices` are possible.
    range: [BigInt; 2],
    choices: Option<Vec<BigInt>>,
}

/// An argument: a builtin, or cells with the positions that must not all be zero.
#[derive(Debug)]
pub(super) enum Argument {
    Builtin(String),
    Cells { first: usize, count: usize },
}

/// How to make inputs for a harness.
pub(super) struct Inputs {
    pub(super) arguments: Vec<Argument>,
    cells: Vec<Cell>,
    nonzero: Vec<Vec<usize>>,
    names: Vec<ParameterName>,
    constants: Vec<BigInt>,
    /// The integers among the generic arguments.
    generics: Names,
}

/// The values of all cells that are not builtins.
pub(super) type Input = Vec<BigInt>;

/// `SplitMix64`.
pub(super) struct Random(pub(super) u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(super) fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % (n.max(1) as u64)).unwrap_or(0)
    }

    fn within(&mut self, [lo, up]: &[BigInt; 2]) -> BigInt {
        let digits = (0..10).flat_map(|_| self.next().to_le_bytes()).collect::<Vec<_>>();
        lo + BigInt::from_bytes_le(Sign::Plus, &digits) % (up - lo).max(BigInt::one())
    }
}

fn collect(
    h: &Harness,
    t: TypeId,
    cells: &mut Vec<Cell>,
    nonzero: &mut Vec<Vec<usize>>,
) -> Result<()> {
    let entry = h.registry.ty(t).context("unknown type")?;
    let plain = |lo: BigInt, up: BigInt| Cell { range: [lo, up], choices: None };
    match &entry.core {
        CoreType::Felt252 => cells.push(plain(BigInt::zero(), P.clone())),
        CoreType::Builtin if !is_builtin(&h.program, t) => {
            // The types of `core::starknet` that hold one address or hash.
            let limit = BigInt::one() << 251;
            let base = h.type_name(t) == "StorageBaseAddress";
            cells.push(plain(BigInt::zero(), if base { limit - 256i32 } else { limit }));
        }
        CoreType::Bytes31 => cells.push(plain(BigInt::zero(), BigInt::one() << 248)),
        CoreType::Uint(_) | CoreType::Sint(_) | CoreType::BoundedInt(..) => {
            let range = h.registry.type_range(t).context("a number without a range")?;
            cells.push(plain(range.lower, range.upper));
        }
        CoreType::NonZero(inner) => {
            let first = cells.len();
            collect(h, *inner, cells, nonzero)?;
            nonzero.push((first..cells.len()).collect());
        }
        CoreType::Snapshot(inner) => collect(h, *inner, cells, nonzero)?,
        CoreType::Struct(members) => {
            for m in members {
                collect(h, *m, cells, nonzero)?;
            }
        }
        CoreType::Enum(variants)
            if variants.iter().all(|v| h.registry.type_size(*v) == Some(0)) =>
        {
            let n = variants.len();
            let choices = (0..n).map(|i| variant_selector(n, i).into()).collect::<Vec<BigInt>>();
            let up = choices.iter().max().cloned().unwrap_or_default() + 1;
            cells.push(Cell { range: [BigInt::zero(), up], choices: Some(choices) });
        }
        _ => bail!("the workbench cannot make values of type {}", h.type_name(t)),
    }
    Ok(())
}

/// That the felt `x` is one of the numbers from `lo` up to `up`, without `up`. A negative number is a value
/// near the prime, so the values of `-5..0` end at the prime and not at 0.
fn within(x: &str, [lo, up]: &[BigInt; 2]) -> Option<String> {
    if up - lo >= *P {
        return None;
    }
    let end = reduce(&(up - 1)) + 1;
    let (low, high) = (format!("{} ≤ {x}", reduce(lo)), format!("{x} < {end}"));
    Some(match (lo.is_negative(), up.is_positive()) {
        (true, true) => format!("({high} ∨ {low})"),
        _ if lo.is_zero() => format!("({high})"),
        _ if end == *P => format!("({low})"),
        _ => format!("({low} ∧ {high})"),
    })
}

/// The values that the output cells of a branch can have, by their types.
#[derive(Debug, Default)]
pub(super) struct Outputs {
    /// For every cell its values, if they are known, and the name of its type.
    cells: Vec<(Option<Cell>, String)>,
    /// Cells of which one must not be zero.
    nonzero: Vec<Vec<usize>>,
    /// Types whose values the workbench does not know.
    pub(super) unknown: BTreeSet<String>,
}

impl Outputs {
    pub(super) fn new(h: &Harness, branch: usize) -> Result<Self> {
        let mut out = Self::default();
        for (i, var) in h.libfunc.sig.branches[branch].vars.iter().enumerate() {
            if h.builtins[branch].contains(&i) {
                continue;
            }
            let name = h.type_name(var.ty);
            let (mut cells, mut nonzero) = (Vec::new(), Vec::new());
            let first = out.cells.len();
            if collect(h, var.ty, &mut cells, &mut nonzero).is_ok() {
                out.cells.extend(cells.into_iter().map(|cell| (Some(cell), name.clone())));
                let moved = nonzero.iter().map(|ats| ats.iter().map(|i| first + i).collect());
                out.nonzero.extend(moved);
            } else {
                let size = h.registry.type_size(var.ty).context("an output without a size")?;
                out.cells.extend((0..size).map(|_| (None, name.clone())));
                out.unknown.insert(name);
            }
        }
        Ok(out)
    }

    /// The first cell with a value that its type does not have, and the type. The cells of `owed` are
    /// left out, because a later operation checks them.
    pub(super) fn wrong(&self, values: &[BigInt], owed: &[usize]) -> Option<(usize, &str)> {
        let bad = (0..self.cells.len().min(values.len())).find(|i| {
            let cell = self.cells[*i].0.as_ref();
            !owed.contains(i) && cell.is_some_and(|cell| !cell.fit(&mut values[*i].clone()))
        });
        let zero = || {
            let groups = self.nonzero.iter().filter(|g| !g.iter().any(|i| owed.contains(i)));
            let zero = |i: &usize| values.get(*i).is_some_and(|v| reduce(v).is_zero());
            groups.filter(|g| g.iter().all(zero)).find_map(|g| g.first().copied())
        };
        bad.or_else(zero).map(|i| (i, self.cells[i].1.as_str()))
    }

    /// The same as Lean propositions about the cells `out0` and so on.
    pub(super) fn lean(&self, owed: &[usize]) -> Vec<String> {
        let value = |i: usize| format!("(out{i}.val : Int)");
        let mut out = Vec::new();
        for (i, (cell, _)) in self.cells.iter().enumerate() {
            let Some(cell) = cell.as_ref().filter(|_| !owed.contains(&i)) else { continue };
            let x = value(i);
            if let Some(choices) = &cell.choices {
                let all: Vec<_> = choices.iter().map(|v| format!("{x} = {}", reduce(v))).collect();
                out.push(format!("({})", all.join(" ∨ ")));
                continue;
            }
            out.extend(within(&x, &cell.range));
        }
        for group in self.nonzero.iter().filter(|g| !g.iter().any(|i| owed.contains(i))) {
            let all: Vec<_> = group.iter().map(|i| format!("{} = 0", value(*i))).collect();
            out.push(format!("¬({})", all.join(" ∧ ")));
        }
        out
    }
}

impl Inputs {
    pub(super) fn new(h: &Harness, names: Vec<ParameterName>, generics: &[&str]) -> Result<Self> {
        let (mut arguments, mut cells, mut nonzero) = (Vec::new(), Vec::new(), Vec::new());
        for t in &h.libfunc.sig.params {
            if is_builtin(&h.program, *t) {
                arguments.push(Argument::Builtin(h.type_name(*t)));
            } else {
                let first = cells.len();
                collect(h, *t, &mut cells, &mut nonzero)?;
                arguments.push(Argument::Cells { first, count: cells.len() - first });
            }
        }
        let mut constants = BTreeSet::new();
        for (_, i) in h.code() {
            let (Body::AssertEq(_, res) | Body::AddAp(res)) = &i.body else { continue };
            if let ResOperand::Imm(n) | ResOperand::BinOp(_, _, DerefOrImm::Imm(n)) = res {
                let n = reduce(n);
                let n = if &n * 2 > *P { n - &*P } else { n };
                constants.insert(n.abs());
                constants.insert(n);
            }
        }
        let generics = generics.iter().zip(&h.libfunc.args).filter_map(|(name, arg)| match arg {
            GenericArg::Value(n) => Some(((*name).to_owned(), Number::Int(n.clone()))),
            _ => None,
        });
        Ok(Self {
            arguments,
            cells,
            nonzero,
            names,
            constants: constants.into_iter().collect(),
            generics: generics.collect(),
        })
    }

    /// Cells of all arguments that are not builtins.
    pub(super) fn width(&self) -> usize {
        self.cells.len()
    }

    fn valid(&self, input: &Input) -> bool {
        self.nonzero.iter().all(|cells| cells.iter().any(|i| !input[*i].is_zero()))
    }

    fn edges(&self, cell: &Cell) -> Vec<BigInt> {
        if let Some(choices) = &cell.choices {
            return choices.clone();
        }
        let [lo, up] = &cell.range;
        let mut out = vec![lo.clone(), up - 1i32, lo + 1i32, up - 2i32, (lo + up) / 2i32];
        out.extend([0, 1, 2, 3, -1].map(BigInt::from));
        for bits in [8u32, 16, 32, 63, 64, 65, 96, 127, 128, 192, 250, 251] {
            let p = BigInt::one() << bits;
            out.extend([&p - 1i32, p.clone(), p + 1i32]);
        }
        for c in &self.constants {
            out.extend([c - 1i32, c.clone(), c + 1i32]);
        }
        let mut seen = BTreeSet::new();
        out.retain(|v| lo <= v && v < up && seen.insert(v.clone()));
        out
    }

    /// Up to `n` different inputs, the edges first.
    pub(super) fn generate(&self, n: usize, random: &mut Random) -> Vec<Input> {
        let edges: Vec<_> = self.cells.iter().map(|c| self.edges(c)).collect();
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        let mut keep = |input: Input, out: &mut Vec<Input>| {
            if self.valid(&input) && seen.insert(input.clone()) {
                out.push(input);
            }
        };
        // All corners, as far as they fit into a third of the inputs.
        let mut width = 1;
        while width < 8
            && edges.iter().map(|e| e.len().min(width + 1)).product::<usize>() <= n / 3 + 1
        {
            width += 1;
        }
        let sizes: Vec<_> = edges.iter().map(|e| e.len().min(width)).collect();
        for mut index in 0..sizes.iter().product::<usize>().min(n) {
            let mut input = Vec::new();
            for (e, size) in edges.iter().zip(&sizes) {
                input.push(e[index % size].clone());
                index /= size;
            }
            keep(input, &mut out);
        }
        for _ in 0..n * 20 {
            if out.len() >= n {
                break;
            }
            let mut input: Input = Vec::new();
            for (cell, edges) in self.cells.iter().zip(&edges) {
                let value = pick(cell, edges, &input, random);
                input.push(value);
            }
            keep(input, &mut out);
        }
        out
    }

    /// Up to `n` inputs for ways through the code that hardly any other input takes, such as the one
    /// behind `3 * a == b + 1000000`. The cells get their values one after the other. Where the
    /// conditions of a path then leave one value for a cell, it mostly gets that one.
    pub(super) fn aimed(&self, code: &Code<'_>, n: usize, random: &mut Random) -> Vec<Input> {
        let edges: Vec<_> = self.cells.iter().map(|c| self.edges(c)).collect();
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for _ in 0..4 * n {
            if out.len() >= n {
                break;
            }
            let mut known: Vec<Option<BigInt>> = vec![None; self.cells.len()];
            let mut order: Vec<_> = (0..known.len()).collect();
            let mut solved = false;
            while !order.is_empty() {
                let i = order.swap_remove(random.below(order.len()));
                // An error means a loop, which this does not follow.
                let Ok(paths) = code.ways(&self.places(&known)) else { return out };
                let cell = &self.cells[i];
                // The unknowns are numbered as the open cells are.
                let unknown = known[..i].iter().filter(|v| v.is_none()).count();
                let mut values = Vec::new();
                if !paths.is_empty() {
                    let open = known.iter().filter(|v| v.is_none()).count();
                    values = conditions(&paths[random.below(paths.len())], unknown, open);
                    values.retain_mut(|v| cell.fit(v));
                }
                let value = if values.is_empty() || random.below(8) == 0 {
                    let before: Input = known.iter().flatten().cloned().collect();
                    pick(cell, &edges[i], &before, random)
                } else {
                    solved = true;
                    values.swap_remove(random.below(values.len()))
                };
                known[i] = Some(value);
            }
            let input: Input = known.into_iter().flatten().collect();
            if solved && self.valid(&input) && seen.insert(input.clone()) {
                out.push(input);
            }
        }
        out
    }

    /// Another input with one other cell.
    pub(super) fn near(&self, input: &Input, random: &mut Random) -> Option<Input> {
        let mut out = input.clone();
        let i = random.below(self.cells.len());
        let cell = self.cells.get(i)?;
        out[i] = pick(cell, &self.edges(cell), input, random);
        (self.valid(&out) && out != *input).then_some(out)
    }

    /// The cells of the arguments for a walk through the code. Open ones have no value.
    pub(super) fn places(&self, known: &[Option<BigInt>]) -> Vec<Option<Value>> {
        let mut out = Vec::new();
        let mut builtins = 0;
        for a in &self.arguments {
            match a {
                Argument::Builtin(_) => {
                    out.push(Some(Value::Pointer(builtins, 0)));
                    builtins += 1;
                }
                Argument::Cells { first, count } => {
                    let cells = &known[*first..first + count];
                    let value = |v: &BigInt| Value::Felt(Linear::known(v));
                    out.extend(cells.iter().map(|v| v.as_ref().map(value)));
                }
            }
        }
        out
    }

    /// The integers among the generic arguments.
    pub(super) fn generics(&self) -> &Names {
        &self.generics
    }

    /// One name for every cell, as Lean goals use it.
    pub(super) fn cell_names(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (name, a) in self.names.iter().zip(&self.arguments) {
            let Argument::Cells { count, .. } = a else { continue };
            match name {
                ParameterName::Cells(names) => out.extend(names.iter().map(ToString::to_string)),
                ParameterName::Whole(name) | ParameterName::Buffer(name) => {
                    out.extend((0..*count).map(|i| format!("{name}_{i}")));
                }
            }
        }
        out
    }

    /// The cells of parameters that have a name for each, with their first and last value.
    pub(super) fn named(&self) -> Vec<(String, [BigInt; 2])> {
        let mut out = Vec::new();
        for (name, a) in self.names.iter().zip(&self.arguments) {
            let (ParameterName::Cells(names), Argument::Cells { first, .. }) = (name, a) else {
                continue;
            };
            for (i, name) in (*first..).zip(names) {
                let [lo, up] = self.cells[i].range.clone();
                let alone = self.nonzero.iter().any(|cells| cells == &[i]);
                let lo = if alone && lo.is_zero() { BigInt::one() } else { lo };
                out.push(((*name).to_string(), [lo, up - 1i32]));
            }
        }
        out
    }

    /// Every name that stands for an input: the parameters and, in Lean, their cells.
    pub(super) fn input_names(&self) -> BTreeSet<String> {
        let whole = self.names.iter().filter_map(|name| match name {
            ParameterName::Whole(name) => Some((*name).to_owned()),
            ParameterName::Cells(_) | ParameterName::Buffer(_) => None,
        });
        whole.chain(self.cell_names()).collect()
    }

    /// A name that would have two meanings: that of an output cell, or of a cell `p_0` of a parameter `p`.
    pub(super) fn ambiguous(&self) -> Option<String> {
        let names = self.cell_names();
        let twice = |i: usize| names[..i].contains(&names[i]);
        (0..names.len()).find(|i| twice(*i) || is_output(&names[*i])).map(|i| names[i].clone())
    }

    /// What the types say about the cells, as Lean propositions.
    pub(super) fn lean_ranges(&self, names: &[String]) -> Vec<String> {
        let cells = names.iter().zip(&self.cells).map(|(name, cell)| {
            if let Some(choices) = &cell.choices {
                let all: Vec<_> = choices.iter().map(|v| format!("{name} = {v}")).collect();
                format!("({})", all.join(" ∨ "))
            } else {
                let [lo, up] = &cell.range;
                format!("({lo} ≤ {name} ∧ {name} < {up})")
            }
        });
        let nonzero = self.nonzero.iter().map(|cells| {
            let all: Vec<_> = cells.iter().map(|i| format!("{} = 0", names[*i])).collect();
            format!("¬({})", all.join(" ∧ "))
        });
        cells.chain(nonzero).collect()
    }

    /// The input and the generic arguments under the names of the description.
    pub(super) fn names(&self, input: &Input) -> Names {
        let mut out = self.generics.clone();
        out.extend(self.cells(input));
        out
    }

    fn cells(&self, input: &Input) -> Names {
        let mut out = Names::new();
        for (argument, name) in self.arguments.iter().zip(&self.names) {
            let Argument::Cells { first, count } = argument else { continue };
            let cells = &input[*first..first + count];
            match name {
                ParameterName::Whole(name) => {
                    out.insert((*name).to_owned(), Number::List(cells.to_vec()));
                }
                ParameterName::Cells(names) => {
                    for (name, value) in names.iter().zip(cells) {
                        out.insert((*name).to_owned(), Number::Int(value.clone()));
                    }
                }
                ParameterName::Buffer(_) => {}
            }
        }
        out
    }

    /// For messages.
    pub(super) fn show(&self, input: &Input) -> String {
        let names: BTreeMap<_, _> = self.cells(input);
        let shown: Vec<_> = names
            .iter()
            .map(|(name, v)| match v {
                Number::Int(n) => format!("{name} = {n}"),
                Number::List(ns) => {
                    let ns: Vec<_> = ns.iter().map(ToString::to_string).collect();
                    format!("{name} = [{}]", ns.join(", "))
                }
                Number::Bool(b) => format!("{name} = {b}"),
            })
            .collect();
        shown.join(", ")
    }

    /// The immediates of the code, for the search.
    pub(super) fn constants(&self) -> &[BigInt] {
        &self.constants
    }
}

impl Cell {
    /// Brings an element of the field into the range of the cell, if it has a place there.
    fn fit(&self, v: &mut BigInt) -> bool {
        let [lo, up] = &self.range;
        *v = reduce(v);
        if *v >= *up {
            *v -= &*P;
        }
        let known = self.choices.as_ref().is_none_or(|all| all.contains(v));
        known && *lo <= *v && *v < *up
    }
}

/// The values that a path demands of an unknown, or else those at the limits of its range checks,
/// as far as the other values are known.
fn conditions(path: &Path, unknown: usize, open: usize) -> Vec<BigInt> {
    let mine = |e: &Linear| e.terms.contains_key(&unknown);
    let mut equations = path.equations.clone();
    let mut ranges = path.ranges.clone();
    // The unknowns after the open cells are cells of the code. Express them by the arguments.
    let hidden = |e: &Linear| e.terms.last_key_value().is_some_and(|(u, _)| *u >= open);
    while let Some(i) = equations.iter().position(hidden) {
        let Some((u, by)) = equations.swap_remove(i).solve() else { continue };
        let others = equations.iter_mut().chain(ranges.iter_mut().map(|r| &mut r.0));
        others.for_each(|e| e.replace(u, &by));
    }
    let equations = equations.iter().filter(|e| mine(e));
    let out: Vec<_> = equations.filter_map(|e| e.preimage(&BigInt::zero())).collect();
    if !out.is_empty() {
        return out;
    }
    let limits = ranges.iter().filter(|(e, _)| mine(e)).flat_map(|(e, bits)| {
        let limit = BigInt::one() << *bits;
        [BigInt::zero(), -BigInt::one(), &limit - 1i32, limit].map(|v| e.preimage(&v))
    });
    limits.flatten().collect()
}

/// A value for one cell. `before` has cells with values.
fn pick(cell: &Cell, edges: &[BigInt], before: &Input, r: &mut Random) -> BigInt {
    let [lo, up] = &cell.range;
    if cell.choices.is_some() {
        return edges[r.below(edges.len())].clone();
    }
    let inside = |v: BigInt| (lo <= &v && &v < up).then_some(v);
    let value = match r.below(10) {
        0..=3 => Some(edges[r.below(edges.len())].clone()),
        // Related to an earlier cell, which finds equal values and sums at a limit.
        4..=6 if !before.is_empty() => {
            let other = &before[r.below(before.len())];
            let off = BigInt::from(r.below(3)) - 1i32;
            let factor = r.within(&[BigInt::zero(), BigInt::from(8)]);
            inside(match r.below(4) {
                0 => other + off,
                1 => up - other + off,
                2 if !other.is_zero() => (up - 1i32) / other + off,
                _ => other * factor + off,
            })
        }
        // Any length.
        7 | 8 => {
            let bits = 1 + r.below(usize::try_from((up - lo).bits()).unwrap_or(1));
            inside(lo + r.within(&[BigInt::zero(), BigInt::one() << bits]))
        }
        _ => None,
    };
    value.unwrap_or_else(|| r.within(&cell.range))
}

#[cfg(test)]
mod tests {
    use super::{P, within};

    #[test]
    fn a_range_of_negative_numbers_ends_at_the_prime() {
        let of = |lo: i32, up: i32| within("x", &[lo.into(), up.into()]);
        let near = |n: i32| (&*P - n).to_string();
        assert_eq!(of(0, 256), Some("(x < 256)".into()));
        assert_eq!(of(3, 9), Some("(3 ≤ x ∧ x < 9)".into()));
        assert_eq!(of(-5, 9), Some(format!("(x < 9 ∨ {} ≤ x)", near(5))));
        assert_eq!(of(-5, 0), Some(format!("({} ≤ x)", near(5))));
        assert_eq!(of(-5, -2), Some(format!("({} ≤ x ∧ x < {})", near(5), near(2))));
        assert_eq!(within("x", &[0.into(), P.clone()]), None);
    }
}
