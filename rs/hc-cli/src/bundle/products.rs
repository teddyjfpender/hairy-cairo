//! Compute wide products in the field where the operands are short enough.
//!
//! A checked claim about a product of two words costs about as much as thirty steps. A field
//! element holds 250 bits, so if the high limbs are short the cross products can be added there and
//! split once, and a low product with a short factor needs no claim either. The laws are
//! `Improve.Laws.claim` and `Improve.Laws.field`. The bounds come from `widths`, and the improvement
//! checker finds its own, so nothing here is trusted. There is no structural certificate.

use std::collections::BTreeMap;

use anyhow::{Context, Result, ensure};
use hc_sierra::{SierraProgram, Statement};
use num_bigint::BigInt;
use serde_json::{Value, json};

use super::emit::{Sheet, id, number, ty};
use super::improve::Keep;
use super::inline::{Costs, Index, Product, fallthrough, valid};
use super::narrow::{Roles, Templates};
use super::widths::{self, Operands};

/// Which high limbs can differ from zero, and whether a low limb is short.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Kind {
    first: bool,
    second: bool,
    field: bool,
}

fn select(x: &Operands) -> Option<Kind> {
    let [[low, high], [low2, high2]] = x.limbs.map(|limbs| limbs.map(|b| b.max));
    let kind =
        Kind { first: high > 0, second: high2 > 0, field: low < 1 << 123 || low2 < 1 << 123 };
    // One claim without a cross product is a variant of `narrow`.
    (high.max(high2) <= 1 << 122 && (kind.field || kind.first || kind.second)).then_some(kind)
}

/// The body of one replacement. Variables are numbered in order.
struct Body<'a> {
    sheet: &'a mut Sheet,
    start: usize,
    types: &'a Roles<'a>,
    felt: u64,
    kind: Kind,
    last: u64,
}

impl Body<'_> {
    fn fresh<const N: usize>(&mut self) -> [u64; N] {
        std::array::from_fn(|_| {
            self.last += 1;
            self.last
        })
    }

    fn op<const N: usize>(&mut self, name: &str, params: &[Value], args: &[u64]) -> [u64; N] {
        let outs = self.fresh();
        self.sheet.op(name, params, args, &outs);
        outs
    }

    fn copy(&mut self, x: u64) -> [u64; 2] {
        self.op("dup", &[ty(self.types.limb.0)], &[x])
    }

    fn forget(&mut self, x: u64) {
        self.sheet.op("drop", &[ty(self.types.limb.0)], &[x], &[]);
    }

    fn felt(&mut self, x: u64) -> u64 {
        let [y] = self.op("u128_to_felt252", &[], &[x]);
        y
    }

    fn store(&mut self, x: u64) -> u64 {
        let [y] = self.op("store_temp", &[ty(self.felt)], &[x]);
        y
    }

    fn times(&mut self, x: u64, y: u64) -> u64 {
        let (x, y) = (self.felt(x), self.felt(y));
        let [z] = self.op("felt252_mul", &[], &[x, y]);
        self.store(z)
    }

    fn plus(&mut self, x: u64, y: u64) -> u64 {
        let [z] = self.op("felt252_add", &[], &[x, y]);
        self.store(z)
    }

    /// Returns on this path.
    fn done(&mut self, rc: u64, low: u64, high: u64, over: u8) {
        let t = self.types;
        let [unit] = self.op("struct_construct", &[ty(t.unit.0)], &[]);
        let [flag] = self.op("enum_init", &[ty(t.boolean.0), number(&over.into())], &[unit]);
        let [word] = self.op("struct_construct", &[ty(t.wide.0)], &[low, high]);
        let [pair] = self.op("struct_construct", &[ty(t.pair.0)], &[word, flag]);
        let [rc] = self.op("store_temp", &[ty(t.rc.0)], &[rc]);
        let [pair] = self.op("store_temp", &[ty(t.pair.0)], &[pair]);
        self.sheet.ret(&[rc, pair]);
    }

    /// Branch 0 has the word, branch 1 the high and the low word.
    fn split(&mut self, rc: u64, x: u64) -> ([u64; 2], [u64; 3], super::emit::Label) {
        let (one, two) = (self.fresh(), self.fresh());
        let label = self.sheet.fork("u128s_from_felt252", &[rc, x], [&one, &two]);
        (one, two, label)
    }

    /// `limbs` are those of the operands, `low` is the low word of the result, and `carry` the high
    /// half of the low product, or zero.
    fn close(&mut self, rc: u64, limbs: [Option<u64>; 4], low: u64, carry: Option<u64>) {
        let [low1, high1, low2, high2] = limbs;
        if !self.kind.first && !self.kind.second {
            let high = carry.unwrap_or_else(|| {
                let zero = self.sheet.constant(&[ty(self.types.limb.0), number(&BigInt::ZERO)]);
                let [z] = self.op("const_as_immediate", &[ty(zero)], &[]);
                z
            });
            return self.done(rc, low, high, 0);
        }
        let mut sum = carry.map(|c| self.felt(c));
        let both = self.kind.first && self.kind.second;
        let mut tests = Vec::new();
        // The checker compares terms, so keep the order of the factors in the law.
        for (low, high, high_first) in [(low1, high2, false), (low2, high1, true)] {
            if let (Some(x), Some(mut z)) = (low, high) {
                if both {
                    let [kept, used] = self.copy(z);
                    tests.push(kept);
                    z = used;
                }
                let p = if high_first { self.times(z, x) } else { self.times(x, z) };
                sum = Some(match sum {
                    Some(s) => self.plus(s, p),
                    None => p,
                });
            }
        }
        let Some(sum) = sum else { return };
        let ([rc, high], [rc2, over, high2], wrap) = self.split(rc, sum);
        if let [second, first] = tests[..] {
            let [some] = self.fresh();
            let label = self.sheet.fork("u128_is_zero", &[first], [&[], &[some]]);
            self.forget(second);
            self.done(rc, low, high, 0);
            self.sheet.land(&label, self.start);
            self.forget_some(some);
            let [some] = self.fresh();
            let label = self.sheet.fork("u128_is_zero", &[second], [&[], &[some]]);
            self.done(rc, low, high, 0);
            self.sheet.land(&label, self.start);
            self.forget_some(some);
            self.done(rc, low, high, 1);
        } else {
            self.done(rc, low, high, 0);
        }
        self.sheet.land(&wrap, self.start);
        self.forget(over);
        for x in tests {
            self.forget(x);
        }
        self.done(rc2, low, high2, 1);
    }

    fn forget_some(&mut self, x: u64) {
        let some = self.sheet.plain("NonZero", &[ty(self.types.limb.0)]);
        self.sheet.op("drop", &[ty(some)], &[x], &[]);
    }

    fn build(mut self) {
        let wide = [ty(self.types.wide.0)];
        let [low1, high1] = self.op("struct_deconstruct", &wide, &[1]);
        let [low2, high2] = self.op("struct_deconstruct", &wide, &[2]);
        let Kind { first, second, field } = self.kind;
        let keep = |body: &mut Self, x: u64, wanted: bool| {
            if !wanted {
                body.forget(x);
            }
            wanted.then_some(x)
        };
        let (high1, high2) = (keep(&mut self, high1, first), keep(&mut self, high2, second));
        let again = |body: &mut Self, x: u64, wanted: bool| {
            if wanted {
                let [x, y] = body.copy(x);
                (x, Some(y))
            } else {
                (x, None)
            }
        };
        let (low1, spare1) = again(&mut self, low1, second);
        let (low2, spare2) = again(&mut self, low2, first);
        let limbs = [spare1, high1, spare2, high2];
        if field {
            let product = self.times(low1, low2);
            let ([rc, low], [rc2, carry, rest], label) = self.split(0, product);
            self.close(rc, limbs, low, None);
            self.sheet.land(&label, self.start);
            self.close(rc2, limbs, rest, Some(carry));
        } else {
            let [high, low, claim] = self.op("u128_guarantee_mul", &[], &[low1, low2]);
            let [rc] = self.op("u128_mul_guarantee_verify", &[], &[0, claim]);
            self.close(rc, limbs, low, Some(high));
        }
    }
}

struct Helpers {
    sheet: Sheet,
    made: BTreeMap<(usize, Kind), u64>,
    added: Vec<Value>,
    last: u64,
}

impl Helpers {
    /// The declaration that calls the replacement of `callee`.
    fn call(&mut self, p: &SierraProgram, callee: usize, kind: Kind) -> Option<u64> {
        if let Some(&lib) = self.made.get(&(callee, kind)) {
            return Some(lib);
        }
        let f = &p.functions[callee];
        let types = Roles::new(p, f)?;
        let base = p.statements.len();
        let start = base + self.sheet.rows.len();
        self.last += 1;
        let felt = self.sheet.plain("felt252", &[]);
        Body { sheet: &mut self.sheet, start: base, types: &types, felt, kind, last: 2 }.build();
        let list = |ts: &[hc_sierra::TypeId]| ts.iter().map(|t| id(t.0)).collect::<Vec<_>>();
        self.added.push(json!({
            "id": id(self.last), "entry_point": start,
            "signature": {"param_types": list(&f.param_types), "ret_types": list(&f.ret_types)},
            "params": f.param_types.iter().enumerate()
                .map(|(i, t)| json!({"id": id(i as u64), "ty": id(t.0)})).collect::<Vec<_>>(),
        }));
        let lib = self.sheet.lib("function_call", &[json!({"UserFunc": id(self.last)})]);
        self.made.insert((callee, kind), lib);
        Some(lib)
    }
}

pub(super) fn apply(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let index = Index::new(&p)?;
    let templates = Templates::read()?;
    let mut known = BTreeMap::new();
    let mut helpers = Helpers {
        sheet: Sheet::new(input)?,
        made: BTreeMap::new(),
        added: vec![],
        last: p.functions.iter().map(|f| f.id.0).max().unwrap_or_default(),
    };
    let mut doc = input.clone();
    let mut sites = Vec::new();
    for (pc, facts) in widths::operands(input, true)? {
        let Some(kind) = select(&facts).filter(|_| keep.allows(pc)) else { continue };
        let Statement::Invoke(inv) = &p.statements[pc] else { continue };
        let Some(&callee) = index.targets.get(&inv.libfunc) else { continue };
        let product = *known
            .entry(callee)
            .or_insert_with(|| templates.recognize(&p, &index, callee).is_some());
        if !product
            || entries.contains_key(&p.functions[callee].entry)
            || fallthrough(inv).is_none()
        {
            continue;
        }
        let lib = helpers.call(&p, callee, kind).context("a product without its types")?;
        doc["statements"][pc]["Invocation"]["libfunc_id"] = id(lib);
        sites.push(json!({"call": pc, "first": kind.first, "second": kind.second,
            "field": kind.field}));
    }
    let count = sites.len();
    let cert = json!({"format": "hc-products/v1", "sites": sites});
    if count == 0 {
        return Ok((input.clone(), entries.clone(), cert));
    }
    let rows = helpers.sheet.finish(&mut doc)?;
    doc["statements"].as_array_mut().context("missing statements")?.extend(rows);
    doc["funcs"].as_array_mut().context("missing functions")?.extend(helpers.added);
    let product = (doc, entries.clone(), cert);
    valid(&product).context("compiling the products")?;
    Ok(product)
}
