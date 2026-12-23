//! Divide a `u256` by a constant one limb at a time.
//!
//! `u256_safe_divmod` proves a full product with any divisor. If the divisor is a constant of one
//! limb, two short divisions of bounded integers do the same, and one is enough for a multiple of
//! `2^128`. The improvement checker compares both as `Improve.longDivision`, so nothing here is
//! trusted. There is no structural certificate.
//!
//! A mask and a shift divide one value twice, and each keeps half of the result. The second
//! division then takes its half from the first.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use anyhow::{Context, Result, anyhow, ensure};
use hc_compile::registry::Registry;
use hc_sierra::{BranchTarget, Invocation, SierraProgram, Statement};
use num_bigint::BigInt;
use serde_json::{Value, json};

use super::emit::{Sheet, number, ty};
use super::improve::Keep;
use super::inline::{Costs, Index, Product, fallthrough, valid};
use super::widths::{self, Operands};

/// Rows `first..=last` become the new ones.
struct Site {
    last: usize,
    range: [u64; 2],
    operand: u64,
    divisor: u64,
    quotient: Option<u64>,
    rest: Option<u64>,
}

impl Site {
    /// The half that this one drops, if `next` wants exactly that.
    fn spare(&self, next: &Self) -> Option<u64> {
        match (self.quotient, self.rest, next.quotient, next.rest) {
            (None, Some(_), Some(x), None) | (Some(_), None, None, Some(x)) => Some(x),
            _ => None,
        }
    }
}

struct Program<'a> {
    p: &'a SierraProgram,
    index: &'a Index<'a>,
}

impl Program<'_> {
    /// A statement that only goes on to the next one.
    fn plain(&self, pc: usize) -> Option<(&str, &Invocation, Vec<u64>)> {
        let Statement::Invoke(inv) = self.p.statements.get(pc)? else { return None };
        let out = fallthrough(inv)?;
        let name = self.index.declarations.get(&inv.libfunc)?.generic.as_str();
        Some((name, inv, out.results.iter().map(|v| v.0).collect()))
    }

    /// The division at `pc`, with the drops and the check of its claim that follow.
    fn site(&self, pc: usize) -> Option<Site> {
        let ("u256_safe_divmod", inv, outs) = self.plain(pc)? else { return None };
        let ([start, operand, divisor], [range, quotient, rest, claim]) =
            (inv.args.as_slice(), outs.as_slice())
        else {
            return None;
        };
        let mut site = Site {
            last: pc,
            range: [start.0, 0],
            operand: operand.0,
            divisor: divisor.0,
            quotient: Some(*quotient),
            rest: Some(*rest),
        };
        for last in pc + 1..pc + 4 {
            if self.index.incoming.contains(&last) {
                return None;
            }
            let (name, inv, outs) = self.plain(last)?;
            let args: Vec<_> = inv.args.iter().map(|v| v.0).collect();
            match (name, args.as_slice(), outs.as_slice()) {
                ("drop", [x], []) if x == quotient => site.quotient = None,
                ("drop", [x], []) if x == rest => site.rest = None,
                ("u128_mul_guarantee_verify", args, [out]) if args == [*range, *claim] => {
                    (site.last, site.range[1]) = (last, *out);
                    return Some(site);
                }
                _ => return None,
            }
        }
        None
    }

    /// Rows that keep every cell in reach, without a branch.
    fn quiet(&self, mut rows: Range<usize>) -> bool {
        rows.len() <= 20
            && rows.all(|pc| {
                !self.index.incoming.contains(&pc)
                    && self.plain(pc).is_some_and(|(name, ..)| {
                        name.starts_with("struct_")
                            || matches!(
                                name,
                                "const_as_immediate"
                                    | "drop"
                                    | "dup"
                                    | "rename"
                                    | "snapshot_take"
                                    | "store_temp"
                            )
                    })
            })
    }

    /// The row before `pc` that stores `x`, if nothing else can see it, and what it stores.
    fn stored(&self, pc: usize, x: u64) -> Option<(usize, u64)> {
        let mut made = BTreeSet::new();
        for row in (0..pc).rev() {
            if self.index.incoming.contains(&(row + 1)) {
                return None;
            }
            let (name, inv, outs) = self.plain(row)?;
            if outs.contains(&x) {
                let [from] = inv.args.as_slice() else { return None };
                return (name == "store_temp" && !made.contains(&from.0)).then_some((row, from.0));
            }
            made.extend(outs);
        }
        None
    }
}

struct Writer<'a> {
    sheet: &'a mut Sheet,
    limb: u64,
    wide: u64,
    last: u64,
}

impl Writer<'_> {
    fn fresh(&mut self) -> u64 {
        self.last += 1;
        self.last
    }

    fn op<const N: usize>(&mut self, name: &str, params: &[Value], args: &[u64]) -> [u64; N] {
        let outs = std::array::from_fn(|_| self.fresh());
        self.sheet.op(name, params, args, &outs);
        outs
    }

    fn bounded(&mut self, low: &BigInt, high: &BigInt) -> u64 {
        self.sheet.plain("BoundedInt", &[number(low), number(high)])
    }

    /// The constant `n` and its type.
    fn literal(&mut self, n: &BigInt, divisor: bool) -> [u64; 2] {
        let t = self.bounded(n, n);
        let mut c = self.sheet.constant(&[ty(t), number(n)]);
        if divisor {
            let some = self.sheet.plain("NonZero", &[ty(t)]);
            c = self.sheet.constant(&[ty(some), ty(c)]);
        }
        let [x] = self.op("const_as_immediate", &[ty(c)], &[]);
        if !divisor {
            return [x, t];
        }
        let some = self.sheet.plain("NonZero", &[ty(t)]);
        let [x] = self.op("store_temp", &[ty(some)], &[x]);
        [x, t]
    }

    /// `x / c` and `x % c` with their types, where `x` is at most `max`.
    fn divide(
        &mut self,
        range: [u64; 2],
        [value, limb]: [u64; 2],
        max: &BigInt,
        c: &BigInt,
    ) -> [[u64; 2]; 2] {
        let [by, divisor] = self.literal(c, true);
        let zero = BigInt::ZERO;
        let types = [self.bounded(&zero, &(max / c)), self.bounded(&zero, &(c - 1))];
        let [q, r] = [self.fresh(), self.fresh()];
        self.sheet.op(
            "bounded_int_div_rem",
            &[ty(limb), ty(divisor)],
            &[range[0], value, by],
            &[range[1], q, r],
        );
        [[q, types[0]], [r, types[1]]]
    }

    fn store(&mut self, x: u64, t: u64) -> u64 {
        let [y] = self.op("store_temp", &[ty(t)], &[x]);
        y
    }

    /// `out` is the word with these limbs. Without `out` they are dropped.
    fn word(&mut self, out: Option<u64>, limbs: [Option<[u64; 2]>; 2]) {
        let mut parts = [0; 2];
        for (part, limb) in parts.iter_mut().zip(limbs) {
            match (out, limb) {
                (None, Some([x, t])) => self.sheet.op("drop", &[ty(t)], &[x], &[]),
                (None, None) => {}
                (Some(_), Some([x, t])) if t == self.limb => *part = x,
                (Some(_), Some([x, t])) => {
                    [*part] = self.op("upcast", &[ty(t), ty(self.limb)], &[x]);
                }
                (Some(_), None) => {
                    let c = self.sheet.constant(&[ty(self.limb), number(&BigInt::ZERO)]);
                    let [x] = self.op("const_as_immediate", &[ty(c)], &[]);
                    *part = self.store(x, self.limb);
                }
            }
        }
        if let Some(out) = out {
            self.sheet.op("struct_construct", &[ty(self.wide)], &parts, &[out]);
        }
    }

    /// Consume the operands of a division whose result is known.
    fn finish(&mut self, types: &[u64; 2], s: &Site) {
        self.sheet.op("drop", &[ty(types[0])], &[s.operand], &[]);
        self.sheet.op("drop", &[ty(types[1])], &[s.divisor], &[]);
        self.pass(s.range);
    }

    fn pass(&mut self, range: [u64; 2]) {
        let rc = self.sheet.plain("RangeCheck", &[]);
        self.sheet.op("rename", &[ty(rc)], &range[..1], &range[1..]);
    }

    fn build(&mut self, found: &Found) {
        let Found { site: s, divisor, facts, types, .. } = found;
        self.sheet.op("drop", &[ty(types[1])], &[s.divisor], &[]);
        let limb = BigInt::from(1u8) << 128;
        let most: BigInt = &limb - 1;
        let u128 = self.limb;
        let [low, high] = self.op("struct_deconstruct", &[ty(self.wide)], &[s.operand]);
        if divisor[0] == 0 {
            let c = BigInt::from(divisor[1]);
            let [q, r] = if divisor[1] == 1 {
                self.pass(s.range);
                [Some([high, u128]), None]
            } else {
                self.divide(s.range, [high, u128], &most, &c).map(Some)
            };
            self.word(s.quotient, [q, None]);
            self.word(s.rest, [Some([low, u128]), r]);
            return;
        }
        let c = BigInt::from(divisor[0]);
        if facts.limbs[0][1].max == 0 {
            self.word(None, [Some([high, u128]), None]);
            let [q, r] = self.divide(s.range, [low, u128], &most, &c);
            self.word(s.quotient, [Some(q), None]);
            self.word(s.rest, [Some(r), None]);
            return;
        }
        let between = self.fresh();
        let [q1, [r1, small]] = self.divide([s.range[0], between], [high, u128], &most, &c);
        let [k, unit] = self.literal(&limb, false);
        let [shifted] = self.op("bounded_int_mul", &[ty(small), ty(unit)], &[r1, k]);
        let t = self.bounded(&BigInt::ZERO, &((&c - 1) * &limb));
        let shifted = self.store(shifted, t);
        // The checker compares terms, so keep the order of the operands.
        let [sum] = self.op("bounded_int_add", &[ty(t), ty(u128)], &[shifted, low]);
        let max: BigInt = &c * &limb - 1;
        let t = self.bounded(&BigInt::ZERO, &max);
        let sum = self.store(sum, t);
        let [q0, r0] = self.divide([between, s.range[1]], [sum, t], &max, &c);
        self.word(s.quotient, [Some(q0), Some(q1)]);
        self.word(s.rest, [Some(r0), None]);
    }
}

/// A division to replace.
struct Found {
    pc: usize,
    site: Site,
    divisor: [u128; 2],
    facts: Operands,
    /// Of the operand and the divisor.
    types: [u64; 2],
}

/// The divisor, if it is a constant that the short divisions take.
fn constant(x: &Operands) -> Option<[u128; 2]> {
    let [_, [low, high]] = x.limbs;
    if low.min != low.max || high.min != high.max {
        return None;
    }
    // `bounded_int_div_rem` multiplies the divisor by `2^128` in the field.
    match [low.min, high.min] {
        [0, c] if c > 0 && c < 1 << 122 => Some([0, c]),
        [c, 0] if c > 1 && c < 1 << 122 => Some([c, 0]),
        _ => None,
    }
}

pub(super) fn apply(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let index = Index::new(&p)?;
    let program = Program { p: &p, index: &index };
    let registry = Registry::new(&p).map_err(|e| anyhow!("{e}"))?;
    let mut sheet = Sheet::new(input)?;
    let mut sites = Vec::new();
    let mut gone = BTreeSet::new();
    let mut found = Vec::new();
    for (pc, facts) in widths::divisions(input)? {
        let Some(divisor) = constant(&facts).filter(|_| keep.allows(pc)) else { continue };
        let Some(mut site) = program.site(pc) else { continue };
        let Some(types) = types(&registry, &p, pc) else { continue };
        if let Some((row, from)) = program.stored(pc, site.divisor) {
            gone.insert(row);
            site.divisor = from;
        }
        sites.push(json!({"call": pc, "low": divisor[0].to_string(),
            "high": divisor[1].to_string()}));
        found.push(Found { pc, site, divisor, facts, types });
    }
    // Old rows to replace, up to the last one.
    let mut new: BTreeMap<usize, (usize, Vec<Value>)> = BTreeMap::new();
    let limb = p.types.iter().find(|t| t.long.generic == "u128").map_or(0, |t| t.id.0);
    let mut w = Writer { sheet: &mut sheet, limb, wide: 0, last: index.largest };
    let mut rest = found.into_iter().peekable();
    while let Some(mut first) = rest.next() {
        w.wide = first.types[0];
        let twin = rest.next_if(|next| {
            first.facts.origin.is_some()
                && first.facts.origin == next.facts.origin
                && first.divisor == next.divisor
                && first.site.spare(&next.site).is_some()
                && program.quiet(first.site.last + 1..next.pc)
        });
        if let Some(Found { pc, site, .. }) = twin
            && let Some(out) = first.site.spare(&site)
        {
            let kept = w.fresh();
            for half in [&mut first.site.quotient, &mut first.site.rest] {
                half.get_or_insert(kept);
            }
            w.finish(&first.types, &site);
            w.sheet.op("rename", &[ty(w.wide)], &[kept], &[out]);
            new.insert(pc, (site.last, std::mem::take(&mut w.sheet.rows)));
        }
        w.build(&first);
        new.insert(first.pc, (first.site.last, std::mem::take(&mut w.sheet.rows)));
    }
    let count = sites.len();
    let cert = json!({"format": "hc-divisions/v1", "sites": sites});
    if count == 0 {
        return Ok((input.clone(), entries.clone(), cert));
    }
    let mut doc = input.clone();
    let (rows, image) = splice(&p, input, new, &gone)?;
    sheet.finish(&mut doc)?;
    doc["statements"] = Value::Array(rows);
    for (f, old) in
        doc["funcs"].as_array_mut().context("missing functions")?.iter_mut().zip(&p.functions)
    {
        f["entry_point"] = json!(image[old.entry]);
    }
    let moved = entries.iter().map(|(&pc, &price)| (image[pc], price)).collect();
    let product = (doc, moved, cert);
    valid(&product).context("compiling the divisions")?;
    Ok(product)
}

/// The types of the operand and the divisor.
fn types(registry: &Registry, p: &SierraProgram, pc: usize) -> Option<[u64; 2]> {
    let Statement::Invoke(inv) = &p.statements[pc] else { return None };
    let [_, wide, some] = registry.libfunc(inv.libfunc)?.sig.params.as_slice() else { return None };
    Some([wide.0, some.0])
}

/// Exchange rows and find the new place of each old one.
fn splice(
    p: &SierraProgram,
    input: &Value,
    mut new: BTreeMap<usize, (usize, Vec<Value>)>,
    gone: &BTreeSet<usize>,
) -> Result<(Vec<Value>, Vec<usize>)> {
    let old = input["statements"].as_array().context("missing statements")?;
    let mut rows = Vec::with_capacity(old.len());
    let mut image = Vec::with_capacity(old.len());
    let mut moved = Vec::new();
    let mut pc = 0;
    while pc < old.len() {
        image.push(rows.len());
        if let Some((last, body)) = new.remove(&pc) {
            image.resize(last + 1, rows.len());
            rows.extend(body);
            pc = last + 1;
            continue;
        }
        if !gone.contains(&pc) {
            moved.push((rows.len(), pc));
            rows.push(old[pc].clone());
        }
        pc += 1;
    }
    for (at, pc) in moved {
        if let Statement::Invoke(inv) = &p.statements[pc] {
            for (i, b) in inv.branches.iter().enumerate() {
                if let BranchTarget::Statement(q) = b.target {
                    rows[at]["Invocation"]["branches"][i]["target"] =
                        json!({"Statement": image[q]});
                }
            }
        }
    }
    Ok((rows, image))
}
