//! Small arithmetic kernels collected from source, shared by advice and measured search.
//! All edits here are suggestions. The parser knows syntax, not trait resolution.
mod bit_index;
mod packed;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive};

use super::cost::Rule;
use super::effects::{Library, simple_let};
use super::lanes::bindings;
use super::rules::suggestion;
use super::suggest::{Edit, Here, Safety, Suggestion};
use super::tree::{Node, Tree};

/// Reading a literal is useful even without full name resolution. Never guess the value of a
/// missing or multiply defined constant from its name. Generated specializations must also
/// guard the values at the point of use.
#[derive(Default)]
pub(super) struct Kernels {
    literals: BTreeMap<String, Option<BigUint>>,
    powers: BTreeSet<String>,
}

fn number(text: &str) -> Option<BigUint> {
    let raw = text.replace('_', "");
    let (digits, base) = raw.strip_prefix("0x").map_or((raw.as_str(), 10), |hex| (hex, 16));
    if digits.len() > 78 || !text.as_bytes().first()?.is_ascii_digit() {
        return None;
    }
    BigUint::parse_bytes(digits.as_bytes(), base)
}

fn power_of_two(n: &BigUint) -> Option<u32> {
    let bit = u32::try_from(n.bits().checked_sub(1)?).ok()?;
    (bit < 256 && n == &(BigUint::one() << bit)).then_some(bit)
}

impl Kernels {
    pub(super) fn read(trees: &[Tree], library: &Library) -> Self {
        let mut out = Self::default();
        for tree in trees.iter().filter(|t| !t.broken) {
            for at in (0..tree.len()).filter(|&at| tree.is(at, "ItemConstant")) {
                let tokens = tree.tokens(at);
                let Some((_, decl)) = tokens.split_once("const ") else { continue };
                let Some((name, value)) = decl.split_once(':') else { continue };
                let n = value.split_once('=').and_then(|(ty, expr)| {
                    matches!(ty, "u8" | "u16" | "u32" | "u64" | "u128" | "u256")
                        .then(|| number(expr.strip_suffix(';')?))?
                });
                out.literals.entry(name.to_owned()).and_modify(|v| *v = None).or_insert(n);
            }
        }
        for function in &library.functions {
            if function.params.len() != 2
                || function.returns.as_deref() != Some("T")
                || library.named(&function.name).count() != 1
            {
                continue;
            }
            let tree = &trees[function.file];
            let body = tree.tokens(function.body);
            if binary_power(&body, &function.params[0].name, &function.params[1].name) {
                out.powers.insert(function.name.clone());
            }
        }
        out
    }

    pub(super) fn value(&self, name: &str) -> Option<BigUint> {
        let name = name.strip_suffix(".into()").unwrap_or(name);
        number(name).or_else(|| self.literals.get(name)?.clone())
    }

    fn bit(&self, name: &str) -> Option<u32> {
        power_of_two(&self.value(name)?)
    }

    pub(super) fn find(&self, here: &Here) -> Vec<Suggestion> {
        let tree = here.tree;
        let mut out = Vec::new();
        if tree
            .identifiers(here.function.node)
            .any(|n| n.starts_with("hc_") || n.starts_with("HC_"))
        {
            return out;
        }
        out.extend(self.packed_access(here));
        out.extend(self.bit_index(here));
        if let Some(sum) = self.packed_sum(here) {
            out.push(sum);
        }
        if let Some(table) = self.table(here) {
            out.push(table);
        }
        if let Some(div) = round_div(here) {
            out.push(div);
        }
        if let Some(slice) = self.slices(here, false) {
            out.push(slice);
        }
        for suggestion in &mut out {
            suggestion.safety = Safety::Review;
        }
        out
    }

    /// Keep the original call for exponents outside the table. This includes the overflow
    /// behaviour at 256, where returning zero or masking the exponent would be incorrect.
    fn table(&self, here: &Here) -> Option<Suggestion> {
        if self.powers.is_empty() {
            return None;
        }
        let tree = here.tree;
        let mut places = vec![];
        let mut edits = vec![];
        let mut first = None;
        let mut helper = None;
        for call in tree.inside(here.function.body).filter(|&i| tree.is(i, "ExprFunctionCall")) {
            let path = tree.callee(call);
            let [name] = path.as_slice() else { continue };
            if !self.powers.contains(*name)
                || tree.parent(call).is_some_and(|p| {
                    tree.is(p, "ExprBinary")
                        && tree.children(p).last() == Some(&call)
                        && tree.children(p).get(1).is_some_and(|&op| tree.is(op, "TerminalDot"))
                })
            {
                continue;
            }
            let args = tree.args(call);
            let [(false, base), (false, exp)] = args.as_slice() else { continue };
            if tree.tokens(*base) != "2_u256"
                || !tree.tokens(call).starts_with(&format!("{name}(2_u256,"))
            {
                continue;
            }
            let range = tree.range(call);
            if places.iter().any(|&(_, end)| end > range.0) {
                continue;
            }
            first.get_or_insert(call);
            places.push(range);
            if helper.is_some_and(|old| old != *name) {
                return None;
            }
            helper = Some(*name);
            let code = format!("hc_pow2({})", tree.text(*exp));
            edits.push(here.edit(range, code));
        }
        let end = tree.text.len();
        let name = helper?;
        if !tree.text.ends_with('\n')
            || tree.identifiers(0).any(|id| id == "hc_pow2")
            || tree.around(here.function.node).any(|i| tree.is(i, "ItemModule"))
        {
            return None;
        }
        edits.push(here.edit((end, end), power_lookup(name)));
        let mut s = suggestion(here, "power-table", first?, Rule::All(places), edits);
        s.title = "Look up one-bit masks in a half-width table".into();
        s.reason="Replace variable-length binary exponentiation by indexing one of 128 bits and selecting the limb. The estimate counts the original calls.".into();
        s.assumes="The called function is the matched integer power implementation. Check the binding, class size, limb boundary and overflow cases.".into();
        Some(s)
    }

    fn packed_sum(&self, here: &Here) -> Option<Suggestion> {
        let tree = here.tree;
        let block = here.function.body;
        let list = tree.child(block, "StatementList")?;
        let &[guard, convert, index, total, repeat, tail] = tree.children(list) else {
            return None;
        };
        let [input, start, end] = here.function.params.as_slice() else { return None };
        if input.ty != "felt252"
            || start.ty != "u8"
            || end.ty != "u8"
            || here.function.returns.as_deref() != Some("u64")
            || here.function.params.iter().any(|p| p.by_ref)
        {
            return None;
        }
        let tokens = tree.tokens(repeat);
        let vars = bindings(SUM, &tokens)?;
        let (word, i, sum) = (vars["word"], vars["i"], vars["sum"]);
        if vars["start"] != start.name
            || vars["end"] != end.name
            || tree.tokens(convert) != format!("let mut {word}:u256={}.into();", input.name)
            || tree.tokens(index) != format!("let mut {i}:u8=0;")
            || tree.tokens(total) != format!("let mut {sum}:u64=0;")
            || tree.tokens(tail) != sum
            || !tree.tokens(guard).starts_with(&format!("assert({}<=", end.name))
        {
            return None;
        }
        let width = self.bit(vars["radix"])?;
        let count =
            tree.tokens(guard).split_once("<=")?.1.split_once(',')?.0.parse::<u32>().ok()?;
        let mask = self.value(vars["mask"])?.to_u64()?;
        if !fits(width, count) || mask != (1u64 << width) - 1 {
            return None;
        }
        let (start, end) = (&start.name, &end.name);
        let indent = tree.indent(index);
        let mut code = format!(
            "if {} == {:#x} && {} == {mask:#x} {{\n{indent}    let mut hc_sum: felt252 = 0;\n",
            vars["radix"],
            1u64 << width,
            vars["mask"]
        );
        for at in 0..count {
            let expr = extract(word, at * width, width);
            writeln!(code,"{indent}    if {start} <= {at} && {end} > {at} {{\n{indent}        let hc_lane: u128 = {expr};\n{indent}        hc_sum += hc_lane.into();\n{indent}    }}").ok()?;
        }
        write!(code, "{indent}    return hc_sum.try_into().unwrap();\n{indent}}}").ok()?;
        let mut s = suggestion(
            here,
            "packed-sum",
            repeat,
            Rule::All(vec![tree.range(repeat)]),
            vec![here.before(index, &code)],
        );
        s.title = format!("Sum up to {count} packed {width}-bit fields by limb");
        s.reason="Read the two u128 limbs directly, including fields crossing bit 128. The estimate counts the original loop.".into();
        s.assumes="Core integer operations. The guards preserve the original fallback and the largest possible sum fits u64.".into();
        Some(s)
    }
}

const SUM: &str = concat!(
    "while $i<$end{if $i>=$start{$sum+=($word&$mask.into()).try_into().unwrap();}",
    "$word/=$radix.into();$i+=1;}"
);

fn fits(width: u32, count: u32) -> bool {
    (2..=8).contains(&count)
        && (1..64).contains(&width)
        && count * width <= 256
        && u128::from(count) * ((1u128 << width) - 1) <= u128::from(u64::MAX)
}

/// A bit slice of at most 128 bits. For a crossing slice the low quotient uses all bits
/// remaining in the low limb, and the high remainder fills only the unused top bits.
fn extract(word: &str, offset: u32, width: u32) -> String {
    debug_assert!((1..=128).contains(&width) && offset + width <= 256);
    let limb = if offset < 128 { "low" } else { "high" };
    let shift = offset % 128;
    let value = if shift == 0 {
        format!("{word}.{limb}")
    } else {
        format!("({word}.{limb} / {:#x})", 1u128 << shift)
    };
    match (shift + width).cmp(&128) {
        std::cmp::Ordering::Equal => value,
        std::cmp::Ordering::Less => format!("{value} & {:#x}", (1u128 << width) - 1),
        std::cmp::Ordering::Greater => format!(
            "{value} + ({word}.high & {:#x}) * {:#x}",
            (1u128 << (shift + width - 128)) - 1,
            1u128 << (128 - shift)
        ),
    }
}

fn binary_power(body: &str, base: &str, exponent: &str) -> bool {
    let Some((pre, rest)) = body.split_once("let mut ") else { return false };
    let literal = |s: &str| {
        s.strip_prefix('\'')
            .and_then(|v| v.strip_suffix('\''))
            .is_some_and(|v| !v.contains(['\'', '\\']))
    };
    if !pre
        .strip_prefix(&format!("{{assert({base}!=0_u8.into(),"))
        .and_then(|s| s.strip_suffix(");"))
        .is_some_and(literal)
    {
        return false;
    }
    let Some((input, finish)) = rest.split_once(".expect(") else { return false };
    finish.strip_suffix(")}").is_some_and(literal)
        && input
            == format!(
                "{base}:u256={base}.into();let mut result:u256=1;loop{{if {exponent}%2_u8.into()!=0_u8.into(){{result*={base};}}{exponent}={exponent}/2_u8.into();if {exponent}==0_u8.into(){{break;}}{base}*={base};}};result.try_into()"
            )
}

fn power_lookup(name: &str) -> String {
    let mut table = String::new();
    for i in 0..128 {
        if i % 4 == 0 {
            table.push_str("\n        ");
        } else {
            table.push(' ');
        }
        let _ = write!(table, "{:#x},", 1u128 << i);
    }
    format!(
        r"
fn hc_pow2(hc_power: u256) -> u256 {{
    if hc_power > 255 {{
        return {name}(2_u256, hc_power);
    }}
    const HC_BITS: [u128; 128] = [{table}
    ];
    let hc_index: u32 = (hc_power.low & 127).try_into().unwrap();
    let hc_bit = *HC_BITS.span().at(hc_index);
    if hc_power.low < 128 {{
        u256 {{ low: hc_bit, high: 0 }}
    }} else {{
        u256 {{ low: 0, high: hc_bit }}
    }}
}}
"
    )
}

/// Compute the quotient and the remainder together. Keep the original panic path
/// for zero divisors, including its exact panic data.
fn round_div(here: &Here) -> Option<Suggestion> {
    let tree = here.tree;
    let f = here.function;
    let [a, b, round] = f.params.as_slice() else { return None };
    if a.ty != "u256"
        || b.ty != "u256"
        || round.ty != "bool"
        || f.returns.as_deref() != Some("u256")
        || f.params.iter().any(|p| p.by_ref)
    {
        return None;
    }
    let all = tree.tokens(f.body);
    let names = bindings("{let mut $q=$a/$b;if $round&&$a%$b!=0{$q+=1;}$q}", &all)?;
    if names["a"] != a.name || names["b"] != b.name || names["round"] != round.name {
        return None;
    }
    let first = *tree.children(tree.child(f.body, "StatementList")?).first()?;
    let (a, b, round) = (&a.name, &b.name, &round.name);
    let indent = tree.indent(first);
    let code = format!(
        "if let Some(hc_d) = {b}.try_into() {{\n{indent}    let (hc_q, hc_r) = core::traits::DivRem::div_rem({a}, hc_d);\n{indent}    return if {round} && hc_r != 0 {{ hc_q + 1 }} else {{ hc_q }};\n{indent}}}"
    );
    let mut s = suggestion(
        here,
        "rounded-divrem",
        first,
        Rule::All(vec![tree.range(f.body)]),
        vec![here.before(first, &code)],
    );
    s.title = "Share a u256 division with the rounding test".into();
    s.reason =
        "Use the remainder of the first division. The estimate includes the original function."
            .into();
    s.assumes =
        "Core integer conversions and division. Compare exact, inexact, and zero denominators."
            .into();
    Some(s)
}

/// Collect a sequence of shifts and masks on a local u256. Intermediate values
/// have no side effects. Each operator only discards low or high bits.
struct Slice<'a> {
    word: &'a str,
    lo: u32,
    hi: u32,
    guards: Vec<String>,
}

fn local_u256(here: &Here, name: &str) -> bool {
    let tree = here.tree;
    let f = here.function;
    let shadows = tree.declared(f.body).iter().filter(|&&n| n == name).count();
    if f.params.iter().any(|p| p.name == name) {
        return shadows == 0
            && f.params.iter().any(|p| p.name == name && p.ty == "u256" && !p.by_ref);
    }
    shadows == 1
        && tree.inside(f.body).any(|s| {
            tree.is(s, "StatementLet")
                && simple_let(tree, s).is_some_and(|(var, _)| var == name)
                && tree.tokens(s).starts_with(&format!("let {name}:u256="))
        })
}

impl Kernels {
    fn slice<'a>(&self, here: &Here<'a>, node: Node) -> Option<Slice<'a>> {
        let tree = here.tree;
        match (tree.kind(node), tree.children(node)) {
            ("ExprPath", _) if local_u256(here, tree.text(node)) => {
                Some(Slice { word: tree.text(node), lo: 0, hi: 256, guards: vec![] })
            }
            ("ExprParenthesized", &[_, inner, _]) => self.slice(here, inner),
            ("ExprBinary", &[lhs, op, rhs]) if matches!(tree.text(op), "/" | "%") => {
                let divisor = tree.tokens(rhs);
                let bit = self.bit(&divisor)?;
                let mut value = self.slice(here, lhs)?;
                if tree.text(op) == "/" {
                    value.lo += bit;
                } else {
                    value.hi = value.hi.min(value.lo + bit);
                }
                if value.lo >= value.hi {
                    return None;
                }
                value.guards.push(format!(
                    "({{ let hc_d: u256 = {divisor}; hc_d == {:#x}_u256 }})",
                    BigUint::one() << bit
                ));
                Some(value)
            }
            _ => None,
        }
    }

    pub(super) fn slices(&self, here: &Here, cold: bool) -> Option<Suggestion> {
        let tree = here.tree;
        let mut edits: Vec<Edit> = vec![];
        let mut first = None;
        for node in tree.inside(here.function.body).filter(|&n| tree.is(n, "ExprBinary")) {
            let range = tree.range(node);
            if edits.last().is_some_and(|e| e.range.1 > range.0) {
                continue;
            }
            let Some(slice) = self.slice(here, node) else { continue };
            let (lo, width) = (slice.lo, slice.hi - slice.lo);
            let low = extract(slice.word, lo, width.min(128));
            let high = if width > 128 {
                extract(slice.word, lo + 128, width - 128)
            } else {
                "0".to_owned()
            };
            let guard = slice.guards.join(" && ");
            let fallback =
                if cold { "core::gas::withdraw_gas().expect('Out of gas'); " } else { "" };
            let text = format!(
                "(if {guard} {{ u256 {{ low: {low}, high: {high} }} }} else {{ {fallback}{} }})",
                tree.text(node)
            );
            first.get_or_insert(node);
            edits.push(here.edit(range, text));
        }
        let places = edits.iter().map(|e| e.range).collect();
        let mut s = suggestion(
            here,
            if cold { "limb-slices-cold" } else { "limb-slices" },
            first?,
            Rule::All(places),
            edits,
        );
        s.title = "Read fixed bit ranges from u256 limbs".into();
        s.reason="Use limb masks and constant u128 divisors instead of general u256 division. The estimate counts the original expressions.".into();
        s.assumes="Core integer operations on the identified local variable and constant divisors. Check code size and fields crossing bit 128.".into();
        Some(s)
    }
}

/// Consecutive conditional fixed-point updates. The guards are intentionally outside
/// the chain: for p <= Q and m <= Q, floor(p*m/Q) <= Q. Each truncation stays in place.
impl Kernels {
    pub(super) fn fixed_point(&self, here: &Here, paid: bool) -> Option<Suggestion> {
        let tree = here.tree;
        let f = here.function;
        let statements = tree.children(tree.child(f.body, "StatementList")?);
        let mut rows = Vec::new();
        let mut args = None;
        let mut checks = BTreeSet::new();
        for &statement in statements {
            let tokens = tree.tokens(statement);
            let Some(v) = bindings("if $flags&$bit!=0{$p=($p*$factor)/$scale;}", &tokens) else {
                if rows.is_empty() {
                    continue;
                }
                break;
            };
            let bits = self.bit(v["scale"])?;
            if !(1..=120).contains(&bits)
                || !v["factor"].starts_with(|c: char| c.is_ascii_uppercase())
                || !v["scale"].starts_with(|c: char| c.is_ascii_uppercase())
                || power_of_two(&number(v["bit"])?).is_none()
            {
                return None;
            }
            let factor = self.value(v["factor"])?.to_u128()?;
            if factor > 1u128 << bits {
                return None;
            }
            let now = (v["p"].to_string(), v["flags"].to_string(), bits);
            if args.as_ref().is_some_and(|prev| prev != &now) {
                return None;
            }
            args = Some(now);
            checks.insert(format!("{} == {factor:#x}_u256", v["factor"]));
            checks.insert(format!("{} == {:#x}_u256", v["scale"], 1u128 << bits));
            rows.push((statement, v["bit"].to_string(), v["factor"].to_string()));
        }
        let (p, flags, bits) = args?;
        if rows.len() < 3
            || rows.len() > 64
            || tree.identifiers(f.node).any(|id| id.starts_with("hc_"))
            || !statements
                .iter()
                .any(|&s| tree.tokens(s).starts_with(&format!("let mut {p}:u256=")))
            || !statements.iter().any(|&s| {
                ["u8", "u16", "u32", "u64", "u128"]
                    .iter()
                    .any(|ty| tree.tokens(s).starts_with(&format!("let {flags}:{ty}=")))
            })
        {
            return None;
        }
        let first = rows.first()?.0;
        let indent = tree.indent(first);
        let range = (tree.range(first).0, tree.range(rows.last()?.0).1);
        let q = 1u128 << bits;
        let high = 1u128 << (128 - bits);
        let guard = checks.into_iter().collect::<Vec<_>>().join(&format!("\n{indent}    && "));
        let mut code = format!(
            "if {p}.high == 0 && {p}.low <= {q:#x}\n{indent}    && {guard} {{\n{indent}    let mut hc_value: u128 = {p}.low;\n"
        );
        for (_, bit, factor) in &rows {
            writeln!(code, "{indent}    if {flags} & {bit} != 0 {{").ok()?;
            if paid {
                writeln!(code, "{indent}        core::gas::withdraw_gas().expect('Out of gas');")
                    .ok()?;
            }
            writeln!(code,"{indent}        let hc_product: felt252 = hc_value.into() * {factor}.low.into();\n{indent}        let u256 {{ low: hc_low, high: hc_high }} = hc_product.into();\n{indent}        hc_value = hc_high * {high:#x} + hc_low / {q:#x};\n{indent}    }}").ok()?;
        }
        write!(code,"{indent}    {p} = hc_value.into();\n{indent}}} else {{\n{indent}    core::gas::withdraw_gas().expect('Out of gas');\n{indent}    {}\n{indent}}}", &tree.text[range.0..range.1]).ok()?;
        let kind = if paid { "fixed-point-sparse" } else { "fixed-point" };
        let mut s =
            suggestion(here, kind, first, Rule::All(vec![range]), vec![here.edit(range, code)]);
        s.title = format!("Use a bounded product for {} Q{bits} updates", rows.len());
        s.reason="The running value cannot exceed the scale after truncation. Each product is below the field modulus. The estimate counts the original chain.".into();
        s.assumes="Core unsigned operations and literal factors. Check dense and sparse flags, class size and gas thresholds.".into();
        Some(s)
    }

    /// Expand a small counted loop only on its original zero-to-bound path.
    pub(super) fn unroll(&self, here: &Here) -> Option<Suggestion> {
        let tree = here.tree;
        let mut edits = Vec::new();
        let mut first = None;
        for node in tree.inside(here.function.body).filter(|&n| tree.is(n, "ExprWhile")) {
            let Some(statement) = tree.parent(node).filter(|&p| tree.is(p, "StatementExpr")) else {
                continue;
            };
            let Some(block) = tree.child(node, "ExprBlock") else { continue };
            let Some(list) = tree.child(block, "StatementList") else { continue };
            let Some(&increment) = tree.children(list).last() else { continue };
            let tokens = tree.tokens(node);
            let Some((var, bound)) = tokens
                .strip_prefix("while ")
                .and_then(|s| s.split_once('{'))
                .and_then(|(s, _)| s.split_once('<'))
            else {
                continue;
            };
            let Some(n) = self.value(bound).and_then(|b| b.to_usize()) else { continue };
            if !(2..=8).contains(&n)
                || !var.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                || !bound.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                || tree.tokens(increment) != format!("{var}+=1;")
                || tree.text(block).len() > 1500
                || !tree.inside(here.function.body).any(|s| {
                    tree.is(s, "StatementLet")
                        && ["", " :u8", " :u16", " :u32", " :u64", " :u128"]
                            .iter()
                            .any(|ty| tree.tokens(s) == format!("let mut {var}{}=0;", ty.trim()))
                })
                || tree.inside(block).any(|n| {
                    matches!(
                        tree.kind(n),
                        "StatementBreak"
                            | "StatementContinue"
                            | "ExprClosure"
                            | "ExprInlineMacro"
                            | "ExprWhile"
                            | "ExprLoop"
                            | "ExprFor"
                    ) || (tree.is(n, "ExprBinary")
                        && tree.children(n).get(1).is_some_and(|&op| {
                            matches!(tree.text(op), "=" | "+=" | "-=" | "*=" | "/=" | "%=")
                        })
                        && tree.tokens(n) != format!("{var}+=1")
                        && tree.text(tree.children(n)[0]) == var)
                })
                || tree.tokens(block).contains(&format!("ref {var}"))
                || tree.declared(block).contains(&var)
                || tree.tokens(block).matches(&format!("{var}+=1;")).count() != 1
                || tree.declared(here.function.body).contains(&bound)
                || here.function.params.iter().any(|p| p.name == bound)
            {
                continue;
            }
            let body = tree.text(block);
            let indent = tree.indent(node);
            let mut code = format!("if {var} == 0 && {bound} == {n} {{\n");
            for _ in 0..n {
                writeln!(code, "{indent}    {body};").ok()?;
            }
            write!(code,"{indent}}} else {{\n{indent}    core::gas::withdraw_gas().expect('Out of gas');\n{indent}    {}\n{indent}}}",tree.text(node)).ok()?;
            first.get_or_insert(statement);
            edits.push(here.edit(tree.range(node), code));
        }
        let places = edits.iter().map(|e| e.range).collect();
        let mut s = suggestion(here, "counted-loop", first?, Rule::All(places), edits);
        s.title = "Expand small fixed-trip loops".into();
        s.assumes="Unsigned counter and constant bound. Check repeated effects, implicit mutation, and class size.".into();
        s.reason="Each copy has a separate block scope. The loop remains for other starting values. The estimate counts the old loop.".into();
        Some(s)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lane_bounds() {
        assert!(fits(62, 4));
        assert!(fits(32, 8));
        assert!(!fits(63, 4));
        assert!(!fits(62, 5));
        assert!(!fits(0, 4));
        assert!(!fits(64, 2));
        assert_eq!(
            extract("a", 124, 62),
            "(a.low / 0x10000000000000000000000000000000) + (a.high & 0x3ffffffffffffff) * 0x10"
        );
        assert_eq!(extract("a", 128, 128), "a.high");
        assert_eq!(extract("a", 0, 128), "a.low");
        assert_eq!(extract("a", 64, 64), "(a.low / 0x10000000000000000)");
    }

    #[test]
    fn constants_must_be_literal_powers() {
        let k = Kernels::default();
        assert_eq!(k.bit("0x1_0000"), Some(16));
        assert_eq!(k.bit("0x100000000000000000000000000000000"), Some(128));
        for x in ["0", "0x1ff", "MASK_62", "TWO_POW_64.into()", "1+1"] {
            assert_eq!(k.bit(x), None);
        }
    }

    #[test]
    fn mask_specialization_requires_the_original_body_and_literal_messages() {
        let body = concat!(
            "{assert(base!=0_u8.into(),'zero');let mut base:u256=base.into();",
            "let mut result:u256=1;loop{if power%2_u8.into()!=0_u8.into(){result*=base;}",
            "power=power/2_u8.into();if power==0_u8.into(){break;}base*=base;};result.try_into().expect('overflow')}"
        );
        assert!(binary_power(body, "base", "power"));
        for changed in [
            body.replace("'zero'", "lookup()"),
            body.replace("'overflow'", "emit()"),
            body.replace("result*=base", "result+=base"),
            body.replace("break;", "log();break;"),
        ] {
            assert!(!binary_power(&changed, "base", "power"));
        }
    }
}
