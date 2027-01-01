//! A fixed number of packed fields. Keep the index and range assertions,
//! and the conversion back to a felt (which can still fail for large words).
use super::{Here, Kernels, Rule, Suggestion, ToPrimitive, Write, bindings, extract, suggestion};

const READ: &str = concat!(
    "let mut $word:u256=$input.into();while $index>0{",
    "$word/=$radix.into();$index-=1;}($word&$mask.into()).try_into().unwrap();"
);
const WRITE: &str = concat!(
    "let mut $word:u256=$input.into();let mut $data:u256=$value.into();",
    "let mut $m:u256=$mask.into();while $index>0{",
    "$data*=$radix.into();$m*=$radix.into();$index-=1;}",
    "(($word&~$m)+$data).try_into().unwrap();"
);

// Intersect [start,start+width) with this limb. Both the clear mask and
// the inserted part are confined to the intersection. No shift by 128.
fn replace_limb(word: &str, start: u32, width: u32, limb: u32) -> String {
    let left = start.max(limb);
    let right = (start + width).min(limb + 128);
    let name = if limb == 0 { "low" } else { "high" };
    if left >= right {
        return format!("{word}.{name}");
    }
    let bits = right - left;
    let mask = (1u128 << bits) - 1;
    let shift = left - limb;
    let keep = !(mask << shift);
    let val = if left > start {
        format!("(hc_new / {:#x})", 1u128 << (left - start))
    } else if bits < width {
        format!("(hc_new & {mask:#x})")
    } else {
        "hc_new".into()
    };
    let aligned = if shift == 0 { val } else { format!("({val} * {:#x})", 1u128 << shift) };
    format!("({word}.{name} & {keep:#x}) | {aligned}")
}

impl Kernels {
    pub(super) fn packed_access(&self, here: &Here) -> Option<Suggestion> {
        let f = here.function;
        let tree = here.tree;
        let (input, index, value) = match f.params.as_slice() {
            [a, b] if f.returns.as_deref() == Some("u64") => (a, b, None),
            [a, b, c] if c.ty == "u64" && f.returns.as_deref() == Some("felt252") => {
                (a, b, Some(c))
            }
            _ => return None,
        };
        if input.ty != "felt252" || index.ty != "u8" || f.params.iter().any(|p| p.by_ref) {
            return None;
        }
        let statements = tree.children(tree.child(f.body, "StatementList")?);
        let (assertions, body) =
            statements.split_at_checked(if value.is_some() { 2 } else { 1 })?;
        let check = tree.tokens(*assertions.last()?);
        let n = check
            .strip_prefix(&format!("assert({}<", index.name))?
            .split_once(',')?
            .0
            .parse::<u32>()
            .ok()?;
        let tokens = body.iter().map(|&s| tree.tokens(s)).collect::<String>() + ";";
        let vars = bindings(if value.is_some() { WRITE } else { READ }, &tokens)?;
        if vars["index"] != index.name || vars["input"] != input.name {
            return None;
        }
        let (radix, mask, word) = (vars["radix"], vars["mask"], vars["word"]);
        let width = self.bit(radix)?;
        if !(2..=8).contains(&n) || !(1..64).contains(&width) || n * width > 256 {
            return None;
        }
        let r = 1u64 << width;
        if self.value(mask)?.to_u64()? != r - 1 {
            return None;
        }
        if let Some(v) = value
            && (vars["value"] != v.name
                || !tree.tokens(assertions[0]).starts_with(&format!("assert({}<{radix},", v.name)))
        {
            return None;
        }
        let index = &index.name;
        let target = body[1];
        let indent = tree.indent(target);
        let mut code = format!("if {radix} == {r:#x} && {mask} == {:#x} {{\n", r - 1);
        let withdraw = "core::gas::withdraw_gas().expect('Out of gas');";
        if let Some(v) = value {
            writeln!(code, "{indent}    let hc_new: u128 = {}.into();", v.name).ok()?;
        }
        for i in 0..n {
            let pos = i * width;
            let open = if i + 1 == n { "{".into() } else { format!("if {index} == {i} {{") };
            write!(code, "{indent}    {open}\n{indent}        ").ok()?;
            if let Some(_v) = value {
                let low = replace_limb(word, pos, width, 0);
                let high = replace_limb(word, pos, width, 128);
                write!(code,"{withdraw}\n{indent}        let hc_result = u256 {{\n{indent}            low: {low},\n{indent}            high: {high},\n{indent}        }};\n{indent}        return hc_result.try_into().unwrap();").ok()?;
            } else {
                if i == 1 {
                    write!(code, "{withdraw}\n{indent}        ").ok()?;
                }
                write!(code, "return ({}).try_into().unwrap();", extract(word, pos, width)).ok()?;
            }
            writeln!(code, "\n{indent}    }}").ok()?;
        }
        write!(code, "{indent}}}\n{indent}{withdraw}").ok()?;
        let kind = if value.is_some() { "packed-write" } else { "packed-read" };
        let mut s = suggestion(
            here,
            kind,
            target,
            Rule::All(vec![(tree.range(target).0, tree.range(*body.last()?).1)]),
            vec![here.before(target, &code)],
        );
        s.title = format!("Select one of {n} packed {width}-bit fields directly");
        s.reason="Only the overlapping bits in each limb are needed. The estimate counts the original code after the conversion.".into();
        s.assumes="Core unsigned operations and conversion. Check all indices, the end of each limb, invalid values and gas limits.".into();
        Some(s)
    }
}
