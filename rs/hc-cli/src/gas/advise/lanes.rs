//! Specialize the byte-at-a-time, little-endian padded lane loop. The domain
//! delimiter is data, never inferred from the name of the hash function.
use std::collections::BTreeMap;
use std::fmt::Write;

use super::cost::Rule;
use super::rules::suggestion;
use super::suggest::{Here, Suggestion, fresh};
use super::tree::Node;

const LOOP: &str = concat!(
    "while $at!=$total{let mut $lane:u64=0;let mut $scale:u64=1;let mut $k=0;",
    "while $k!=8{let $index=$at+$k;let mut $byte:u64=if $index<$len{",
    "(*$input.at($index)).into()}else if $index==$len{$domain}else{0};",
    "if $index==$total-1{$byte=$byte|0x80;}$lane+=$byte*$scale;",
    "if $k!=7{$scale*=256;}$k+=1;}$lanes.append($lane);$at+=8;}"
);

pub(super) fn bindings<'a>(
    pattern: &'static str,
    mut source: &'a str,
) -> Option<BTreeMap<&'static str, &'a str>> {
    let mut vars = BTreeMap::new();
    let mut parts = pattern.split('$');
    source = source.strip_prefix(parts.next()?)?;
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    for part in parts {
        let (key, suffix) = part.split_at(part.find(|c| !word(c))?);
        let (value, rest) = source.split_at(source.find(|c| !word(c))?);
        if value.is_empty() || value.starts_with("hc_") {
            return None;
        }
        if let Some(&old) = vars.get(key) {
            if old != value {
                return None;
            }
        } else if vars.values().any(|&name| name == value) {
            return None;
        }
        vars.insert(key, value);
        source = rest.strip_prefix(suffix)?;
    }
    if !source.is_empty() {
        return None;
    }
    Some(vars)
}

fn pack(here: &Here, node: Node) -> Option<Suggestion> {
    let tree = here.tree;
    let tokens = tree.tokens(node);
    let v = bindings(LOOP, &tokens)?;
    if !matches!(v["domain"], "0x1f" | "0x06" | "0x01" | "1" | "6" | "31") {
        return None;
    }
    let (input, at, total, len, lanes, domain) =
        (v["input"], v["at"], v["total"], v["len"], v["lanes"], v["domain"]);
    if !here.function.params.iter().any(|p| p.name == input && p.ty == "Span<u8>")
        || tree.declared(here.function.body).contains(&input)
        || !tree.parent(node).is_some_and(|p| tree.is(p, "StatementExpr"))
    {
        return None;
    }
    // At most eight bytes enter a lane. All intermediate values are below
    // 2^64. The tail has <=7 bytes so the delimiter fits in that same lane.
    let code = format!(
        r"if {at} == 0 && {len} == {input}.len() && {total} > {len} && {total} % 8 == 0 {{
    let mut hc_rest = {input};
    while let Some(hc_chunk) = hc_rest.multi_pop_front::<8>() {{
        let [hc_a, hc_b, hc_c, hc_d, hc_e, hc_f, hc_g, hc_h] = (*hc_chunk).unbox();
        let hc_word: felt252 = hc_a.into() + hc_b.into() * 0x100
            + hc_c.into() * 0x10000 + hc_d.into() * 0x1000000
            + hc_e.into() * 0x100000000 + hc_f.into() * 0x10000000000
            + hc_g.into() * 0x1000000000000 + hc_h.into() * 0x100000000000000;
        {lanes}.append(hc_word.try_into().unwrap());
        {at} += 8;
    }}
    let mut hc_tail: felt252 = {domain};
    while let Some(hc_byte) = hc_rest.pop_back() {{
        hc_tail = hc_tail * 256 + (*hc_byte).into();
    }}
    {at} += 8;
    while {at} != {total} {{
        {lanes}.append(hc_tail.try_into().unwrap());
        hc_tail = 0;
        {at} += 8;
    }}
    {lanes}.append((hc_tail + 0x8000000000000000).try_into().unwrap());
}}"
    );
    let indent = tree.indent(node);
    let code = code.replace('\n', &format!("\n{indent}"));
    // Leave the loop in place. On the fast path at == total, otherwise the
    // original loop executes with its inputs untouched.
    let mut s = suggestion(
        here,
        "pack-hash-lanes",
        node,
        Rule::All(vec![tree.range(node)]),
        vec![here.before(node, &code)],
    );
    s.title = "Pack eight input bytes per little-endian lane".into();
    s.reason = "Read full lanes in chunks, combine the delimiter with the tail and fill padding by words. The estimate counts the original loop before replacement costs.".into();
    s.assumes = "Core integer, Span and Array operations. Test partial lanes, exact rate boundaries and the final padding bit.".into();
    Some(s)
}

pub(super) fn find(here: &Here) -> Vec<Suggestion> {
    here.tree
        .inside(here.function.body)
        .filter_map(|node| match here.tree.kind(node) {
            "ExprWhile" => {
                pack(here, node).or_else(|| unpack(here, node)).or_else(|| extract_word(here, node))
            }
            "ExprFor" => copy_bytes(here, node).or_else(|| batch_rounds(here, node)),
            _ => None,
        })
        .chain(big_endian(here))
        .collect()
}

#[test]
fn recognize_only_the_expected_byte_order_and_padding() {
    let s = LOOP.replace("$domain", "0x1f").replace('$', "").replace("input", "payload");
    assert_eq!(bindings(LOOP, &s).unwrap()["input"], "payload");
    for bad in [
        s.replace("0x80", "1"),
        s.replace("256", "128"),
        s.replace("+=8", "+=4"),
        s.replace("at(index)", "at(k)"),
    ] {
        assert!(bindings(LOOP, &bad).is_none());
    }
}

const BIG: &str = concat!(
    "{let mut $shift:u64=1;let mut $k=1;while $k!=$count{$shift*=256;$k+=1;}",
    "let mut $rest=$value;let mut $i=0;while $i!=$count{let $byte=$rest/$shift;",
    "$out.append($byte.try_into().unwrap());$rest-=$byte*$shift;",
    "if $i!=$count-1{$shift/=256;}$i+=1;}}"
);

/// Extract bytes from the low end, then append in reverse. Check the full
/// remaining quotient before appending anything, including at width four.
fn big_endian(here: &Here) -> Option<Suggestion> {
    let (tree, f) = (here.tree, here.function);
    let body = tree.tokens(f.body);
    let v = bindings(BIG, &body)?;
    let (out, value, count) = (v["out"], v["value"], v["count"]);
    for (name, ty, by_ref) in
        [(out, "Array<u8>", true), (value, "u64", false), (count, "u32", false)]
    {
        if !f.params.iter().any(|p| p.name == name && p.ty == ty && p.by_ref == by_ref) {
            return None;
        }
    }
    let mut code = Vec::new();
    for width in [4, 8] {
        code.push(format!("if {count} == {width} {{"));
        let mut rest = value.to_string();
        for i in 0..width - 1 {
            code.push(format!("    let (hc_q{i}, hc_b{i}) = DivRem::div_rem({rest}, 256);"));
            rest = format!("hc_q{i}");
        }
        code.push(format!("    {out}.append({rest}.try_into().unwrap());"));
        for i in (0..width - 1).rev() {
            code.push(format!("    {out}.append(hc_b{i}.try_into().unwrap());"));
        }
        code.push("    return;".into());
        code.push("}".into());
    }
    let first = tree.inside(f.body).find(|&n| tree.is(n, "StatementLet"))?;
    let edit = here.before(first, &code.join(&format!("\n{}", tree.indent(first))));
    let mut s = suggestion(
        here,
        "big-endian-bytes",
        first,
        Rule::All(vec![tree.range(f.body)]),
        vec![edit],
    );
    s.title = "Specialize four- and eight-byte big-endian writes".into();
    s.reason = "Divide by 256 once per byte and reuse each remainder. The estimate excludes replacement costs.".into();
    s.assumes = "Core unsigned division and checked conversions. Other widths keep the scalar path with additional dispatch costs.".into();
    Some(s)
}

const UNPACK: &str = concat!(
    "while $n!=$len{if $n<16{let($q,$b)=DivRem::div_rem($low,$byte);",
    "$out.append($b.try_into().unwrap());$low=$q;}",
    "else{let($q,$b)=DivRem::div_rem($high,$byte);",
    "$out.append($b.try_into().unwrap());$high=$q;}$n+=1;}"
);

fn unpack(here: &Here, node: Node) -> Option<Suggestion> {
    let tree = here.tree;
    let body = tree.tokens(node);
    let v = bindings(UNPACK, &body)?;
    let (n, len, byte, out) = (v["n"], v["len"], v["byte"], v["out"]);
    if !tree.parent(node).is_some_and(|p| tree.is(p, "StatementExpr"))
        || !here.function.params.iter().any(|p| p.name == len && p.ty == "u32")
    {
        return None;
    }
    let mut code = Vec::new();
    for (limb, start) in [(v["low"], 0), (v["high"], 16)] {
        code.push(format!("if {n} == {start} && {len} >= {} {{", start + 16));
        for _ in 0..16 {
            code.push(format!("    let (hc_q, hc_b) = DivRem::div_rem({limb}, {byte});"));
            code.push(format!("    {out}.append(hc_b.try_into().unwrap());"));
            code.push(format!("    {limb} = hc_q;"));
        }
        code.push(format!("    {n} = {};", start + 16));
        code.push("}".into());
    }
    let edit = here.before(node, &code.join(&format!("\n{}", tree.indent(node))));
    let mut s =
        suggestion(here, "unpack-digest", node, Rule::All(vec![tree.range(node)]), vec![edit]);
    s.title = "Extract complete 16-byte limbs without loop dispatch".into();
    s.reason = "Keep the original division and checked conversion for each byte. Fall through to the scalar loop for a partial limb.".into();
    s.assumes = "Unsigned integers and standard DivRem. Check class size and short outputs. The estimate excludes replacement costs.".into();
    Some(s)
}

fn copy_bytes(here: &Here, node: Node) -> Option<Suggestion> {
    let (tree, f) = (here.tree, here.function);
    let body = tree.tokens(node);
    let v = bindings("for $item in $input{$out.append(*$item);}", &body)?;
    let (input, out) = (v["input"], v["out"]);
    if !f.params.iter().any(|p| p.name == input && p.ty == "Span<u8>" && !p.by_ref)
        || tree.declared(f.body).contains(&input)
        || !tree.parent(node).is_some_and(|p| tree.is(p, "StatementExpr"))
    {
        return None;
    }
    let rest = fresh(tree, f, "hc_rest");
    let item = v["item"];
    let code = format!(
        r"{{
    let mut {rest} = {input};
    while let Some(hc_chunk) = {rest}.multi_pop_front::<8>() {{
        let [hc_a, hc_b, hc_c, hc_d, hc_e, hc_f, hc_g, hc_h] = (*hc_chunk).unbox();
        {out}.append(hc_a);
        {out}.append(hc_b);
        {out}.append(hc_c);
        {out}.append(hc_d);
        {out}.append(hc_e);
        {out}.append(hc_f);
        {out}.append(hc_g);
        {out}.append(hc_h);
    }}
    for {item} in {rest} {{
        {out}.append(*{item});
    }}
}}"
    );
    let range = tree.range(node);
    let edit = here.edit(range, code.replace('\n', &format!("\n{}", tree.indent(node))));
    let mut s = suggestion(here, "copy-byte-span", node, Rule::All(vec![range]), vec![edit]);
    s.title = format!("Copy eight bytes per iteration from `{input}`");
    s.reason =
        "Use one span operation for each complete group and copy the remainder in order.".into();
    s.assumes = "Core Span and Array append. Measure short inputs. The estimate excludes replacement costs.".into();
    Some(s)
}

const WORD: &str = concat!(
    "while $k!=8{let($q,$b)=DivRem::div_rem($rest,$radix);",
    "$out.append($b.try_into().unwrap());$rest=$q;$k+=1;}"
);

fn extract_word(here: &Here, node: Node) -> Option<Suggestion> {
    let tree = here.tree;
    let tokens = tree.tokens(node);
    let v = bindings(WORD, &tokens)?;
    let (k, rest, radix, out) = (v["k"], v["rest"], v["radix"], v["out"]);
    let statement = tree.parent(node)?;
    let list = tree.children(tree.parent(statement)?);
    let i = list.iter().position(|&s| s == statement)?;
    let init = list[i.checked_sub(1)?];
    if tree.identifiers(here.function.node).any(|s| matches!(s, "hc_q" | "hc_b"))
        || tree.tokens(init) != format!("let mut {k}=0;")
        || !tree.is(statement, "StatementExpr")
    {
        return None;
    }
    let indent = tree.indent(node);
    let step = format!(
        "let (hc_q, hc_b) = DivRem::div_rem({rest}, {radix});\n{indent}{out}.append(hc_b.try_into().unwrap());\n{indent}{rest} = hc_q;"
    );
    let code = format!("{}\n{indent}{k} = 8;", vec![step; 8].join(&format!("\n{indent}")));
    let range = tree.range(node);
    let mut s = suggestion(
        here,
        "extract-word",
        node,
        Rule::All(vec![range]),
        vec![here.edit(range, code)],
    );
    s.title = "Extract eight digits without a loop".into();
    s.reason = "The counter starts at zero and advances once per checked remainder. The estimate excludes replacement costs.".into();
    s.assumes = "Core unsigned division and conversion. Check code size after unrolling.".into();
    Some(s)
}

/// Four steps per iteration over a fixed 24-element table. Destructuring
/// the array through a typed local makes the divisibility condition explicit.
fn batch_rounds(here: &Here, node: Node) -> Option<Suggestion> {
    let tree = here.tree;
    let block = tree.child(node, "ExprBlock")?;
    let body = tree.text(block);
    let tokens = tree.tokens(node);
    let (item, path) = tokens.strip_prefix("for ")?.split_once(" in ")?;
    let (table, _) = path.split_once(".span(){")?;
    let plain =
        |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_');
    if !plain(item)
        || !plain(table)
        || tree.declared(here.function.body).contains(&table)
        || here.function.params.iter().any(|p| p.name == table)
        || item.starts_with("hc_")
        || !table.bytes().any(|c| c.is_ascii_uppercase())
        || !tree.tokens(block).starts_with(&format!("{{let {item}=*{item};"))
        || !tree.parent(node).is_some_and(|p| tree.is(p, "StatementExpr"))
        || tree.identifiers(here.function.node).any(|s| s.starts_with("hc_"))
        || tree.inside(block).any(|n| {
            matches!(
                tree.kind(n),
                "StatementBreak"
                    | "StatementContinue"
                    | "StatementReturn"
                    | "ExprClosure"
                    | "ExprInlineMacro"
            )
        })
        || !tree.text.contains(&format!("const {table}: [u128; 24]"))
    {
        return None;
    }
    let first = *tree.children(tree.child(block, "StatementList")?).first()?;
    let (_, end) = tree.range(first);
    let rest = body.get(end - tree.range(block).0..)?.strip_suffix('}')?;
    let indent = tree.indent(node);
    let mut code = format!(
        "{{\n{indent}    let hc_table: [u128; 24] = {table};\n{indent}    let mut hc_rest = hc_table.span();\n{indent}    while let Some(hc_chunk) = hc_rest.multi_pop_front::<4>() {{\n{indent}        let [hc_0, hc_1, hc_2, hc_3] = (*hc_chunk).unbox();"
    );
    for i in 0..4 {
        write!(code, "\n{indent}        {{ let {item} = hc_{i};{rest}}};").ok()?;
    }
    write!(code, "\n{indent}    }}\n{indent}}}").ok()?;
    let range = tree.range(node);
    let mut s = suggestion(
        here,
        "batch-rounds",
        node,
        Rule::Each(range, 1000),
        vec![here.edit(range, code)],
    );
    s.title = format!("Process four entries of `{table}` per iteration");
    s.reason = "Keep the 24 steps in order and amortize span iteration. Measure the change in gas and class size.".into();
    s.assumes = "A fixed array of 24 u128 constants with core Span iteration. Check code size and all outputs.".into();
    Some(s)
}

#[test]
fn extract_word_requires_eight_ordered_remainders() {
    let source =
        "while i!=8{let(q,b)=DivRem::div_rem(n,d);a.append(b.try_into().unwrap());n=q;i+=1;}";
    assert!(bindings(WORD, source).is_some());
    for other in [
        source.replace("!=8", "!=7"),
        source.replace("n=q", "n=b"),
        source.replace("+=1", "+=2"),
        source.replace("n,d", "n,n"),
    ] {
        assert!(bindings(WORD, &other).is_none());
    }
}
