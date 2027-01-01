//! Suggestions that do not come from repeated values: branches, packed structs, division, clones.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use super::cost::Rule;
use super::effects::{Library, simple_let};
use super::suggest::{Edit, Here, Safety, Skipped, Suggestion, fresh};
use super::tree::{Node, Tree, View};
use super::types::{Struct, Types, bits, derives};

/// Gas of one division with remainder, from builds of small contracts.
const DIVISION: i64 = 1480;

/// Gas that a product of two numbers saves without the general product of two `u256`: for factors
/// of at most 64 bits, and for larger ones.
const PRODUCT: [i64; 2] = [11_800, 8_800];

pub(super) fn suggestion(
    here: &Here,
    kind: &'static str,
    node: Node,
    rule: Rule,
    edits: Vec<Edit>,
) -> Suggestion {
    Suggestion {
        kind,
        file: here.function.file,
        line: here.tree.line_of(node),
        function: here.function.name.clone(),
        title: String::new(),
        reason: String::new(),
        assumes: String::new(),
        safety: Safety::GasOnly,
        rule,
        edits,
    }
}

/// Each block that a call can skip, and the whole function. A block that withdraws its own gas is
/// paid only by the calls that run it.
pub(super) fn branches(here: &Here) -> Vec<Suggestion> {
    let (tree, function) = (here.tree, here.function);
    let mut out = Vec::new();
    for block in tree.inside(function.node).filter(|&n| tree.is(n, "ExprBlock")) {
        let Some(parent) = tree.parent(block) else { continue };
        let whole = block == function.body;
        if !whole && !matches!(tree.kind(parent), "ExprIf" | "ElseClause" | "MatchArm") {
            continue;
        }
        // Without statements there is nothing to pay.
        let Some(list) = tree.child(block, "StatementList") else { continue };
        let first = tree.children(list)[0];
        if tree.text(first).contains("withdraw_gas") {
            continue;
        }
        let statement = "core::gas::withdraw_gas().expect('Out of gas');";
        let (start, end) = tree.range(block);
        let lines = tree.line(start) != tree.line_of(first);
        let edit = if lines {
            here.before(first, statement)
        } else {
            let (at, _) = tree.range(first);
            here.edit((at, at), format!("{statement} "))
        };
        let mut one = suggestion(
            here,
            "paid-not-run",
            block,
            Rule::NotRun { block: (start, end), whole },
            vec![edit],
        );
        one.title = if whole {
            format!("let `{}` withdraw its own gas", function.name)
        } else {
            "let this branch withdraw its own gas".into()
        };
        one.reason = format!(
            "calls that do not run lines {} to {} pay for them",
            tree.line(start),
            tree.line(end - 1)
        );
        one.assumes =
            "The gas limit is high enough. With too little gas the call still fails, but \
                       later. A call that runs this code can pay a little more. Code that must not \
                       panic cannot use this."
                .into();
        out.push(one);
    }
    out
}

/// `x / 10` and `x % 10` in one block.
pub(super) fn divisions(here: &Here) -> Vec<Suggestion> {
    let (tree, scope) = (here.tree, &here.function.scope);
    // By block and operands: the names in them, and the statements with their values, and which of
    // them are remainders.
    let mut seen = BTreeMap::<_, (BTreeSet<String>, Vec<(Node, Node, bool)>)>::new();
    for list in tree.inside(here.function.body).filter(|&n| tree.is(n, "StatementList")) {
        for &statement in tree.children(list) {
            if !tree.is(statement, "StatementLet") {
                continue;
            }
            let Some((_, value)) = simple_let(tree, statement) else { continue };
            let (&[left, operator, right], "ExprBinary") = (tree.children(value), tree.kind(value))
            else {
                continue;
            };
            let remainder = match tree.kind(operator) {
                "TerminalDiv" => false,
                "TerminalMod" => true,
                _ => continue,
            };
            let mut uses = BTreeSet::new();
            let fixed = scope.stable(tree, left, &mut uses)
                && !uses.iter().any(|name| scope.mutable.contains(name));
            if fixed && tree.is(right, "TerminalLiteralNumber") {
                let key = (list, tree.tokens(left), tree.tokens(right));
                let row = seen.entry(key).or_default();
                row.0 = uses;
                row.1.push((statement, value, remainder));
            }
        }
    }
    let mut out = Vec::new();
    for ((list, left, right), (uses, found)) in seen {
        let &[(first, one, a), (second, two, b)] = found.as_slice() else { continue };
        // A new variable with one of the names is another value, also in the first statement.
        let between = tree.children(list).iter().filter(|&&n| (first..second).contains(&n));
        let mut declared = between.flat_map(|&statement| tree.declared(statement));
        if a == b || declared.any(|name| uses.contains(name)) {
            continue;
        }
        let quotient = fresh(tree, here.function, "quotient");
        let remainder = fresh(tree, here.function, "remainder");
        let name = |is_remainder: bool| if is_remainder { &remainder } else { &quotient };
        let text = format!(
            "let ({quotient}, {remainder}) = core::traits::DivRem::div_rem({left}, {right});"
        );
        let edits = vec![
            here.before(first, &text),
            here.edit(tree.range(one), name(a)),
            here.edit(tree.range(two), name(b)),
        ];
        let rule = Rule::Each(tree.range(two), DIVISION);
        let mut found = suggestion(here, "divide-twice", two, rule, edits);
        found.title = format!("divide `{left}` by {right} once");
        found.reason = "the quotient and the remainder come from one operation".into();
        found.assumes = "The value is an unsigned integer and does not change in between.".into();
        found.safety = Safety::SameValue;
        out.push(found);
    }
    out
}

/// The declared type of an expression.
fn type_of(here: &Here, node: Node) -> Option<String> {
    let tree = here.tree;
    match tree.view(node) {
        View::Name => {
            let (name, body) = (tree.text(node), here.function.body);
            let param = here.function.params.iter().find(|param| param.name == name);
            let inner = tree.declared(body).into_iter().filter(|&other| other == name).count();
            if let Some(param) = param {
                return (inner == 0).then(|| param.ty.clone());
            }
            let mut lets = tree.inside(body).filter(|&n| tree.is(n, "StatementLet"));
            let ty = lets.find_map(|n| {
                simple_let(tree, n).filter(|&(other, _)| other == name)?;
                tree.children(tree.child(n, "TypeClause")?).last().copied()
            })?;
            (inner == 1).then(|| tree.tokens(ty))
        }
        View::Field { object, name } => {
            let owner = type_of(here, object)?;
            let ty = here.types.member(owner.trim_start_matches('@'), tree.text(name))?;
            Some(if owner.starts_with('@') { format!("@{ty}") } else { ty.to_owned() })
        }
        View::Method { object, call } if tree.callee(call) == ["read"] => {
            let cell = here.function.scope.cell(tree, object)?;
            here.types.stored(&cell.names).filter(|_| !cell.names.is_empty())
        }
        _ => match (tree.kind(node), tree.children(node)) {
            ("ExprParenthesized", &[_, inner, _]) => type_of(here, inner),
            ("ExprUnary", &[star, inner]) if tree.is(star, "TerminalMul") => {
                type_of(here, inner)?.strip_prefix('@').map(str::to_owned)
            }
            _ => None,
        },
    }
}

/// The program declares that the expression is a `u256`. Arithmetic keeps the type.
fn is_u256(tree: &Tree, node: Node) -> bool {
    let arithmetic = ["TerminalPlus", "TerminalMinus", "TerminalMul", "TerminalDiv", "TerminalMod"];
    let mut node = node;
    while let Some(parent) = tree.parent(node) {
        match (tree.kind(parent), tree.children(parent)) {
            ("ExprParenthesized", _) => node = parent,
            ("ExprBinary", &[_, operator, _]) if arithmetic.contains(&tree.kind(operator)) => {
                node = parent;
            }
            ("StatementLet", children) => {
                let clause = tree.child(parent, "TypeClause").map(|n| tree.children(n));
                let ty = clause.and_then(|clause| clause.last()).map(|&n| tree.tokens(n));
                return ty.as_deref() == Some("u256") && children.contains(&node);
            }
            _ => return false,
        }
    }
    false
}

/// `a.into() * b.into()` as a `u256`, where the declared types of both have at most 128 bits.
pub(super) fn products(here: &Here) -> Vec<Suggestion> {
    let tree = here.tree;
    let factor = |node: Node| {
        let View::Method { object, call } = tree.view(node) else { return None };
        let plain = tree.callee(call) == ["into"] && tree.args(call).is_empty();
        let ty = type_of(here, object).filter(|_| plain)?;
        let bits = bits(&ty).filter(|&bits| bits > 1)?;
        Some((tree.text(object), if ty == "usize" { "u32".to_owned() } else { ty }, bits))
    };
    let mut out = Vec::new();
    for node in tree.inside(here.function.body).filter(|&n| tree.is(n, "ExprBinary")) {
        let &[left, operator, right] = tree.children(node) else { continue };
        if !tree.is(operator, "TerminalMul") || !is_u256(tree, node) {
            continue;
        }
        let (Some(left), Some(right)) = (factor(left), factor(right)) else { continue };
        let most = left.2.max(right.2);
        let wide = |(text, ty, bits): (&str, String, u32)| {
            if bits == most {
                text.to_owned()
            } else {
                format!("core::traits::Into::<{ty}, u{most}>::into({text})")
            }
        };
        let reason = format!(
            "a {} times a {} fits, and a product of two u256 costs several times more",
            left.1, right.1
        );
        let mut text =
            format!("core::num::traits::WideMul::wide_mul({}, {})", wide(left), wide(right));
        if most < 128 {
            text += ".into()";
        }
        let rule = Rule::Each(tree.range(node), PRODUCT[usize::from(most == 128)]);
        let edits = vec![here.edit(tree.range(node), text)];
        let mut one = suggestion(here, "wide-product", node, rule, edits);
        one.title = "multiply the small numbers, not two u256".into();
        one.reason = reason;
        one.assumes = "The declared types of the factors are right. The compiler checks that. \
                       The product is the same and cannot overflow."
            .into();
        one.safety = Safety::SameValue;
        out.push(one);
    }
    out
}

/// Small storage variables that one function reads together. Each has a slot of its own.
pub(super) fn neighbours(here: &Here) -> Option<Skipped> {
    let (tree, function) = (here.tree, here.function);
    let mut found: BTreeMap<String, (Node, u32)> = BTreeMap::new();
    for node in tree.inside(function.body) {
        let View::Method { object, call } = tree.view(node) else { continue };
        if tree.callee(call) != ["read"] || !tree.args(call).is_empty() {
            continue;
        }
        let Some(cell) = function.scope.cell(tree, object) else { continue };
        let ([name], None) = (cell.names.as_slice(), &cell.entry) else { continue };
        let Some(bits) = here.types.stored(&cell.names).and_then(|ty| bits(&ty)) else { continue };
        found.entry(name.clone()).or_insert((node, bits));
    }
    let total: u32 = found.values().map(|(_, bits)| bits).sum();
    if found.len() < 2 || total > HALVES[0] {
        return None;
    }
    let names: Vec<String> = found.keys().map(|name| format!("`{name}`")).collect();
    let mut nodes: Vec<Node> = found.values().map(|&(node, _)| node).collect();
    nodes.sort_unstable();
    Some(Skipped {
        file: function.file,
        line: tree.line_of(nodes[0]),
        ranges: nodes[1..].iter().map(|&node| tree.range(node)).collect(),
        what: names.join(", "),
        reason: "these small storage variables are read together and fit one slot as members of a \
                 packed struct. That changes the storage layout, so it is only for a new contract"
            .into(),
    })
}

/// `x.clone()` where nothing uses `x` afterwards.
pub(super) fn clones(here: &Here) -> (Vec<Suggestion>, Vec<Skipped>) {
    let (tree, function) = (here.tree, here.function);
    let (mut good, mut skipped) = (Vec::new(), Vec::new());
    for node in tree.inside(function.body) {
        let View::Method { object, call } = tree.view(node) else { continue };
        if tree.callee(call) != ["clone"] || !matches!(tree.view(object), View::Name) {
            continue;
        }
        let name = tree.text(object);
        let Some(ty) = owned(here, name) else { continue };
        let (_, end) = tree.range(node);
        let later = tree
            .inside(function.body)
            .filter(|&n| tree.range(n).0 >= end)
            .any(|n| tree.is(n, "TerminalIdentifier") && tree.text(n) == name);
        let repeats = tree
            .around(node)
            .take_while(|&n| n != function.body)
            .any(|n| matches!(tree.kind(n), "ExprLoop" | "ExprWhile" | "ExprFor" | "ExprClosure"));
        if later || repeats {
            skipped.push(Skipped {
                file: function.file,
                line: tree.line_of(node),
                ranges: vec![tree.range(node)],
                what: tree.text(node).to_owned(),
                reason: format!(
                    "`{name}` is used again after the clone, or the clone is in a loop"
                ),
            });
            continue;
        }
        let edits = vec![here.edit(tree.range(node), name)];
        let mut one =
            suggestion(here, "needless-clone", node, Rule::All(vec![tree.range(node)]), edits);
        one.title = format!("give `{name}` away in place of a copy");
        one.reason = format!("`{name}` is a {ty} and nothing uses it after line {}", one.line);
        one.assumes =
            "No later line uses the variable. A rule on the source text checked that, and \
                       the compiler refuses the program otherwise."
                .into();
        one.safety = Safety::SameValue;
        good.push(one);
    }
    (good, skipped)
}

/// The type of a parameter that the function owns.
fn owned(here: &Here, name: &str) -> Option<String> {
    let tree = here.tree;
    let param = here.function.params.iter().find(|param| param.name == name)?;
    // Another variable with this name hides the parameter.
    let hidden = tree.declared(here.function.body).contains(&name);
    (!hidden && !param.by_ref && !param.ty.starts_with('@') && !here.types.is_copy(&param.ty))
        .then(|| param.ty.clone())
}

/// How the members of a struct share slots.
struct Layout {
    /// Members of each slot in its low 128 bits and in the 123 bits above.
    slots: Vec<[Vec<(String, u32)>; 2]>,
    /// Members that keep a slot, or more, for themselves.
    alone: Vec<(String, String)>,
    before: i64,
    after: i64,
}

const HALVES: [u32; 2] = [128, 123];

fn layout(types: &Types, found: &Struct) -> Option<Layout> {
    let mut out = Layout { slots: Vec::new(), alone: Vec::new(), before: 0, after: 0 };
    let mut small = Vec::new();
    for (name, ty) in &found.members {
        if let Some(bits) = bits(ty) {
            small.push((name.clone(), bits));
            out.before += 1;
        } else {
            let size = size(types, ty, 0)?;
            out.before += size;
            out.after += size;
            out.alone.push((name.clone(), ty.clone()));
        }
    }
    // The largest first. The order of the source breaks ties.
    small.sort_by_key(|&(_, bits)| std::cmp::Reverse(bits));
    for (name, bits) in small {
        let free = |half: &Vec<(String, u32)>| half.iter().map(|(_, bits)| bits).sum::<u32>();
        let place = out.slots.iter().enumerate().find_map(|(at, slot)| {
            (0..2).find(|&half| free(&slot[half]) + bits <= HALVES[half]).map(|half| (at, half))
        });
        if let Some((at, half)) = place {
            out.slots[at][half].push((name, bits));
        } else {
            out.slots.push([vec![(name, bits)], Vec::new()]);
        }
    }
    out.after += i64::try_from(out.slots.len()).ok()?;
    (out.after < out.before).then_some(out)
}

/// Slots of a type that `derive(starknet::Store)` lays out.
pub(super) fn size(types: &Types, ty: &str, depth: usize) -> Option<i64> {
    let name = ty.rsplit("::").next().unwrap_or(ty);
    match name {
        "felt252" | "ContractAddress" | "ClassHash" | "EthAddress" | "bytes31" => return Some(1),
        "u256" => return Some(2),
        _ if bits(name).is_some() => return Some(1),
        _ => {}
    }
    let known = types.structs.get(name)?.as_ref().filter(|_| depth < 8)?;
    let derived = known.derives.iter().any(|name| is_store(name));
    let mut members = known.members.iter().map(|(_, ty)| size(types, ty, depth + 1));
    members.try_fold(0, |sum, size| Some(sum + size?)).filter(|_| derived)
}

pub(super) fn is_store(derive: &str) -> bool {
    matches!(derive, "Store" | "starknet::Store" | "starknet::storage_access::Store")
}

/// Structs whose small members can share slots.
pub(super) fn structs(
    library: &Library,
    types: &Types,
    trees: &[Tree],
    names: &[&str],
) -> (Vec<Suggestion>, Vec<Skipped>) {
    let (mut good, mut skipped) = (Vec::new(), Vec::new());
    let mut found: Vec<(&String, &Struct)> =
        types.structs.iter().filter_map(|(name, found)| Some((name, found.as_ref()?))).collect();
    found.sort_by_key(|(_, found)| (found.file, found.node));
    for (name, found) in found {
        if found.generic || !found.derives.iter().any(|name| is_store(name)) {
            continue;
        }
        let Some(layout) = layout(types, found) else { continue };
        let tree = &trees[found.file];
        if let Some((file, line)) = alone(library, trees, &found.members) {
            skipped.push(Skipped {
                file: found.file,
                line: tree.line_of(tree.child(found.node, "TerminalIdentifier").unwrap_or(found.node)),
                ranges: vec![tree.range(found.node)],
                what: format!("struct {name}"),
                reason: format!(
                    "its members could share slots, but {} on line {line} may read or write one alone",
                    if file == found.file { "this file".to_owned() } else { names[file].to_owned() }
                ),
            });
            continue;
        }
        // The new code uses these names for the slots.
        let clash =
            |(name, _): &(String, String)| name.starts_with("packed") || name.starts_with("slot");
        if let Some(one) =
            pack(tree, name, found, &layout).filter(|_| !found.members.iter().any(clash))
        {
            good.push(one);
        }
    }
    (good, skipped)
}

/// A place that reads or writes one member of a stored struct. Packing would break it.
fn alone(
    library: &Library,
    trees: &[Tree],
    members: &[(String, String)],
) -> Option<(usize, usize)> {
    let is_member =
        |tree: &Tree, name: Node| members.iter().any(|(member, _)| member == tree.text(name));
    for (file, tree) in trees.iter().enumerate() {
        for node in 0..tree.len() {
            let View::Method { object, call } = tree.view(node) else { continue };
            let access = tree.callee(call).last().is_some_and(|name| {
                matches!(*name, "read" | "write" | "entry" | "as_ptr" | "as_path")
            });
            let View::Field { object, name } = tree.view(object) else { continue };
            if !access || !is_member(tree, name) {
                continue;
            }
            // `self.name.read()` is a variable and not a member of a struct. Any other variable can
            // hold a path to the struct.
            let state = matches!(tree.view(object), View::Name)
                && library
                    .around(tree, file, node)
                    .is_some_and(|function| function.scope.is_state(tree.text(object)));
            if !state {
                return Some((file, tree.line_of(node)));
            }
        }
    }
    // A path to one member that goes to a variable or to a function.
    library.functions.iter().find_map(|function| {
        let tree = &trees[function.file];
        let path = tree.inside(function.body).find(|&node| {
            let View::Field { object, name } = tree.view(node) else { return false };
            is_member(tree, name)
                && function.scope.cell(tree, object).is_some_and(|cell| !cell.names.is_empty())
        })?;
        Some((function.file, tree.line_of(path)))
    })
}

fn pack(tree: &Tree, name: &str, found: &Struct, layout: &Layout) -> Option<Suggestion> {
    let mut edits = vec![without_store(tree, found.node, found.file)?];
    let indent = tree.indent(found.node).to_owned();
    let (start, end) = tree.range(found.node);
    let public = tree.child(found.node, "VisibilityPub").map(|node| tree.text(node));
    let code = implementation(name, layout, public.unwrap_or_default());
    let text = code.lines().fold(String::new(), |mut text, line| {
        let _ = write!(text, "\n{}{line}", if line.is_empty() { "" } else { &indent });
        text
    });
    edits.push(Edit { file: found.file, range: (end, end), text });
    Some(Suggestion {
        kind: "pack-struct",
        file: found.file,
        line: tree.line_of(tree.child(found.node, "TerminalIdentifier")?),
        function: name.to_owned(),
        title: format!("store `{name}` in fewer slots: {}, not {}", layout.after, layout.before),
        reason: "each member takes a slot of its own, and small members can share one".into(),
        assumes: "NOT for a deployed contract that has such values in its storage: the new code \
                  cannot read the old data. Use it for a new contract, or write a migration."
            .into(),
        safety: Safety::Layout,
        rule: Rule::Slots { code: (start, end), before: layout.before, after: layout.after },
        edits,
    })
}

/// Take `starknet::Store` out of the derives.
fn without_store(tree: &Tree, node: Node, file: usize) -> Option<Edit> {
    let list = tree.child(node, "AttributeList")?;
    let attribute = tree.children(list).iter().copied().find(|&attribute| {
        let tokens = tree.tokens(attribute);
        tokens.starts_with("#[derive(")
            && tokens[9..].trim_end_matches(")]").split(',').any(is_store)
    })?;
    debug_assert!(!derives(tree, node).is_empty());
    let tokens = tree.tokens(attribute);
    let names: Vec<&str> = tokens
        .strip_prefix("#[derive(")?
        .strip_suffix(")]")?
        .split(',')
        .filter(|name| !name.is_empty() && !is_store(name))
        .collect();
    let text =
        if names.is_empty() { String::new() } else { format!("#[derive({})]", names.join(", ")) };
    Some(Edit { file, range: tree.range(attribute), text })
}

/// The code of `StorePacking` for a layout. The numbers cannot overlap, because each member keeps
/// the bits of its type.
fn implementation(name: &str, layout: &Layout, public: &str) -> String {
    let alone: Vec<&str> = layout.alone.iter().map(|(name, _)| name.as_str()).collect();
    let mut members: Vec<&str> =
        layout.slots.iter().flatten().flatten().map(|(name, _)| name.as_str()).collect();
    members.extend(&alone);
    let all = members.join(", ");
    let one = layout.slots.len() == 1 && alone.is_empty();
    let slots: Vec<String> = (0..layout.slots.len())
        .map(|i| if one { "packed".to_owned() } else { format!("slot{i}") })
        .collect();
    let parts = slots.iter().map(String::as_str).chain(alone).collect::<Vec<_>>().join(", ");
    let types: Vec<&str> = std::iter::repeat_n("felt252", slots.len())
        .chain(layout.alone.iter().map(|(_, ty)| ty.as_str()))
        .collect();
    let tuple = |text: String| if one { text } else { format!("({text})") };
    let (packed, parts) = (tuple(types.join(", ")), tuple(parts));
    let (mut sums, mut reads) = (String::new(), String::new());
    for (slot, name) in layout.slots.iter().zip(&slots) {
        let _ = writeln!(sums, "        let {name}: felt252 = {};", sum(slot));
        unpack(&mut reads, name, if one { "value" } else { name }, slot);
    }
    format!(
        "\n\n{public}{space}impl {name}StorePacking of \
         starknet::storage_access::StorePacking<{name}, {packed}> {{\n    \
             fn pack(value: {name}) -> {packed} {{\n        \
                 let {name} {{ {all} }} = value;\n{sums}        \
                 {parts}\n    \
             }}\n\n    \
             fn unpack(value: {packed}) -> {name} {{\n{open}{reads}        \
                 {name} {{ {all} }}\n    \
             }}\n\
         }}",
        space = if public.is_empty() { "" } else { " " },
        open = if one { String::new() } else { format!("        let {parts} = value;\n") },
    )
}

fn power(bits: u32) -> String {
    format!("0x{}{}", 1 << (bits % 4), "0".repeat(bits as usize / 4))
}

fn sum(slot: &[Vec<(String, u32)>; 2]) -> String {
    let mut terms = Vec::new();
    for (half, base) in slot.iter().zip([0, 128]) {
        let mut shift = base;
        for (name, bits) in half {
            let factor = if shift == 0 { String::new() } else { format!(" * {}", power(shift)) };
            terms.push(format!("{name}.into(){factor}"));
            shift += bits;
        }
    }
    terms.join("\n            + ")
}

/// Divide 128-bit numbers only. A division of a `u256` costs several times more.
fn unpack(out: &mut String, part: &str, source: &str, slot: &[Vec<(String, u32)>; 2]) {
    let _ = writeln!(out, "        let {part}: u256 = {source}.into();");
    for (half, word) in slot.iter().zip(["low", "high"]) {
        let mut rest = format!("{part}.{word}");
        for (i, (name, bits)) in half.iter().enumerate() {
            let mut value = rest.clone();
            if i + 1 < half.len() {
                rest = format!("{part}_{word}{i}");
                let _ = writeln!(
                    out,
                    "        let ({rest}, {name}) = core::traits::DivRem::<u128>::div_rem({value}, {});",
                    power(*bits)
                );
                value.clone_from(name);
            }
            let line = match bits {
                1 => format!("let {name} = {value} != 0;"),
                128 => format!("let {name} = {value};"),
                _ => format!("let {name}: u{bits} = {value}.try_into().unwrap();"),
            };
            let _ = writeln!(out, "        {line}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_members_share_a_slot() {
        let member = |name: &str, ty: &str| (name.to_owned(), ty.to_owned());
        let members = vec![
            member("on", "bool"),
            member("at", "u64"),
            member("amount", "u128"),
            member("owner", "ContractAddress"),
            member("total", "u256"),
        ];
        let found = Struct { file: 0, node: 0, derives: Vec::new(), members, generic: false };
        let layout = layout(&Types::default(), &found).expect("a shorter layout");
        assert_eq!((layout.before, layout.after), (6, 4));
        let code = implementation("Order", &layout, "pub");
        assert!(code.contains("StorePacking<Order, (felt252, ContractAddress, u256)>"), "{code}");
        assert!(code.contains("amount.into()\n            + at.into() * 0x1"), "{code}");
        assert_eq!((power(1), power(64)), ("0x2".into(), format!("0x1{}", "0".repeat(16))));
    }

    #[test]
    fn a_wide_or_unknown_member_is_not_packed() {
        for ty in ["u256", "ContractAddress", "ByteArray"] {
            let members = vec![("a".to_owned(), ty.to_owned()), ("b".to_owned(), "u8".to_owned())];
            let found = Struct { file: 0, node: 0, derives: Vec::new(), members, generic: false };
            assert!(layout(&Types::default(), &found).is_none(), "{ty}");
        }
    }
}

/// Recognize only a complete field sum. In particular, no checked integer
/// arithmetic, side effects, early exits, or other uses of the iterator.
fn sum_names(body: &str) -> Option<(&str, &str)> {
    let (acc, rest) = body.strip_prefix("{let mut ")?.split_once(":felt252=0;for ")?;
    let (item, rest) = rest.split_once(" in ")?;
    let (xs, tail) = rest.split_once('{')?;
    let names = [acc, item, xs];
    if names
        .iter()
        .any(|s| s.is_empty() || !s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'))
        || xs == acc
        || xs == item
        || item == acc
        || tail != format!("{acc}+=*{item};}}{acc}}}")
    {
        return None;
    }
    Some((acc, xs))
}

pub(super) fn felt_sum(here: &Here, width: i64) -> Option<Suggestion> {
    let (tree, f) = (here.tree, here.function);
    let body = tree.tokens(f.body);
    let (acc, xs) = sum_names(&body)?;
    let input = f.params.iter().find(|p| p.name == xs)?;
    if input.by_ref || input.ty != "Span<felt252>" || f.returns.as_deref() != Some("felt252") {
        return None;
    }
    let node = tree.inside(f.body).find(|&n| tree.is(n, "ExprFor"))?;
    let chunk = fresh(tree, f, "hc_chunk");
    let lanes: Vec<_> = (0..width).map(|i| fresh(tree, f, &format!("hc_{i}"))).collect();
    let indent = tree.indent(node);
    let code = format!(
        "let mut {xs} = {xs};\n{indent}while let Some({chunk}) = {xs}.multi_pop_front::<{width}>() {{\n\
         {indent}    let [{}] = (*{chunk}).unbox();\n{indent}    {acc} += {};\n{indent}}}",
        lanes.join(", "),
        lanes.join(" + ")
    );
    let mut s = suggestion(
        here,
        "felt-sum",
        node,
        Rule::FeltSum(tree.range(node), width),
        // Different widths are alternatives, so mark the whole loop as edited.
        vec![here.edit(tree.range(node), format!("{code}\n{indent}{}", tree.text(node)))],
    );
    s.title = format!("Sum {width} field elements per iteration");
    s.reason =
        "One span operation consumes a whole chunk. The original loop sums the remainder.".into();
    s.assumes = "Core Span and felt252 operations. Short inputs can cost more. Measure representative lengths.".into();
    Some(s)
}

#[test]
fn only_pure_sums() {
    let body = "{let mut s:felt252=0;for x in xs{s+=*x;}s}";
    assert_eq!(sum_names(body), Some(("s", "xs")));
    for bad in ["s+=*x;break;", "s+=*x*2;", "s+=*y;", "s+=*x;emit();"] {
        assert_eq!(sum_names(&body.replace("s+=*x;", bad)), None);
    }
    assert_eq!(sum_names(&body.replace("felt252", "u64")), None);
}
