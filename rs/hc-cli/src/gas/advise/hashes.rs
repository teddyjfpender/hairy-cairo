//! Source proposals only. Keep the first dynamic hash at its original use,
//! including when a loop is empty or a branch containing a syscall is skipped.
use sha3::{Digest, Keccak256};

use super::cost::Rule;
use super::rules::suggestion;
use super::suggest::{Here, Suggestion, fresh};
use super::tree::{Node, View};

/// Restrict folding to an exact fully qualified call and unescaped ASCII.
/// Cairo returns the digest as a little-endian u256.
fn constant(text: &str) -> Option<String> {
    let literal =
        text.strip_prefix("core::keccak::compute_keccak_byte_array(@\"")?.strip_suffix("\")")?;
    if !literal.bytes().all(|b| (32..=126).contains(&b) && !matches!(b, b'"' | b'\\')) {
        return None;
    }
    let bytes = Keccak256::digest(literal.as_bytes());
    let value = num_bigint::BigUint::from_bytes_le(&bytes);
    Some(format!("0x{value:x}_u256"))
}

fn fold(here: &Here, node: Node) -> Option<Suggestion> {
    let tree = here.tree;
    let value = constant(tree.text(node))?;
    let range = tree.range(node);
    let mut s = suggestion(
        here,
        "constant-keccak",
        node,
        Rule::All(vec![range]),
        vec![here.edit(range, value)],
    );
    s.title = "Precompute the Keccak digest of this byte string".into();
    s.reason = "All bytes are literal. The digest is the same in every call.".into();
    s.assumes =
        "Standard core Keccak-256 and ByteArray semantics. Check both u128 limbs in tests.".into();
    Some(s)
}

/// Repeated identical field additions equal multiplication by the trip
/// count. Accept only a complete reduction, with the first hash still guarded.
fn repeated_sum(here: &Here, node: Node, input: &str, result: &str) -> Option<Suggestion> {
    let (tree, f) = (here.tree, here.function);
    if f.returns.as_deref() != Some("felt252") {
        return None;
    }
    let original = tree.tokens(node);
    let body = tree.tokens(f.body);
    let simplified = body.replace(&original, "HASH");
    let pattern = if result == "u256" {
        "{let mut $sum:felt252=0;for $index in 0..$n{let $h=HASH;$sum+=$h.low.into();}$sum}"
    } else {
        "{let mut $sum:felt252=0;for $index in 0..$n{let $h=HASH;$sum+=$h;}$sum}"
    };
    let vars = super::lanes::bindings(pattern, &simplified)?;
    let n = vars["n"];
    if !f.params.iter().any(|p| p.name == n && p.ty == "u32" && !p.by_ref)
        || vars.values().any(|&v| v == input)
        || body.contains("HASH")
        || tree.text(f.body).contains("//")
        || tree.text(f.body).contains("/*")
    {
        return None;
    }
    let limb = if result == "u256" { ".low.into()" } else { "" };
    let code = format!(
        "{{\n    if {n} == 0 {{ return 0; }}\n    let hc_term: felt252 = {original}{limb};\n    hc_term * {n}.into()\n}}"
    );
    let range = tree.range(f.body);
    let patch = here.edit(range, code.replace('\n', &format!("\n{}", tree.indent(f.node))));
    let mut s = suggestion(here, "hash-sum", node, Rule::Once(vec![range]), vec![patch]);
    s.title = "Replace repeated additions of an invariant digest with one field product".into();
    s.reason = "A nonempty loop adds the same field element on every iteration. The zero-count path skips hashing.".into();
    s.assumes = "Core hash functions, felt252 arithmetic and u32 range semantics. Check zero and single-iteration calls.".into();
    Some(s)
}

/// Accept only direct reads of an immutable function parameter. In particular
/// a span local to a loop, an updated state or a different slice cannot match.
fn invariant(here: &Here, node: Node) -> Option<Suggestion> {
    let (tree, f) = (here.tree, here.function);
    let text = tree.tokens(node);
    let (input, ty, result) = [
        ("starknet::syscalls::keccak_syscall(", ").unwrap_syscall()", "Span<u64>", "u256"),
        ("core::keccak::keccak_u256s_le_inputs(", ")", "Span<u256>", "u256"),
        ("core::keccak::keccak_u256s_be_inputs(", ")", "Span<u256>", "u256"),
        ("core::poseidon::poseidon_hash_span(", ")", "Span<felt252>", "felt252"),
    ]
    .into_iter()
    .find_map(|(prefix, suffix, ty, result)| {
        Some((text.strip_prefix(prefix)?.strip_suffix(suffix)?, ty, result))
    })?;
    if !f.params.iter().any(|p| p.name == input && p.ty == ty && !p.by_ref && !p.mutable)
        || tree.declared(f.body).contains(&input)
    {
        return None;
    }
    let mut ancestors = tree.around(node);
    let outer = ancestors
        .find(|&n| matches!(tree.kind(n), "ExprFor" | "ExprWhile" | "ExprLoop" | "ExprClosure"))?;
    if tree.is(outer, "ExprClosure") || tree.around(outer).any(|n| tree.is(n, "ExprClosure")) {
        return None;
    }
    let statement = tree.parent(outer)?;
    if !tree.is(statement, "StatementExpr") {
        return None;
    }
    if let Some(sum) = repeated_sum(here, node, input, result) {
        return Some(sum);
    }
    let cache = fresh(tree, f, &format!("hc_digest_{node}"));
    let tmp = fresh(tree, f, "hc_value");
    let declare = format!("let mut {cache}: Option<{result}> = Option::None;");
    let original = tree.text(node);
    let edit = format!(
        "(match {cache} {{ Option::Some({tmp}) => {tmp}, Option::None => {{ let {tmp} = {original}; {cache} = Option::Some({tmp}); {tmp} }} }})"
    );
    let mut s = suggestion(
        here,
        "invariant-hash",
        node,
        Rule::Once(vec![tree.range(node)]),
        vec![here.before(statement, &declare), here.edit(tree.range(node), edit)],
    );
    s.title = format!("Reuse the digest of `{input}` in this loop");
    s.reason = "The input span is an immutable parameter. Cache the first result only when execution reaches the hash.".into();
    s.assumes = "Standard core hash and syscall semantics with sufficient gas. Measure cache overhead on short loops.".into();
    Some(s)
}

pub(super) fn find(here: &Here) -> Vec<Suggestion> {
    let tree = here.tree;
    tree.inside(here.function.body)
        .filter_map(|node| match tree.view(node) {
            View::Call { .. } => fold(here, node).or_else(|| invariant(here, node)),
            View::Method { call, .. } if tree.callee(call).last() == Some(&"unwrap_syscall") => {
                invariant(here, node)
            }
            _ => None,
        })
        .collect()
}

#[test]
fn literal_bytes_only() {
    let hash = |s: &str| constant(&format!("core::keccak::compute_keccak_byte_array(@\"{s}\")"));
    assert_eq!(
        hash("").as_deref(),
        Some("0x70a4855d04d8fa7b3b2782ca53b600e5c003c7dcb27d7e923c23f7860146d2c5_u256")
    );
    assert!(hash("a\\nb").is_none());
    assert!(hash("é").is_none());
    assert!(hash("\" + other + \"").is_none());
}
