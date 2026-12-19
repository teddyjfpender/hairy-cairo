//! Which statements a registry-claims certificate claims: the checker registry's `families`,
//! from [`crate::claim_table`], the one copy every producer shares (see there for the checks that
//! keep it equal to the checker's).
//!
//! A family of kind `fixed` is claimed outright. The other kinds re-derive an amount from the
//! declaration (a size, an index), so a producer claims them only when it can: the conditions
//! live in each producer, one per kind in [`KNOWN_FAMILIES`]. The baseline kinds (`smallAdd`,
//! `sub`, `feltConst`, `constAsImmediate`, `branchAlign`, `enumInit`, `enumMatch`) are claimed by
//! every producer's §4.2.1 baseline table already.

use crate::claim_table::{FAMILIES, LEMMAS};

/// Strict width limit of a downcast from the whole field. Reducing
/// 2^251 + 17 * 2^192 + 1 modulo 2^128 - 1 folds the powers by 128.
pub const FIELD_CAST_LIMIT: u128 = (1 << 123) + (17 << 64) + 1;

/// Largest integer factor whose product with 2^128 is below Cairo's prime.
pub const DIV_FACTOR_LIMIT: u128 = (1 << 123) + (17 << 64);

/// The family kinds the producers know how to claim. The drift test fails when the registry
/// gains another.
pub const KNOWN_FAMILIES: &[&str] = &[
    "fixed",
    "smallAdd",
    "sub",
    "feltConst",
    "constAsImmediate",
    "branchAlign",
    "enumInit",
    "enumMatch",
    "enumMatchV2",
    "structDeconstruct",
    "allocLocal",
    "finalizeLocals",
    "redepositGas",
    "withdrawGas",
    "trim",
    "downcast",
    "elemSize",
    "positiveSize",
    "circuit",
    "limbCount",
    "traceFlag",
    "cheatcodeSelector",
    "boxedEnum",
    "staticBox",
    "localBox",
    "getBuiltinCosts",
    "withdrawGasAll",
    "signedOverflow",
    "constrainInt",
    "indexEnum",
    "noArgs",
    "verifyU32",
    "boundedDiv",
    "unspentGas",
    "feltOpConst",
    "qmConst",
    "unitElem",
];

/// Hint-bearing instruction addresses in a statement's half-open word interval.
/// The caller indexes sorted instruction starts once for the whole program.
#[must_use]
pub fn hint_addresses(pcs: &[usize], start: usize, end: usize) -> &[usize] {
    let lo = pcs.partition_point(|pc| *pc < start);
    let hi = pcs.partition_point(|pc| *pc < end);
    pcs.get(lo..hi).unwrap_or_default()
}

/// The registry family of a generic libfunc: `(kind, certificate impl name)`.
#[must_use]
pub fn family(generic: &str) -> Option<(&'static str, &'static str)> {
    FAMILIES.iter().find(|(g, _, _)| *g == generic).map(|(_, kind, name)| (*kind, *name))
}

/// The fully qualified soundness lemma an implementation's hints cite.
#[must_use]
pub fn lemma(implementation: &str) -> Option<&'static str> {
    LEMMAS.iter().find(|(name, _)| *name == implementation).map(|(_, lemma)| *lemma)
}

/// Where the legacy empty selector originates.
#[derive(Debug, PartialEq, Eq)]
pub enum EmptyOrigin {
    /// Direct parameter of an otherwise unreachable function.
    Parameter,
    /// Statement and arm of an enclosing enum match.
    Carrier(usize, usize),
}

/// Follow only unique incoming edges. The adapter identifies disjoint,
/// single-fallthrough invocations and verifies the origin's declared type.
pub fn empty_path<'a>(
    index: usize,
    entries: &(impl Iterator<Item = usize> + Clone),
    edges: &(impl Iterator<Item = (usize, usize, usize)> + Clone),
    disjoint: impl Fn(usize) -> Option<&'a str>,
) -> Option<EmptyOrigin> {
    let mut site = index;
    let mut aligned = false;
    loop {
        let mut incoming = edges.clone().filter(|&(_, _, target)| target == site);
        let edge = incoming.next();
        if incoming.next().is_some() {
            return None;
        }
        if entries.clone().any(|i| i == site) {
            return (site == index && edge.is_none()).then_some(EmptyOrigin::Parameter);
        }
        let (parent, arm, _) = edge?;
        if aligned {
            return Some(EmptyOrigin::Carrier(parent, arm));
        }
        if arm != 0 || site.checked_sub(1)? != parent {
            return None;
        }
        match disjoint(parent)? {
            "branch_align" => aligned = true,
            "disable_ap_tracking"
            | "store_temp"
            | "redeposit_gas"
            | "const_as_immediate"
            | "array_append" => {}
            _ => return None,
        }
        site = parent;
    }
}

/// A single-fallthrough statement that can discharge a pending guarantee.
#[derive(Debug)]
pub enum Consumer<'a, T> {
    /// An empty branch alignment before a path of products.
    Align,
    /// A discarded ordinary result before checking the product tokens.
    Drop(&'a T),
    /// A stack write preserving the same binding.
    Save(&'a T),
    /// A disjoint unary store or redeposit on an inversion branch.
    Unary(&'a T, &'a T),
    /// Range-check argument, guarantee, and range-check result.
    Product(&'a T, &'a T, &'a T),
    /// The analogous arguments for the zero-based u32 verifier.
    Word(&'a T, &'a T, &'a T),
}

/// Apply the same ordered consumer and liveness checks as the Lean registry.
/// The adapter supplies only single-fallthrough invocations. A consumer
/// cannot consume or shadow any of the still-pending guarantees.
pub fn paired<'a, T: Eq + 'a>(
    name: &str,
    results: Option<&'a [T]>,
    mut step: impl FnMut(usize) -> Option<Consumer<'a, T>>,
) -> bool {
    let (offset, count, word, division) = match name {
        "u128_guarantee_mul" => (2, 1, false, false),
        "u128_to_u32_guarantees" => (0, 4, true, false),
        "u256_safe_divmod" => (3, 1, false, true),
        "u512_safe_divmod_by_u256" => (3, 5, false, true),
        "u256_guarantee_inv_mod_n" => return false, // requires paired_inverse
        _ => return true,
    };
    let Some(outputs) = results.filter(|xs| xs.len() == offset + count) else {
        return false;
    };
    let tokens = &outputs[offset..];
    let mut index = 1;
    if !word {
        // Division also produces a range-check pointer. Only the two
        // ordinary results may be discarded and each only once.
        let ordinary = &outputs[usize::from(division)..offset];
        let mut prior = None;
        for _ in ordinary {
            let Some(Consumer::Drop(x)) = step(index) else {
                break;
            };
            if !ordinary.contains(x) || tokens.contains(x) || prior == Some(x) {
                return false;
            }
            prior = Some(x);
            index += 1;
        }
    }
    verify(tokens, index, word, false, &mut step)
        || (division && verify(tokens, index, word, true, &mut step))
}

/// Inversion requires the two exact paths in the source program. One
/// starts at the fallthrough, the other at the explicit branch target.
pub fn paired_inverse<'a, T: Eq + 'a>(
    yes: (usize, &'a [T]),
    no: (usize, &'a [T]),
    mut step: impl FnMut(usize) -> Option<Consumer<'a, T>>,
    bundle: impl Fn(usize, &[T]) -> bool,
) -> bool {
    [(yes, 2, 8), (no, 1, 2)].into_iter().all(|((i, outputs), offset, count)| {
        if outputs.len() != offset + count || !matches!(step(i), Some(Consumer::Align)) {
            return false;
        }
        let tokens = &outputs[offset..];
        let mut index = i + 1;
        loop {
            match step(index) {
                Some(Consumer::Drop(x) | Consumer::Save(x)) if !tokens.contains(x) => {}
                Some(Consumer::Unary(x, y)) if !tokens.contains(x) && !tokens.contains(y) => {}
                _ => break,
            }
            index += 1;
        }
        verify(tokens, index, false, true, &mut step)
            || verify(tokens, index, false, false, &mut step)
            || bundle(index, tokens)
    })
}

fn verify<'a, T: Eq + 'a>(
    mut tokens: &'a [T],
    mut index: usize,
    word: bool,
    reverse: bool,
    mut step: impl FnMut(usize) -> Option<Consumer<'a, T>>,
) -> bool {
    while let Some((token, rest)) = if reverse { tokens.split_last() } else { tokens.split_first() }
    {
        // An out-of-line product verifier receives two stack arguments.
        // Identity stores may rebind the pointer and/or the very same token.
        if !word {
            for _ in 0..2 {
                if !matches!(step(index), Some(Consumer::Save(_))) {
                    break;
                }
                index += 1;
            }
        }
        let (rc, arg, out) = match step(index) {
            Some(Consumer::Word(r, t, w)) if word => (r, t, w),
            Some(Consumer::Product(r, t, w)) if !word => (r, t, w),
            _ => return false,
        };
        if arg != token || [rc, arg, out].iter().any(|x| rest.contains(x)) {
            return false;
        }
        tokens = rest;
        index += 1;
    }
    true
}

/// Source operations recognized by the tuple verifier. Type identifiers on
/// stack writes and tuple construction bind the caller to the helper signature.
#[derive(Debug)]
pub enum TupleOp {
    /// Store of the given type.
    Save(u64),
    /// Struct construction of the given type.
    Pack(u64),
    /// Struct deconstruction by declared field widths.
    Unpack(Vec<usize>),
    /// Discard the empty unit.
    Drop,
    /// Consume a four-cell product.
    Verify,
    /// Direct call with parameter variables and optional (range-check, pair)
    /// input types when this callee has the required top-level signature.
    Call(usize, Vec<u64>, Option<(u64, u64)>),
    /// End a helper.
    Return,
}

/// Operation, input variables and declared result bindings.
#[derive(Debug)]
pub struct TupleStep(pub TupleOp, pub Vec<u64>, pub Vec<u64>);

enum Packet {
    Pointer,
    Products(Vec<bool>),
}

fn split_products(widths: &[usize], labels: Vec<bool>) -> Option<Vec<Packet>> {
    let mut labels = labels.into_iter();
    let mut values = Vec::with_capacity(widths.len());
    for width in widths {
        values.push(Packet::Products(match width {
            0 => vec![],
            4 => vec![labels.next()?],
            _ => return None,
        }));
    }
    labels.next().is_none().then_some(values)
}

fn bind_packets(
    env: &mut std::collections::BTreeMap<u64, Packet>,
    ids: &[u64],
    values: Vec<Packet>,
) -> Option<()> {
    if ids.len() != values.len() || ids.iter().enumerate().any(|(i, v)| ids[..i].contains(v)) {
        return None;
    }
    env.extend(ids.iter().copied().zip(values));
    Some(())
}

/// Replay the same bounded symbolic trace as TupleChecks.run. Reading
/// arguments consumes the bindings, including when crossing a call.
fn run_tuple(
    source: &impl Fn(usize) -> Option<TupleStep>,
    mut index: usize,
    params: &[u64],
    inputs: Vec<Packet>,
    budget: &mut usize,
    checked: &mut Vec<bool>,
) -> Option<Vec<Packet>> {
    use Packet::{Pointer, Products};
    let mut env = std::collections::BTreeMap::new();
    bind_packets(&mut env, params, inputs)?;
    loop {
        *budget = budget.checked_sub(1)?;
        let TupleStep(op, args, outs) = source(index)?;
        let values = args.iter().map(|x| env.remove(x)).collect::<Option<Vec<_>>>()?;
        let results = match op {
            TupleOp::Return => return Some(values),
            TupleOp::Call(entry, ids, _) => {
                run_tuple(source, entry, &ids, values, budget, checked)?
            }
            TupleOp::Save(_) if values.len() == 1 => values,
            TupleOp::Pack(_) => {
                let mut labels = Vec::new();
                for packet in values {
                    let Products(items) = packet else { return None };
                    labels.extend(items);
                }
                vec![Products(labels)]
            }
            TupleOp::Unpack(widths) if values.len() == 1 => {
                let Products(labels) = values.into_iter().next()? else { return None };
                split_products(&widths, labels)?
            }
            TupleOp::Drop if matches!(values.as_slice(), [Products(ls)] if ls.is_empty()) => vec![],
            TupleOp::Verify => {
                let [Pointer, Products(ls)] = values.as_slice() else { return None };
                let [label] = ls.as_slice() else { return None };
                checked.push(*label);
                vec![Pointer]
            }
            _ => return None,
        };
        bind_packets(&mut env, &outs, results)?;
        index += 1;
    }
}

/// The packed pair must reach a helper that checks each product exactly
/// once and returns only the range-check pointer.
pub fn tuple_products(
    index: usize,
    tokens: [u64; 2],
    source: impl Fn(usize) -> Option<TupleStep>,
) -> Option<bool> {
    use Packet::{Pointer, Products};
    let TupleStep(TupleOp::Pack(pair), args, packed) = source(index)? else { return None };
    let [tuple] = packed.as_slice() else { return None };
    let TupleStep(TupleOp::Save(rc), pointer, saved) = source(index + 1)? else { return None };
    let [range] = pointer.as_slice() else { return None };
    let TupleStep(TupleOp::Save(ty), fields, stored) = source(index + 2)? else { return None };
    let TupleStep(TupleOp::Call(entry, params, Some(signature)), inputs, outputs) =
        source(index + 3)?
    else {
        return None;
    };
    if tokens[0] == tokens[1]
        || (args != tokens && args != [tokens[1], tokens[0]])
        || tuple == range
        || saved != pointer
        || ty != pair
        || fields != packed
        || stored != packed
        || signature != (rc, pair)
        || inputs != [*range, *tuple]
        || outputs.len() != 1
    {
        return None;
    }
    let mut checked = vec![];
    let params_in = vec![Pointer, Products(vec![false, true])];
    let results = run_tuple(&source, entry, &params, params_in, &mut 64, &mut checked)?;
    Some(matches!(results.as_slice(), [Pointer]) && matches!(checked.as_slice(), [x,y] if x != y))
}

/// Only split words can postpone their verification across a function
/// return. All provisional sites must later pass [`boxed_words`] together.
pub fn defer_word(name: &str, site: usize, exports: &mut Vec<usize>) -> bool {
    if name != "u128_to_u32_guarantees" {
        return false;
    }
    exports.push(site);
    true
}

/// Sierra control flow and operand identities needed for checking the
/// export of four-word guarantee groups. A simple operation has exactly
/// one fallthrough. Call targets are statement indices.
#[derive(Debug)]
pub enum MessageStep<'a, T> {
    /// The returned variables.
    Return(&'a [T]),
    /// A libfunc, its arguments and the results bound on the next step.
    Invoke(&'a str, &'a [T], &'a [T]),
    /// The resolved callee entry and the results in the caller.
    Call(usize, &'a [T]),
    /// All targets of any other branching instruction.
    Branch(Vec<usize>),
}

fn packed<T: Eq>(steps: &[MessageStep<'_, T>], site: usize) -> bool {
    use MessageStep::{Invoke, Return};
    let Some(Invoke("u128_to_u32_guarantees", _, tokens)) = steps.get(site) else { return false };
    if tokens.len() != 4 {
        return false;
    }
    for index in site + 1..=site + 7 {
        match steps.get(index) {
            Some(Invoke("dup" | "u128_to_u32_guarantees", args, outs))
                if args.iter().chain(*outs).all(|t| !tokens.contains(t)) => {}
            Some(Invoke("struct_construct", args, [tuple])) => {
                return args.len() == 16
                    && args.iter().enumerate().all(|(k, x)| !args[..k].contains(x))
                    && args.chunks_exact(4).any(|part| part == *tokens)
                    && matches!(steps.get(index + 1..index + 5), Some([
                        Invoke("store_local", [_, payload], [local]),
                        Invoke("local_into_box", [source], [pointer]),
                        Invoke("store_temp", [operand], [result]),
                        Return([returned]),
                    ]) if tuple == payload && local == source && pointer == operand && result == returned);
            }
            _ => return false,
        }
    }
    false
}

fn consumed<T: Eq>(steps: &[MessageStep<'_, T>], i: usize, results: &[T]) -> bool {
    use MessageStep::Invoke;
    let [token] = results else { return false };
    for step in steps.iter().skip(i + 1).take(8) {
        match step {
            Invoke(
                "blake2s_compress_guarantees" | "blake2s_finalize_guarantees",
                [_, _, msg],
                [_],
            ) => return token == msg,
            Invoke("const_as_immediate" | "const_as_box" | "store_temp", args, outs)
                if !args.contains(token) && !outs.contains(token) => {}
            _ => return false,
        }
    }
    false
}

/// Check the whole-program condition of Messages.linked. No edge from an
/// ordinary function can enter an exporting function except via a call
/// whose continuation consumes the actual box as the BLAKE message.
pub fn boxed_words<T: Eq>(
    sites: &[usize],
    entries: &[usize],
    steps: &[MessageStep<'_, T>],
) -> bool {
    use MessageStep::{Branch, Call, Invoke, Return};
    let owner = |i| entries.iter().copied().filter(|e| *e <= i).max().unwrap_or(0);
    let exports = sites.iter().map(|&i| owner(i)).collect::<Vec<_>>();
    let tracked = |i| exports.contains(&owner(i));
    sites.iter().all(|&i| packed(steps, i))
        && exports.iter().all(|e| steps.iter().any(|s| matches!(s, Call(j, _) if j == e)))
        && steps.iter().enumerate().all(|(i, s)| match s {
            Return(_) => true,
            Branch(targets) => tracked(i) || targets.iter().all(|&t| !tracked(t)),
            Invoke(..) => tracked(i) || !tracked(i + 1),
            Call(entry, results) => {
                (tracked(i) || !tracked(i + 1)) && (!tracked(*entry) || consumed(steps, i, results))
            }
        })
}
