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

/// A single-fallthrough statement that can discharge a pending guarantee.
#[derive(Debug)]
pub enum Consumer<'a, T> {
    /// An empty branch alignment before a path of products.
    Align,
    /// A discarded ordinary result before checking the product tokens.
    Drop(&'a T),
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
    if division && let Some(Consumer::Drop(x)) = step(index) {
        if !outputs[1..offset].contains(x) || tokens.contains(x) {
            return false;
        }
        index += 1;
    }
    verify(tokens, index, word, division, step)
}

/// Inversion requires the two exact paths in the source program. One
/// starts at the fallthrough, the other at the explicit branch target.
pub fn paired_inverse<'a, T: Eq + 'a>(
    yes: (usize, &'a [T]),
    no: (usize, &'a [T]),
    mut step: impl FnMut(usize) -> Option<Consumer<'a, T>>,
) -> bool {
    [(yes, 2, 8), (no, 1, 2)].into_iter().all(|((i, outputs), offset, count)| {
        if outputs.len() != offset + count || !matches!(step(i), Some(Consumer::Align)) {
            return false;
        }
        let tokens = &outputs[offset..];
        let mut index = i + 1;
        while let Some(Consumer::Drop(x)) = step(index) {
            if tokens.contains(x) {
                return false;
            }
            index += 1;
        }
        verify(tokens, index, false, true, &mut step)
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
