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
