//! The Haskell producer's claim table is generated from `hc_core::claim_table`, never hand-copied,
//! and every row's family kind is one the producers know how to claim.
//!
//! Regenerate the Haskell module with `HC_BLESS=1 cargo test -p hc-core --test claim_table`.

#![allow(clippy::expect_used, clippy::unwrap_used, clippy::panic)]

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::path::Path;

use hc_core::claim_table::{FAMILIES, LEMMAS};
use hc_core::claims::KNOWN_FAMILIES;

const HASKELL: &str = "hs/hc-cert/src/HairyCairo/Cert/ClaimTable.hs";

fn render_haskell() -> String {
    let mut s = String::new();
    s.push_str("-- | GENERATED from @rs/hc-core/src/claim_table.rs@ by\n");
    s.push_str(
        "-- @HC_BLESS=1 cargo test -p hc-core --test claim_table@ (in @rs/@); do not edit. The\n",
    );
    s.push_str("-- checker registry's claim table, shared by every producer.\n");
    s.push_str("module HairyCairo.Cert.ClaimTable (families, lemmas) where\n\n");
    s.push_str(
        "-- | @(generic libfunc, family kind, certificate impl name)@, in @families@ order.\n",
    );
    s.push_str("families :: [(String, String, String)]\nfamilies =\n");
    for (i, (g, k, n)) in FAMILIES.iter().enumerate() {
        let lead = if i == 0 { "  [" } else { "  ," };
        let _ = writeln!(s, "{lead} ({g:?}, {k:?}, {n:?})");
    }
    s.push_str("  ]\n\n-- | @(certificate impl name, fully qualified soundness lemma)@.\n");
    s.push_str("lemmas :: [(String, String)]\nlemmas =\n");
    for (i, (k, v)) in LEMMAS.iter().enumerate() {
        let lead = if i == 0 { "  [" } else { "  ," };
        let _ = writeln!(s, "{lead} ({k:?}, {v:?})");
    }
    s.push_str("  ]\n");
    s
}

#[test]
fn haskell_claim_table_is_generated_from_the_rust_one() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(HASKELL);
    let text = render_haskell();
    if std::env::var_os("HC_BLESS").is_some() {
        std::fs::write(&path, &text).unwrap();
    } else {
        let committed = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(
            committed == text,
            "{HASKELL} is stale; regenerate with `HC_BLESS=1 cargo test -p hc-core --test claim_table`"
        );
    }
}

#[test]
fn every_row_is_claimable_and_cites_a_lemma() {
    let mut generics = BTreeSet::new();
    for (generic, kind, name) in FAMILIES {
        assert!(generics.insert(generic), "{generic} listed twice");
        assert!(
            KNOWN_FAMILIES.contains(kind),
            "family kind `{kind}` ({generic}) is new: teach the producers to claim it \
             (hc_core::claims, HairyCairo.Cert.SierraCasm, hc-oracle certificate::v1, \
             hc-compile certificate) and add it to KNOWN_FAMILIES"
        );
        assert!(hc_core::claims::lemma(name).is_some(), "{generic}: impl `{name}` has no lemma");
    }
}
