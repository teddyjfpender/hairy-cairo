//! The rule library. A rule is a row of data. Those for contracts rewrite Sierra and are functions
//! of this crate. The off-chain ones rewrite CASM or loops and are pure functions of `hc-opt`. The
//! two tables are separate because an off-chain result cannot be deployed: the network compiles
//! contracts from Sierra itself.

use anyhow::{Result, ensure};
use serde_json::Value;

use super::inline::{Costs, Product};
use super::keep::{Keep, calls};
use super::search::Limits;
use super::{
    branches, divisions, hash_cse, inline, joins, narrow, pattern, products, reuse, share, tail,
};
use crate::problem::{Code, Problem};

/// How a rule for contracts finds its sites.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Sites {
    /// All that the rewrite makes without a restriction.
    All,
    /// `refund` estimates which ones pay for themselves.
    Refunds,
}

type Rewrite = fn(&Value, &Costs, &Keep) -> Result<Product>;

/// What a rule for contracts runs.
#[derive(Clone, Copy)]
enum Work {
    /// Its sites are all that it makes without a restriction.
    Code(Rewrite),
    /// The sites to try come from the second function, since they need not all fit together.
    Offered(Rewrite, fn(&Value, &Costs) -> Result<Vec<usize>>),
    /// The pattern with the name of the rule in `library.rules`.
    Library,
    Pattern(&'static pattern::Rule),
}

/// A rewrite of Sierra that the stock class compiler accepts afterwards.
#[derive(Clone, Copy)]
pub(super) struct Contract {
    /// Also the name of the files with its output.
    pub(super) name: &'static str,
    /// The `hc-check` command for one step. Without one, only the comparison of gas covers it.
    pub(super) checker: Option<&'static str>,
    /// Part of the default set.
    pub(super) stock: bool,
    /// The comparison of gas can follow it.
    pub(super) compared: bool,
    pub(super) sites: Sites,
    work: Work,
}

impl Contract {
    pub(super) fn apply(&self, input: &Value, prices: &Costs, keep: &Keep) -> Result<Product> {
        match self.work {
            Work::Code(apply) | Work::Offered(apply, _) => apply(input, prices, keep),
            Work::Library => pattern::apply(&pattern::shipped(self.name)?, input, prices, keep),
            Work::Pattern(rule) => pattern::apply(rule, input, prices, keep),
        }
    }

    /// Its sites are all that it makes without a restriction.
    pub(super) fn makes_all(&self) -> bool {
        matches!(self.work, Work::Code(_))
    }

    /// The sites to try.
    pub(super) fn offer(&self, input: &Value, prices: &Costs) -> Result<Vec<usize>> {
        match self.work {
            Work::Code(apply) => calls(&apply(input, prices, &Keep::default())?.2),
            Work::Offered(_, offer) => offer(input, prices),
            Work::Library => pattern::candidates(&pattern::shipped(self.name)?, input, prices),
            Work::Pattern(rule) => pattern::candidates(rule, input, prices),
        }
    }

    /// The pattern of a rule that ships as one.
    pub(super) fn library(rule: &pattern::Rule) -> Option<Self> {
        CONTRACT.into_iter().find(|r| r.name == rule.name && matches!(r.work, Work::Library))
    }

    /// A rule that the user wrote. Only the comparison of gas covers it.
    pub(super) fn written(rule: pattern::Rule) -> Result<Self> {
        ensure!(
            CONTRACT.iter().all(|r| r.name != rule.name)
                && !["base", "next", "price", "program", "traces", "manifest", "none"]
                    .contains(&rule.name.as_str()),
            "the name {} is taken",
            rule.name
        );
        // The rules of a run last as long as the process.
        let rule: &'static pattern::Rule = Box::leak(Box::new(rule));
        Ok(contract(&rule.name, None, Work::Pattern(rule)))
    }
}

const fn contract(name: &'static str, checker: Option<&'static str>, work: Work) -> Contract {
    Contract { name, checker, stock: true, compared: true, sites: Sites::All, work }
}

/// In the order in which they run.
pub(super) const CONTRACT: [Contract; 13] = [
    contract("products", None, Work::Code(products::apply)),
    contract("narrow", Some("sierra-narrow"), Work::Code(narrow::apply)),
    contract("divisions", None, Work::Code(divisions::apply)),
    // `reuse` finds what this one finds and more.
    Contract { stock: false, ..contract("hash", Some("sierra-hash"), Work::Code(hash_cse::apply)) },
    contract("share", Some("sierra-share"), Work::Code(share::apply)),
    Contract {
        stock: false,
        compared: false,
        ..contract("tail", Some("sierra-tail"), Work::Code(|v, c, _| tail::apply(v, c)))
    },
    // Inlining uses up slack that refunds give back, so it is not in the default set.
    Contract {
        stock: false,
        ..contract("inline", Some("sierra-inline"), Work::Code(inline::apply))
    },
    Contract {
        stock: false,
        ..contract("branches", Some("sierra-branches"), Work::Code(branches::apply))
    },
    contract("reuse", None, Work::Offered(reuse::apply, reuse::candidates)),
    // These two are written as patterns in `library.rules`.
    contract("known", None, Work::Library),
    contract("again", None, Work::Library),
    contract("joins", None, Work::Code(joins::apply)),
    // Last, so that the savings of the others can pay for its stores.
    Contract { sites: Sites::Refunds, ..contract("refund", None, Work::Code(reuse::apply)) },
];

/// An off-chain rewrite. `hc-opt` proposes it.
pub(super) struct Offchain {
    pub(super) name: &'static str,
    /// The start of the names of its files.
    pub(super) file: &'static str,
    /// The `hc-check` command for one step.
    pub(super) checker: &'static str,
    /// The `hc-check` command that computes a plan for it.
    pub(super) plan: Option<&'static str>,
    /// It rewrites Sierra, and the result is lowered again.
    pub(super) sierra: bool,
    /// It also takes CASM with gas charges, and then keeps them.
    pub(super) metered: bool,
    /// No rule can follow, since it moves the boundaries of Sierra statements.
    pub(super) last: bool,
    /// A program without any of these operations has no site. An empty list means no filter.
    pub(super) wants: &'static [&'static str],
    pub(super) limits: Limits,
}

const fn offchain(name: &'static str, checker: &'static str) -> Offchain {
    Offchain {
        name,
        file: name,
        checker,
        plan: None,
        sierra: false,
        metered: false,
        last: false,
        wants: &[],
        limits: Limits::ONCE,
    }
}

/// In the order in which they run.
pub(super) const OFFCHAIN: [Offchain; 8] = [
    Offchain {
        plan: Some("plan-fold"),
        last: true,
        wants: &["int_range_pop_front", "felt252_is_zero", "array_slice", "felt252_dict_squash"],
        ..offchain("fold", "casm-fold")
    },
    Offchain {
        plan: Some("plan-product"),
        last: true,
        wants: &["u128_guarantee_mul"],
        ..offchain("product", "casm-product")
    },
    Offchain { file: "o1", sierra: true, ..offchain("loop", "o1-loop") },
    offchain("o2", "casm-o2"),
    offchain("power", "casm-power"),
    offchain("unroll", "casm-unroll"),
    Offchain {
        limits: Limits { refused: 24, rounds: 24, ..Limits::ONCE },
        ..offchain("superopt", "casm-superopt")
    },
    Offchain { metered: true, ..offchain("compact", "casm-superopt") },
];

/// Check a list of rule names from the command line.
pub(super) fn known(names: &[String], all: &[&str]) -> Result<()> {
    let usage = |reason: String| {
        Err(Problem::new(Code::Usage, reason, "correct the names after --rules").into())
    };
    if let Some(name) = names.iter().find(|n| *n != "none" && !all.contains(&n.as_str())) {
        return usage(format!("unknown rule {name}, expected none or some of {}", all.join(", ")));
    }
    if names.len() > 1 && names.iter().any(|n| n == "none") {
        return usage("none excludes other rules".into());
    }
    Ok(())
}
