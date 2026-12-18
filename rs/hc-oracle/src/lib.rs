//! The upstream oracle.
//!
//! Every function here delegates to the pinned upstream crates (`cairo-lang-* =2.19.6`); nothing
//! in this crate makes a compilation decision of its own. Its outputs are what hairy-cairo must
//! first reproduce byte for byte and then beat.
//!
//! Upstream entry points used (paths relative to the crate root in the cargo registry):
//! - `cairo-lang-compiler-2.19.6/src/lib.rs` `compile_prepared_db_program`
//! - `cairo-lang-runnable-utils-2.19.6/src/builder.rs` `RunnableBuilder::new`
//! - `cairo-lang-runner-2.19.6/src/lib.rs` `SierraCasmRunner`
//! - `cairo-lang-sierra-2.19.6/src/extensions/core.rs` `CoreLibfunc::supported_ids`

pub mod backend;
pub mod casm;
pub mod census;
pub mod certificate;
pub mod compile;
pub mod corelib;
pub mod gas_costs;
pub mod libfuncs;
pub mod lowered;
pub mod run;
pub mod sierra;

/// The upstream version this oracle is pinned to.
pub const UPSTREAM_VERSION: &str = "2.19.6";
