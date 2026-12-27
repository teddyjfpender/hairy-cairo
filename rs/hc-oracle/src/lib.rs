//! The upstream oracle.
//!
//! The upstream crates pinned by `rs/Cargo.lock` make all compilation decisions.
//! Artifacts are labelled with the release linked into the binary.
//!
//! Upstream entry points used (paths relative to the crate root in the cargo registry):
//! - `cairo-lang-compiler-2.22.0/src/lib.rs` `compile_prepared_db_program`
//! - `cairo-lang-runnable-utils-2.22.0/src/builder.rs` `RunnableBuilder::new`
//! - `cairo-lang-runner-2.22.0/src/lib.rs` `SierraCasmRunner`
//! - `cairo-lang-sierra-2.22.0/src/extensions/core.rs` `CoreLibfunc::supported_ids`

pub mod backend;
pub mod call;
pub mod casm;
pub mod census;
pub mod certificate;
pub mod class_gas;
pub mod class_hash;
pub mod class_run;
pub mod code_run;
pub mod compile;
pub mod compiled_hash;
pub mod corelib;
pub mod crates;
pub mod declarations;
pub mod differ;
pub mod gas_costs;
pub mod layout;
pub mod libfuncs;
pub mod lowered;
pub mod operations;
pub mod outline;
pub mod run;
pub mod sierra;
pub mod simulation;
pub mod syntax;
pub mod vm_run;
pub mod wrapper;

/// The upstream version this oracle is pinned to.
pub const UPSTREAM_VERSION: &str = cairo_lang_filesystem::db::CORELIB_VERSION;
