//! The upstream oracle.
//!
//! The pinned upstream crates make all compilation decisions. The current and
//! comparison builds use `rs/Cargo.lock` and `rs/oracle-219/Cargo.lock` respectively.
//! Both label artifacts with the release linked into that binary.
//!
//! Upstream entry points used (paths relative to the crate root in the cargo registry):
//! - `cairo-lang-compiler-2.22.0/src/lib.rs` `compile_prepared_db_program`
//! - `cairo-lang-runnable-utils-2.22.0/src/builder.rs` `RunnableBuilder::new`
//! - `cairo-lang-runner-2.22.0/src/lib.rs` `SierraCasmRunner`
//! - `cairo-lang-sierra-2.22.0/src/extensions/core.rs` `CoreLibfunc::supported_ids`

pub mod backend;
pub mod casm;
pub mod census;
pub mod certificate;
pub mod class_gas;
pub mod class_run;
pub mod compile;
pub mod corelib;
pub mod gas_costs;
pub mod libfuncs;
pub mod lowered;
pub mod outline;
pub mod run;
pub mod sierra;
pub mod simulation;
pub mod syntax;
pub mod vm_run;
pub mod wrapper;

/// The upstream version this oracle is pinned to.
pub const UPSTREAM_VERSION: &str = cairo_lang_filesystem::db::CORELIB_VERSION;
