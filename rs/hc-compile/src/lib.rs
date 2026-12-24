//! The production Sierra -> CASM compiler.
//!
//! An independent implementation (it never links upstream, DEP-6) of upstream
//! `cairo-lang-sierra-to-casm` 2.22.0 on the M1 libfunc subset: the same subset the Haskell
//! reference compiler (`hs/hc-compile`) supports. On every program in the subset its CASM is
//! byte-identical to the oracle's and to Haskell's, and it emits the same
//! `hc-cert/sierra-casm/v1` certificate, byte for byte; `hc-conform differential` checks all
//! three. A program outside the subset is declined before any code is produced, naming the first
//! unsupported libfunc.
//!
//! Module map: [`registry`] (types, sizes, signatures), [`gas`] (the gas solver), [`ap_change`]
//! (the ap-change solver),
//! [`builder`] (the CASM builder), [`invocation`] and [`libfuncs`] (per-statement code),
//! [`compiler`] (the statement loop and relocation), [`certificate`] (v1 certificate and the
//! CASM artifact).

pub mod ap_change;
pub mod builder;
pub mod certificate;
pub mod compiler;
mod decl_cache;
pub mod describe;
pub mod dict;
mod edges;
pub mod execution;
pub mod expression;
pub mod gas;
pub mod invocation;
pub mod ir;
pub mod libfuncs;
pub mod registry;

pub use compiler::{
    CompileError, CompiledProgram, Perturbation, compile, compile_perturbed, compile_sierra_json,
    compile_with_entry_costs, compile_with_gas, faults,
};
