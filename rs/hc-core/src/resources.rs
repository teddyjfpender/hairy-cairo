//! Execution resources, as reported by a run of a CASM program.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// What one run of one entry point consumed.
///
/// Field names are part of the documented JSON format consumed by `bench/` and `conformance/`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResourceReport {
    /// VM steps, excluding the runner's entry header and footer.
    pub steps: u64,
    /// Memory cells allocated but never written.
    pub memory_holes: u64,
    /// Builtin instances used, keyed by builtin name (`range_check`, `pedersen`, ...).
    pub builtins: BTreeMap<String, u64>,
    /// Length of the program bytecode in felt252 words (instructions, immediates, constants).
    pub bytecode_len: u64,
}
