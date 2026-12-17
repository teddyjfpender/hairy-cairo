//! The set of generic libfunc identifiers upstream supports.

use cairo_lang_sierra::extensions::GenericLibfunc;
use cairo_lang_sierra::extensions::core::CoreLibfunc;

/// Every generic libfunc id known to upstream 2.19.6, sorted and de-duplicated.
pub fn supported_ids() -> Vec<String> {
    let mut ids: Vec<String> =
        CoreLibfunc::supported_ids().into_iter().map(|id| id.0.to_string()).collect();
    ids.sort();
    ids.dedup();
    ids
}
