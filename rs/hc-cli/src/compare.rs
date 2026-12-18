//! Exact source-front-end comparison modulo concrete declaration numbering.
//!
//! Work on JSON as well as the typed program. The latter does not retain
//! every occurrence of a debug name or every property of the wire format.
//! A comparison can only make a native build fail. It never replaces it with
//! an oracle build.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;

#[derive(Debug)]
struct Ids(BTreeMap<u64, usize>);

impl Ids {
    fn declarations(doc: &Value, key: &str) -> Result<Self> {
        let rows = doc[key].as_array().with_context(|| format!("missing {key}"))?;
        let mut map = BTreeMap::new();
        for (index, row) in rows.iter().enumerate() {
            let id = row["id"]["id"].as_u64().context("invalid Sierra declaration id")?;
            ensure!(map.insert(id, index).is_none(), "duplicate id {id} in {key}");
        }
        Ok(Self(map))
    }

    fn rename(&self, value: &mut Value) -> Result<()> {
        let id = value.get_mut("id").context("missing Sierra declaration reference")?;
        let number = id.as_u64().context("invalid Sierra declaration reference")?;
        let index = self.0.get(&number).with_context(|| format!("undeclared id {number}"))?;
        *id = Value::from(*index);
        Ok(())
    }
}

fn rows<'a>(value: &'a mut Value, key: &str) -> Result<&'a mut Vec<Value>> {
    value.get_mut(key).and_then(Value::as_array_mut).with_context(|| format!("expected {key} list"))
}

/// Only rename positions that the Sierra v1 schema identifies as concrete
/// type, function or libfunc references. Leave user type hashes, literals,
/// variables, entry points, branch targets and all debug names untouched.
fn normalize(bytes: &[u8]) -> Result<Value> {
    hc_sierra::parse_json(bytes).context("expected versioned Sierra")?;
    let mut doc: Value = serde_json::from_slice(bytes)?;
    let types = Ids::declarations(&doc, "type_declarations")?;
    let libs = Ids::declarations(&doc, "libfunc_declarations")?;
    let funcs = Ids::declarations(&doc, "funcs")?;
    for (name, ids) in [("type_declarations", &types), ("libfunc_declarations", &libs)] {
        for item in rows(&mut doc, name)? {
            ids.rename(&mut item["id"])?;
            for arg in rows(&mut item["long_id"], "generic_args")? {
                for (tag, map) in [("Type", &types), ("UserFunc", &funcs), ("Libfunc", &libs)] {
                    if let Some(reference) = arg.get_mut(tag) {
                        map.rename(reference)?;
                    }
                }
            }
        }
    }
    for stmt in rows(&mut doc, "statements")? {
        if let Some(call) = stmt.get_mut("Invocation") {
            libs.rename(&mut call["libfunc_id"])?;
        }
    }
    for func in rows(&mut doc, "funcs")? {
        funcs.rename(&mut func["id"])?;
        for field in ["param_types", "ret_types"] {
            for ty in rows(&mut func["signature"], field)? {
                types.rename(ty)?;
            }
        }
        for param in rows(func, "params")? {
            types.rename(&mut param["ty"])?;
        }
    }
    Ok(doc)
}

pub(crate) fn require_match(native: &[u8], upstream: &[u8]) -> Result<()> {
    let local = normalize(native).context("invalid native Sierra")?;
    let reference = normalize(upstream).context("invalid Cairo 2.19.6 Sierra")?;
    if local == reference {
        return Ok(());
    }
    for section in ["type_declarations", "libfunc_declarations", "statements", "funcs"] {
        let a = local[section].as_array().context("missing native section")?;
        let b = reference[section].as_array().context("missing upstream section")?;
        if let Some(index) = a.iter().zip(b).position(|(x, y)| x != y) {
            bail!("Sierra differs at {section}[{index}] after renumbering declarations");
        }
        ensure!(
            a.len() == b.len(),
            "different {section} counts (native {}, upstream {})",
            a.len(),
            b.len()
        );
    }
    bail!("Sierra document metadata differs")
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    // Exercise all declaration-reference positions. The synthetic declarations
    // only need to parse. Type checking and lowering are separate obligations.
    fn fixture(ty: u64, lib: u64, func: u64) -> Value {
        json!({
            "version": 1,
            "type_declarations": [
                {"id":{"id":ty},"long_id":{"generic_id":"Struct","generic_args":[
                    {"UserType":{"id":[3],"debug_name":"T"}},{"Type":{"id":ty+1}}]}},
                {"id":{"id":ty+1},"long_id":{"generic_id":"felt252","generic_args":[]}}
            ],
            "libfunc_declarations": [
                {"id":{"id":lib},"long_id":{"generic_id":"example","generic_args":[
                   {"Type":{"id":ty}},{"Libfunc":{"id":lib}},{"UserFunc":{"id":func}},
                   {"Value":[1,[7]]}]}}
            ],
            "statements": [
                {"Invocation":{"libfunc_id":{"id":lib},"args":[{"id":3}],
                   "branches":[{"target":"Fallthrough","results":[{"id":4}]}]}},
                {"Return":[{"id":4}]}
            ],
            "funcs":[{"id":{"id":func,"debug_name":"main"},
                "signature":{"param_types":[{"id":ty}],"ret_types":[{"id":ty+1}]},
                "params":[{"id":{"id":3},"ty":{"id":ty}}],"entry_point":0}]
        })
    }

    #[test]
    fn numbering_is_per_namespace_and_exact_elsewhere() -> Result<()> {
        let reference = serde_json::to_vec(&fixture(3, 3, 3))?;
        let native = fixture(20, 8, 46);
        require_match(&serde_json::to_vec(&native)?, &reference)?;
        for (path, changed) in [
            ("/funcs/0/entry_point", json!(1)),
            ("/funcs/0/id/debug_name", json!("other")),
            ("/funcs/0/signature/param_types/0/id", json!(21)),
            ("/funcs/0/params/0/id/id", json!(20)),
            ("/type_declarations/0/long_id/generic_args/0/UserType/id/0", json!(20)),
            ("/libfunc_declarations/0/long_id/generic_args/3/Value/1/0", json!(8)),
            ("/statements/0/Invocation/branches/0/target", json!({"Statement":0})),
            ("/statements/1/Return/0/id", json!(20)),
        ] {
            let mut bad = native.clone();
            *bad.pointer_mut(path).context("test fixture")? = changed;
            assert!(require_match(&serde_json::to_vec(&bad)?, &reference).is_err(), "{path}");
        }
        Ok(())
    }

    #[test]
    fn invalid_references_never_match_even_themselves() -> Result<()> {
        for (path, id) in [
            ("/type_declarations/0/id/id", 4),
            ("/statements/0/Invocation/libfunc_id/id", 0),
            ("/funcs/0/params/0/ty/id", 0),
            ("/libfunc_declarations/0/long_id/generic_args/2/UserFunc/id", 0),
        ] {
            let mut doc = fixture(3, 3, 3);
            *doc.pointer_mut(path).context("test fixture")? = json!(id);
            let bytes = serde_json::to_vec(&doc)?;
            assert!(require_match(&bytes, &bytes).is_err(), "{path}");
        }
        Ok(())
    }
}
