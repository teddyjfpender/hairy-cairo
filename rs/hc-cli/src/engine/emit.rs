//! Append rows and declarations to a Sierra program. Declarations that exist are reused.

use std::collections::BTreeMap;

use anyhow::{Context, Result};
use num_bigint::{BigInt, Sign};
use serde_json::{Value, json};

pub(super) fn id(n: u64) -> Value {
    json!({"id": n, "debug_name": null})
}

pub(super) fn ty(n: u64) -> Value {
    json!({"Type": id(n)})
}

pub(super) fn number(n: &BigInt) -> Value {
    let (sign, digits) = n.to_u32_digits();
    let sign = match sign {
        Sign::Minus => -1,
        Sign::NoSign => 0,
        Sign::Plus => 1,
    };
    json!({"Value": [sign, digits]})
}

/// An edge of a branch that has no destination yet.
#[must_use]
pub(super) struct Label {
    row: usize,
    edge: usize,
}

/// New rows for a program, and the declarations that they need.
#[derive(Clone)]
pub(super) struct Sheet {
    types: BTreeMap<String, u64>,
    libs: BTreeMap<String, u64>,
    last: [u64; 2],
    added: [Vec<Value>; 2],
    pub(super) rows: Vec<Value>,
}

fn key(generic: &str, args: &[Value]) -> String {
    // Debug names are optional, so they are not part of a key.
    let args: Vec<_> = args
        .iter()
        .map(|arg| match arg.as_object().and_then(|o| o.iter().next()) {
            Some((kind, value)) => format!("{kind}:{}", value.get("id").unwrap_or(value)),
            None => arg.to_string(),
        })
        .collect();
    format!("{generic}<{}>", args.join(","))
}

fn index(list: &Value) -> Result<(BTreeMap<String, u64>, u64)> {
    let mut found = BTreeMap::new();
    let mut most = 0;
    for d in list.as_array().context("missing declarations")? {
        let n = d["id"]["id"].as_u64().context("declaration without an ID")?;
        let generic = d["long_id"]["generic_id"].as_str().context("missing name")?;
        let args = d["long_id"]["generic_args"].as_array().context("missing arguments")?;
        found.entry(key(generic, args)).or_insert(n);
        most = most.max(n);
    }
    Ok((found, most))
}

impl Sheet {
    pub(super) fn new(doc: &Value) -> Result<Self> {
        let (types, last_type) = index(&doc["type_declarations"])?;
        let (libs, last_lib) = index(&doc["libfunc_declarations"])?;
        Ok(Self { types, libs, last: [last_type, last_lib], added: [vec![], vec![]], rows: vec![] })
    }

    /// A type whose values can be stored, copied and dropped.
    pub(super) fn plain(&mut self, generic: &str, args: &[Value]) -> u64 {
        self.declare(
            generic,
            args,
            &json!({"storable": true, "droppable": true,
            "duplicatable": true, "zero_sized": false}),
        )
    }

    /// A struct without members.
    pub(super) fn unit(&mut self, args: &[Value]) -> u64 {
        self.declare(
            "Struct",
            args,
            &json!({"storable": true, "droppable": true,
            "duplicatable": true, "zero_sized": true}),
        )
    }

    /// A builtin. Its values are used once.
    pub(super) fn builtin(&mut self, generic: &str) -> u64 {
        self.declare(
            generic,
            &[],
            &json!({"storable": true, "droppable": false,
            "duplicatable": false, "zero_sized": false}),
        )
    }

    pub(super) fn declare(&mut self, generic: &str, args: &[Value], info: &Value) -> u64 {
        *self.types.entry(key(generic, args)).or_insert_with(|| {
            self.last[0] += 1;
            self.added[0].push(json!({"id": id(self.last[0]), "declared_type_info": info,
                "long_id": {"generic_id": generic, "generic_args": args}}));
            self.last[0]
        })
    }

    /// The type of a local cell that has no value yet.
    pub(super) fn open(&mut self, t: u64) -> u64 {
        self.declare(
            "Uninitialized",
            &[ty(t)],
            &json!({"storable": false, "droppable": true,
            "duplicatable": false, "zero_sized": false}),
        )
    }

    /// The type of a constant. It has no values of its own.
    pub(super) fn constant(&mut self, args: &[Value]) -> u64 {
        self.declare(
            "Const",
            args,
            &json!({"storable": false, "droppable": false,
            "duplicatable": false, "zero_sized": false}),
        )
    }

    pub(super) fn lib(&mut self, generic: &str, args: &[Value]) -> u64 {
        *self.libs.entry(key(generic, args)).or_insert_with(|| {
            self.last[1] += 1;
            self.added[1].push(json!({"id": id(self.last[1]),
                "long_id": {"generic_id": generic, "generic_args": args}}));
            self.last[1]
        })
    }

    pub(super) fn op(&mut self, generic: &str, params: &[Value], args: &[u64], outs: &[u64]) {
        let lib = self.lib(generic, params);
        let list = |vs: &[u64]| vs.iter().copied().map(id).collect::<Vec<_>>();
        self.rows.push(json!({"Invocation": {"libfunc_id": id(lib), "args": list(args),
            "branches": [{"target": "Fallthrough", "results": list(outs)}]}}));
    }

    /// An operation with two branches. The first goes on here.
    pub(super) fn fork(&mut self, generic: &str, args: &[u64], outs: [&[u64]; 2]) -> Label {
        self.op(generic, &[], args, outs[0]);
        let row = self.rows.len() - 1;
        let other: Vec<_> = outs[1].iter().copied().map(id).collect();
        if let Some(edges) = self.rows[row]["Invocation"]["branches"].as_array_mut() {
            edges.push(json!({"target": null, "results": other}));
        }
        self.op("branch_align", &[], &[], &[]);
        Label { row, edge: 1 }
    }

    /// The branch continues here. `start` is the place of the first new row in the program.
    pub(super) fn land(&mut self, label: &Label, start: usize) {
        let here = start + self.rows.len();
        self.rows[label.row]["Invocation"]["branches"][label.edge]["target"] =
            json!({"Statement": here});
        self.op("branch_align", &[], &[], &[]);
    }

    pub(super) fn ret(&mut self, vars: &[u64]) {
        self.rows.push(json!({"Return": vars.iter().copied().map(id).collect::<Vec<_>>()}));
    }

    /// Add the declarations to the program. The rows belong to the caller.
    pub(super) fn finish(self, doc: &mut Value) -> Result<Vec<Value>> {
        for (table, added) in ["type_declarations", "libfunc_declarations"].iter().zip(self.added) {
            doc[table].as_array_mut().context("missing declarations")?.extend(added);
        }
        Ok(self.rows)
    }
}
