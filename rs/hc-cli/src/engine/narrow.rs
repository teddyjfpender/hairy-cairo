//! Specialize the three-product Sierra implementation of u256 overflowing
//! multiplication, only on the explicitly repriced path. Recognition uses the
//! entire typed body, including drops, branch destinations and return order.
//! Neither declaration numbers nor human-readable function names identify it.
//!
//! `narrow.json` encodes rows [binding, inputs, [[target, outputs], ...]].
//! A binding is the first row in the original using that concrete libfunc.
//! A target of zero means fallthrough, other numbers are body-relative row
//! indices. A return has no branches. All variable numbers are function local.
//! The symbol table gives the required generic and argument roles per binding.
//!
//! The target formulas are `Opt.Limbs.{narrowBoth,narrowLeft,narrowRight,square}`.
//! Every retained product is verified, including the shared square cross term.
//! The independent checker must establish both the source shape and each
//! argument precondition on the original program before accepting the suffix.

use std::collections::{BTreeMap, btree_map::Entry};

use anyhow::{Context, Result, ensure};
use hc_sierra::{
    BranchTarget, Function, GenericArg, LibfuncId, LongId, SierraProgram, Statement, TypeId, VarId,
};
use serde_json::{Value, json};

use super::inline::{Costs, Index, Product, extent, fallthrough, valid};
use super::keep::Keep;
use super::widths;

type Binding = BTreeMap<usize, LibfuncId>;
type Row = (usize, Vec<u64>, Vec<(usize, Vec<u64>)>);
type Body = Vec<Row>;

pub(super) struct Templates {
    bindings: BTreeMap<usize, Vec<Value>>,
    original: Body,
    variants: BTreeMap<&'static str, Body>,
}

impl Templates {
    pub(super) fn read() -> Result<Self> {
        let mut data: Value = serde_json::from_str(include_str!("narrow.json"))?;
        let bindings = serde_json::from_value(data["bindings"].take())?;
        let original = serde_json::from_value(data["original"].take())?;
        let mut variants = BTreeMap::new();
        for kind in ["both", "left", "right", "square"] {
            variants.insert(kind, serde_json::from_value(data[kind].take())?);
        }
        Ok(Self { bindings, original, variants })
    }

    pub(super) fn recognize(
        &self,
        p: &SierraProgram,
        index: &Index<'_>,
        callee: usize,
    ) -> Option<Binding> {
        let body = extent(p, callee);
        if body.len() != self.original.len() {
            return None;
        }
        let roles = Roles::new(p, &p.functions[callee])?;
        let mut ops = Binding::new();
        let rows = &p.statements[body.clone()];
        for (&position, spec) in &self.bindings {
            let Statement::Invoke(inv) = rows.get(position)? else { return None };
            if !roles.accepts(index.declarations.get(&inv.libfunc)?, spec) {
                return None;
            }
            ops.insert(position, inv.libfunc);
        }
        self.original
            .iter()
            .zip(rows)
            .all(|(pattern, stmt)| matches_row(pattern, stmt, body.start, &ops))
            .then_some(ops)
    }
}

fn same_vars(vars: &[VarId], expected: &[u64]) -> bool {
    vars.iter().map(|id| id.0).eq(expected.iter().copied())
}

fn matches_row(row: &Row, stmt: &Statement, start: usize, ops: &Binding) -> bool {
    let (slot, args, branches) = row;
    match stmt {
        Statement::Return(vars) => branches.is_empty() && same_vars(vars, args),
        Statement::Invoke(inv) => {
            !branches.is_empty()
                && ops.get(slot) == Some(&inv.libfunc)
                && same_vars(&inv.args, args)
                && inv.branches.len() == branches.len()
                && inv.branches.iter().zip(branches).all(|(branch, (dest, results))| {
                    let target = match branch.target {
                        BranchTarget::Fallthrough => *dest == 0,
                        BranchTarget::Statement(pc) => {
                            *dest > 0 && pc.checked_sub(start) == Some(*dest)
                        }
                    };
                    target && same_vars(&branch.results, results)
                })
        }
    }
}

// The width pass has already required the nominal core u256 and RangeCheck.
// The typed bool_not_impl in the source constrains the boolean and its two
// Unit payloads. Require the result tuple to use that same Tuple user type.
pub(super) struct Roles<'a> {
    defs: BTreeMap<TypeId, &'a LongId>,
    pub(super) rc: TypeId,
    pub(super) limb: TypeId,
    pub(super) wide: TypeId,
    pub(super) unit: TypeId,
    pub(super) boolean: TypeId,
    pub(super) pair: TypeId,
}

impl<'a> Roles<'a> {
    pub(super) fn new(p: &'a SierraProgram, f: &Function) -> Option<Self> {
        use GenericArg::{Type, UserType};

        let [rc, wide, other] = f.param_types.as_slice() else { return None };
        let [returned, pair] = f.ret_types.as_slice() else { return None };
        if rc != returned || wide != other || !f.params.iter().map(|(id, _)| id.0).eq([0, 1, 2]) {
            return None;
        }
        let defs: BTreeMap<_, _> = p.types.iter().map(|d| (d.id, &d.long)).collect();
        let args = |id: &TypeId, name: &str| -> Option<&'a [GenericArg]> {
            let def = *defs.get(id)?;
            (def.generic == name).then_some(def.args.as_slice())
        };
        let [UserType(_), Type(lo), Type(hi)] = args(wide, "Struct")? else { return None };
        let [UserType(tag), Type(word), Type(flag)] = args(pair, "Struct")? else { return None };
        let [UserType(_), Type(no), Type(yes)] = args(flag, "Enum")? else { return None };
        let [UserType(tuple)] = args(no, "Struct")? else { return None };
        if word != wide || lo != hi || no != yes || tag != tuple {
            return None;
        }
        Some(Self { defs, rc: *rc, limb: *lo, wide: *wide, unit: *no, boolean: *flag, pair: *pair })
    }

    fn role(&self, t: TypeId, name: &Value) -> bool {
        match name.as_str() {
            Some("rc") => t == self.rc,
            Some("u128") => t == self.limb,
            Some("u256") => t == self.wide,
            Some("unit") => t == self.unit,
            Some("bool") => t == self.boolean,
            Some("pair") => t == self.pair,
            Some("nz") => self
                .defs
                .get(&t)
                .is_some_and(|d| d.generic == "NonZero" && d.args == [GenericArg::Type(self.limb)]),
            Some("zero") => self.defs.get(&t).is_some_and(|d| {
                d.generic == "Const"
                    && matches!(d.args.as_slice(), [GenericArg::Type(word), GenericArg::Value(n)]
                        if *word == self.limb && u64::try_from(n).ok() == Some(0))
            }),
            _ => false,
        }
    }

    fn accepts(&self, decl: &LongId, spec: &[Value]) -> bool {
        let Some((name, params)) = spec.split_first() else { return false };
        name.as_str() == Some(decl.generic.as_str())
            && params.len() == decl.args.len()
            && decl.args.iter().zip(params).all(|(arg, role)| match arg {
                GenericArg::Type(t) => self.role(*t, role),
                GenericArg::Value(n) => {
                    role.as_u64().is_some_and(|i| u64::try_from(n).ok() == Some(i))
                }
                _ => false,
            })
    }
}

fn select((left, right, same): (bool, bool, bool)) -> Option<&'static str> {
    match (left, right, same) {
        (true, true, _) => Some("both"),
        (true, false, _) => Some("left"),
        (false, true, _) => Some("right"),
        (false, false, true) => Some("square"),
        _ => None,
    }
}

fn id(n: u64) -> Value {
    json!({"id": n, "debug_name": null})
}

fn variables(vars: &[u64]) -> Vec<Value> {
    vars.iter().copied().map(id).collect()
}

fn instantiate(row: &Row, start: usize, ops: &Binding) -> Result<Value> {
    let (slot, args, branches) = row;
    if branches.is_empty() {
        return Ok(json!({"Return": variables(args)}));
    }
    let op = ops.get(slot).context("missing multiplication template binding")?;
    let mut edges = Vec::with_capacity(branches.len());
    for (destination, results) in branches {
        let target = if *destination == 0 {
            json!("Fallthrough")
        } else {
            json!({"Statement": start.checked_add(*destination).context("helper too large")?})
        };
        edges.push(json!({"target": target, "results": variables(results)}));
    }
    Ok(json!({"Invocation":{"libfunc_id":id(op.0), "args":variables(args), "branches":edges}}))
}

#[derive(Clone, Copy)]
struct Helper {
    function: u64,
    call: u64,
}

impl Helper {
    fn append(self, doc: &mut Value, f: &Function, body: &[Row], ops: &Binding) -> Result<()> {
        let statements = doc["statements"].as_array_mut().context("expected statements")?;
        let start = statements.len();
        for row in body {
            statements.push(instantiate(row, start, ops)?);
        }
        let types = |ts: &[TypeId]| ts.iter().map(|t| id(t.0)).collect::<Vec<_>>();
        let params: Vec<_> =
            f.params.iter().map(|(v, t)| json!({"id":id(v.0), "ty":id(t.0)})).collect();
        doc["funcs"].as_array_mut().context("expected functions")?.push(json!({
            "id": id(self.function),
            "signature": {"param_types": types(&f.param_types), "ret_types": types(&f.ret_types)},
            "params": params,
            "entry_point": start,
        }));
        doc["libfunc_declarations"].as_array_mut().context("expected declarations")?.push(json!({
            "id": id(self.call),
            "long_id": {"generic_id":"function_call","generic_args":[{"UserFunc":id(self.function)}]},
        }));
        Ok(())
    }
}

/// Keep every original entry at the same statement index. Only a matched
/// direct call's libfunc ID changes. Append one fresh helper per source
/// function and variant, ordered by first use. Helpers have no entry budget.
pub(super) fn apply(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let facts = widths::analyze(input)?;
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let index = Index::new(&p)?;
    let templates = Templates::read()?;
    let mut last = Helper {
        function: p.functions.iter().map(|f| f.id.0).max().unwrap_or_default(),
        call: p.libfuncs.iter().map(|d| d.id.0).max().unwrap_or_default(),
    };
    let mut recognized = BTreeMap::new();
    let mut helpers = BTreeMap::new();
    let mut sites = Vec::new();
    let mut doc = input.clone();
    for (pc, flags) in facts {
        let Some(kind) = select(flags).filter(|_| keep.allows(pc)) else { continue };
        let Statement::Invoke(inv) = &p.statements[pc] else { continue };
        let Some(&callee) = index.targets.get(&inv.libfunc) else { continue };
        let f = &p.functions[callee];
        if entries.contains_key(&f.entry) || fallthrough(inv).is_none() {
            continue;
        }
        let Some(ops) =
            recognized.entry(callee).or_insert_with(|| templates.recognize(&p, &index, callee))
        else {
            continue;
        };
        let helper = match helpers.entry((callee, kind)) {
            Entry::Occupied(e) => *e.get(),
            Entry::Vacant(e) => {
                last.function = last.function.checked_add(1).context("function ID exhausted")?;
                last.call = last.call.checked_add(1).context("libfunc ID exhausted")?;
                last.append(&mut doc, f, &templates.variants[kind], ops)?;
                *e.insert(last)
            }
        };
        doc["statements"][pc]["Invocation"]["libfunc_id"] = id(helper.call);
        sites.push(json!({"call":pc,"callee":f.id.0,"helper":helper.function,"kind":kind}));
    }

    if !sites.is_empty() {
        let candidate = (doc, entries.clone(), json!({"format":"hc-narrow/v1","sites":sites}));
        match valid(&candidate) {
            Ok(()) => return Ok(candidate),
            Err(err) if std::env::var_os("HC_TRACE_CANDIDATES").is_some() => {
                super::detail(format_args!(
                    "multiplication specialization declined ({} sites): {err}",
                    sites.len()
                ));
            }
            Err(_) => {}
        }
    }
    Ok((input.clone(), entries.clone(), json!({"format":"hc-narrow/v1","sites":[]})))
}
