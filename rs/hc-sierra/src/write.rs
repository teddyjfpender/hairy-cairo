//! Writes a program as version-1 Sierra JSON, without debug names.

use serde_json::{Value, json};

use crate::{BranchTarget, GenericArg, LongId, SierraProgram, Statement, TypeId, VarId};

fn argument(arg: &GenericArg) -> Value {
    match arg {
        GenericArg::Type(t) => json!({"Type": {"id": t.0}}),
        GenericArg::Value(v) => {
            let (sign, digits) = v.to_u32_digits();
            let sign = match sign {
                num_bigint::Sign::Minus => -1,
                num_bigint::Sign::NoSign => 0,
                num_bigint::Sign::Plus => 1,
            };
            json!({"Value": [sign, digits]})
        }
        GenericArg::UserType(u) => json!({"UserType": {"id": u.to_u32_digits()}}),
        GenericArg::UserFunc(f) => json!({"UserFunc": {"id": f.0}}),
        GenericArg::Libfunc(l) => json!({"Libfunc": {"id": l.0}}),
    }
}

fn long(long: &LongId) -> Value {
    let args: Vec<_> = long.args.iter().map(argument).collect();
    json!({"generic_id": long.generic, "generic_args": args})
}

fn types(ts: &[TypeId]) -> Value {
    ts.iter().map(|t| json!({"id": t.0})).collect()
}

fn variables(vs: &[VarId]) -> Value {
    vs.iter().map(|v| json!({"id": v.0})).collect()
}

fn statement(s: &Statement) -> Value {
    match s {
        Statement::Return(vs) => json!({"Return": variables(vs)}),
        Statement::Invoke(call) => {
            let branch = |b: &crate::BranchInfo| {
                let target = match b.target {
                    BranchTarget::Fallthrough => json!("Fallthrough"),
                    BranchTarget::Statement(n) => json!({"Statement": n}),
                };
                json!({"target": target, "results": variables(&b.results)})
            };
            json!({"Invocation": {
                "libfunc_id": {"id": call.libfunc.0},
                "args": variables(&call.args),
                "branches": call.branches.iter().map(branch).collect::<Vec<_>>(),
            }})
        }
    }
}

/// The program as JSON that upstream and both backends read.
pub fn to_json(p: &SierraProgram) -> String {
    let type_declarations: Vec<_> = p
        .types
        .iter()
        .map(|d| {
            let info = d.info.map(|i| {
                json!({"storable": i.storable, "droppable": i.droppable,
                       "duplicatable": i.duplicatable, "zero_sized": i.zero_sized})
            });
            json!({"id": {"id": d.id.0}, "long_id": long(&d.long), "declared_type_info": info})
        })
        .collect();
    let libfuncs: Vec<_> = p
        .libfuncs
        .iter()
        .map(|d| json!({"id": {"id": d.id.0}, "long_id": long(&d.long)}))
        .collect();
    let functions: Vec<_> = p
        .functions
        .iter()
        .map(|f| {
            let params = f.params.iter();
            json!({"id": {"id": f.id.0}, "entry_point": f.entry,
                   "signature": {"param_types": types(&f.param_types),
                                 "ret_types": types(&f.ret_types)},
                   "params": params.map(|(v, t)| json!({"id": {"id": v.0}, "ty": {"id": t.0}}))
                       .collect::<Vec<_>>()})
        })
        .collect();
    json!({"version": 1, "type_declarations": type_declarations,
           "libfunc_declarations": libfuncs,
           "statements": p.statements.iter().map(statement).collect::<Vec<_>>(),
           "funcs": functions})
    .to_string()
}
