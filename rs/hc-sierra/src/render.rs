//! Canonical Sierra assembly. The format is specified by cairo-lang-sierra
//! 2.19.6, src/fmt.rs. Block numbers depend on address order, even for loops.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::{
    BranchInfo, BranchTarget, GenericArg, LibfuncId, LongId, SierraProgram, Statement, TypeId,
    VarId,
};

fn labels(p: &SierraProgram) -> BTreeMap<usize, String> {
    let mut locations = BTreeSet::new();
    for statement in &p.statements {
        if let Statement::Invoke(call) = statement {
            for branch in &call.branches {
                if let BranchTarget::Statement(pc) = branch.target {
                    locations.insert(pc);
                }
            }
        }
    }
    let mut labels: BTreeMap<_, _> =
        p.functions.iter().enumerate().map(|(i, f)| (f.entry, format!("F{i}"))).collect();
    locations.extend(labels.keys().copied());
    let mut scope = "NONE".to_owned();
    let mut number = 0_usize;
    for pc in locations {
        if let Some(entry) = labels.get(&pc) {
            scope.clone_from(entry);
            number = 0;
        } else {
            labels.insert(pc, format!("{scope}_B{number}"));
            number += 1;
        }
    }
    labels
}

fn show(name: Option<&String>, id: impl std::fmt::Display) -> String {
    name.cloned().unwrap_or_else(|| format!("[{id}]"))
}

fn list<T>(items: &[T], item: impl Fn(&T) -> String) -> String {
    items.iter().map(item).collect::<Vec<_>>().join(", ")
}

/// Render a complete program, including the final newline.
pub fn render(p: &SierraProgram) -> String {
    let labels = labels(p);
    let ty = |t: &TypeId| show(p.type_names.get(t), t.0);
    let lib = |l: &LibfuncId| show(p.libfunc_names.get(l), l.0);
    let var = |v: &VarId| show(p.var_names.get(v), v.0);
    let long = |l: &LongId| {
        if l.args.is_empty() {
            return l.generic.clone();
        }
        let args = list(&l.args, |a| match a {
            GenericArg::Type(t) => ty(t),
            GenericArg::UserType(u) => format!("ut@{}", show(p.user_type_names.get(u), u)),
            GenericArg::Libfunc(l) => format!("lib@{}", lib(l)),
            GenericArg::UserFunc(f) => format!("user@{}", show(p.function_names.get(f), f.0)),
            GenericArg::Value(n) => n.to_string(),
        });
        format!("{}<{args}>", l.generic)
    };
    let mut out = String::new();
    for d in &p.types {
        let _ = write!(out, "type {} = {}", ty(&d.id), long(&d.long));
        if let Some(info) = d.info {
            let _ = write!(
                out,
                " [storable: {}, drop: {}, dup: {}, zero_sized: {}]",
                info.storable, info.droppable, info.duplicatable, info.zero_sized
            );
        }
        out.push_str(";\n");
    }
    out.push('\n');
    for d in &p.libfuncs {
        let _ = writeln!(out, "libfunc {} = {};", lib(&d.id), long(&d.long));
    }
    out.push('\n');
    for (pc, stmt) in p.statements.iter().enumerate() {
        if let Some(label) = labels.get(&pc) {
            let _ = writeln!(out, "{label}:");
        }
        match stmt {
            Statement::Return(args) => {
                let _ = write!(out, "return({})", list(args, var));
            }
            Statement::Invoke(call) => {
                let _ = write!(out, "{}({})", lib(&call.libfunc), list(&call.args, var));
                if let [BranchInfo { target: BranchTarget::Fallthrough, results }] =
                    &call.branches[..]
                {
                    let _ = write!(out, " -> ({})", list(results, var));
                } else {
                    out.push_str(" { ");
                    for branch in &call.branches {
                        let target = match branch.target {
                            BranchTarget::Fallthrough => "fallthrough",
                            BranchTarget::Statement(pc) => &labels[&pc],
                        };
                        let _ = write!(out, "{target}({}) ", list(&branch.results, var));
                    }
                    out.push('}');
                }
            }
        }
        out.push_str(";\n");
    }
    out.push('\n');
    for f in &p.functions {
        let params = list(&f.params, |(v, t)| format!("{}: {}", var(v), ty(t)));
        let _ = writeln!(
            out,
            "{}@{}({params}) -> ({});",
            show(p.function_names.get(&f.id), f.id.0),
            labels[&f.entry],
            list(&f.ret_types, ty)
        );
    }
    out
}
