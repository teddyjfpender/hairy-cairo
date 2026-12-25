//! A fingerprint of all code that an entry point can reach.
//!
//! A finding about code is reviewed for this code. The numbers of variables, functions and declarations in a class
//! change with other parts of it, so they are not in the fingerprint.

use std::collections::HashMap;
use std::fmt::Write;

use hc_core::sha256_hex;
use hc_sierra::{GenericArg, LibfuncId, LongId, Statement, TypeId, VarId, next_statement};

use crate::diff::class::{Class, Key};
use crate::diff::program::Program;

struct Printer<'a> {
    program: &'a Program,
    /// The functions in the order in which the code names them.
    functions: Vec<usize>,
    types: HashMap<TypeId, String>,
    libfuncs: HashMap<LibfuncId, String>,
}

impl Printer<'_> {
    fn function(&mut self, position: usize) -> usize {
        self.functions.iter().position(|one| *one == position).unwrap_or_else(|| {
            self.functions.push(position);
            self.functions.len() - 1
        })
    }

    fn long(&mut self, long: &LongId) -> String {
        let mut out = long.generic.clone();
        for arg in &long.args {
            let _ = match arg {
                GenericArg::Type(id) => write!(out, " type {}", self.of_type(*id)),
                GenericArg::Libfunc(id) => write!(out, " libfunc {}", self.of_libfunc(*id)),
                GenericArg::Value(value) => write!(out, " value {value}"),
                GenericArg::UserType(name) => write!(out, " name {name}"),
                GenericArg::UserFunc(id) => {
                    let position = self.program.position(*id);
                    write!(out, " function {}", self.function(position))
                }
            };
        }
        sha256_hex(out.as_bytes())
    }

    fn of_type(&mut self, id: TypeId) -> String {
        if let Some(known) = self.types.get(&id) {
            return known.clone();
        }
        // A damaged class can have a type that contains itself.
        self.types.insert(id, "itself".into());
        let program = self.program;
        let text = self.long(program.kind(id));
        self.types.insert(id, text.clone());
        text
    }

    fn of_libfunc(&mut self, id: LibfuncId) -> String {
        if let Some(known) = self.libfuncs.get(&id) {
            return known.clone();
        }
        self.libfuncs.insert(id, "itself".into());
        let program = self.program;
        let text = self.long(program.operation(id));
        self.libfuncs.insert(id, text.clone());
        text
    }

    /// The statements that a function reaches, numbered in the order of a walk.
    fn body(&mut self, position: usize, out: &mut String) -> Option<()> {
        let program = self.program;
        let function = program.function(position).ok()?;
        let mut variables: HashMap<VarId, usize> = HashMap::new();
        let mut variable = |id: &VarId| {
            let next = variables.len();
            *variables.entry(*id).or_insert(next)
        };
        let _ = write!(out, "\nfunction");
        for (id, ty) in &function.params {
            let _ = write!(out, " {}: {}", variable(id), self.of_type(*ty));
        }
        for ty in &function.ret_types {
            let _ = write!(out, " -> {}", self.of_type(*ty));
        }
        let mut order = vec![function.entry];
        let mut numbers = HashMap::from([(function.entry, 0)]);
        let mut at = 0;
        while let Some(place) = order.get(at).copied() {
            at += 1;
            match program.sierra.statements.get(place)? {
                Statement::Return(list) => {
                    let _ = write!(out, "\nreturn");
                    for id in list {
                        let _ = write!(out, " {}", variable(id));
                    }
                }
                Statement::Invoke(call) => {
                    let _ = write!(out, "\n{}", self.of_libfunc(call.libfunc));
                    for id in &call.args {
                        let _ = write!(out, " {}", variable(id));
                    }
                    for branch in &call.branches {
                        let to = next_statement(place, branch.target);
                        let number = *numbers.entry(to).or_insert_with(|| {
                            order.push(to);
                            order.len() - 1
                        });
                        let _ = write!(out, " to {number}");
                        for id in &branch.results {
                            let _ = write!(out, " {}", variable(id));
                        }
                    }
                }
            }
        }
        Some(())
    }
}

/// The fingerprint of an entry point. `None` if the class has no such entry point.
pub(crate) fn entry(class: &Class, kind: &str, selector: &str) -> Option<String> {
    let same = |key: &&Key| key.kind == kind && key.selector == selector;
    let first = class.entries[class.entries.keys().find(same)?];
    let mut printer = Printer {
        program: &class.program,
        functions: vec![first],
        types: HashMap::new(),
        libfuncs: HashMap::new(),
    };
    let mut out = String::new();
    let mut at = 0;
    while let Some(position) = printer.functions.get(at).copied() {
        printer.body(position, &mut out)?;
        at += 1;
    }
    Some(sha256_hex(out.as_bytes()))
}
