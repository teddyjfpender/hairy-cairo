//! Which function of a Sierra program holds a statement, and which functions call each other.

use std::collections::{BTreeSet, HashMap, HashSet};

use hc_sierra::json::{GenericArg, Invocation, LongId, SierraProgram, Statement, next_statement};

pub(crate) struct Calls<'a> {
    pub(crate) program: &'a SierraProgram,
    ops: HashMap<hc_sierra::json::LibfuncId, &'a LongId>,
    /// The statements that a run of each function can reach by itself, in the order of the functions.
    pub(crate) bodies: Vec<BTreeSet<usize>>,
    /// The positions of the functions that each function calls.
    callees: Vec<BTreeSet<usize>>,
}

impl<'a> Calls<'a> {
    pub(crate) fn of(program: &'a SierraProgram) -> Self {
        let ops: HashMap<_, _> = program.libfuncs.iter().map(|op| (op.id, &op.long)).collect();
        let position: HashMap<_, _> =
            program.functions.iter().enumerate().map(|(at, function)| (function.id, at)).collect();
        let mut calls = Self { program, ops, bodies: Vec::new(), callees: Vec::new() };
        for function in &program.functions {
            let body = calls.reach(function.entry);
            let args = body.iter().filter_map(|&at| calls.op(at)).flat_map(|op| &op.args);
            let called = args.filter_map(|arg| match arg {
                GenericArg::UserFunc(id) => position.get(id).copied(),
                _ => None,
            });
            let called = called.collect();
            calls.callees.push(called);
            calls.bodies.push(body);
        }
        calls
    }

    /// The statements that can run after this one in the same function, with itself.
    pub(crate) fn reach(&self, from: usize) -> BTreeSet<usize> {
        let (mut seen, mut todo) = (HashSet::new(), vec![from]);
        while let Some(at) = todo.pop() {
            if self.program.statements.get(at).is_none() || !seen.insert(at) {
                continue;
            }
            let branches = self.call(at).into_iter().flat_map(|call| &call.branches);
            todo.extend(branches.map(|branch| next_statement(at, branch.target)));
        }
        seen.into_iter().collect()
    }

    pub(crate) fn call(&self, at: usize) -> Option<&'a Invocation> {
        match self.program.statements.get(at) {
            Some(Statement::Invoke(call)) => Some(call),
            _ => None,
        }
    }

    /// The operation of a statement, with its generic arguments.
    pub(crate) fn op(&self, at: usize) -> Option<&'a LongId> {
        self.ops.get(&self.call(at)?.libfunc).copied()
    }

    /// The positions of the functions that have a statement like this, by themselves or by a call.
    /// `is` gets the position of the function and the statement.
    pub(crate) fn reaching(&self, is: impl Fn(usize, usize) -> bool) -> BTreeSet<usize> {
        let all = 0..self.bodies.len();
        let own: BTreeSet<usize> =
            all.clone().filter(|&f| self.bodies[f].iter().any(|&at| is(f, at))).collect();
        all.filter(|&f| !self.reached(f).is_disjoint(&own)).collect()
    }

    /// The name of the operation of a statement.
    pub(crate) fn operation(&self, statement: &Statement) -> &'a str {
        match statement {
            Statement::Invoke(call) => self.ops.get(&call.libfunc).map_or("?", |op| &op.generic),
            Statement::Return(_) => "return",
        }
    }

    /// The positions of a function and of all functions that it can call, also through others.
    pub(crate) fn reached(&self, function: usize) -> BTreeSet<usize> {
        let (mut found, mut todo) = (BTreeSet::new(), vec![function]);
        while let Some(at) = todo.pop() {
            if let Some(callees) = self.callees.get(at)
                && found.insert(at)
            {
                todo.extend(callees);
            }
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_function_reaches_what_its_callees_reach() {
        let text = "type felt252 = felt252;
             libfunc read = storage_read_syscall; libfunc call_b = function_call<user@b>;
             libfunc call_a = function_call<user@a>;
             call_b() -> (); return();
             read() -> (); call_a() -> (); return();
             read() -> (); return();
             a@0() -> (); b@2() -> (); c@5() -> ();";
        let program = hc_sierra::parse_text(text).expect("a program");
        let calls = Calls::of(&program);
        assert_eq!(calls.bodies[1], BTreeSet::from([2, 3, 4]));
        assert_eq!(calls.reached(0), BTreeSet::from([0, 1]));
        assert_eq!(calls.reached(2), BTreeSet::from([2]));
        assert_eq!(calls.reached(3), BTreeSet::new());
        assert_eq!(calls.operation(&program.statements[2]), "storage_read_syscall");
        assert_eq!(calls.operation(&program.statements[1]), "return");
    }
}
