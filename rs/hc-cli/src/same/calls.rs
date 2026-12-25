//! The code that each function of a Sierra program can reach, and who calls whom.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use hc_sierra::json::{
    GenericArg, Invocation, LibfuncId, LongId, SierraProgram, Statement, next_statement,
};

pub(super) struct Calls<'a> {
    pub(super) program: &'a SierraProgram,
    ops: HashMap<LibfuncId, &'a LongId>,
    /// The statements of each function, without those of the functions that it calls.
    bodies: Vec<Vec<usize>>,
    /// Functions that call this one.
    callers: BTreeMap<usize, Vec<usize>>,
}

impl<'a> Calls<'a> {
    pub(super) fn of(program: &'a SierraProgram) -> Self {
        let position: HashMap<_, _> =
            program.functions.iter().enumerate().map(|(at, function)| (function.id, at)).collect();
        let ops = program.libfuncs.iter().map(|op| (op.id, &op.long)).collect();
        let mut calls = Self { program, ops, bodies: Vec::new(), callers: BTreeMap::new() };
        for (function, body) in program.functions.iter().enumerate() {
            let body = calls.reach(body.entry);
            let ops: Vec<&LongId> = body.iter().filter_map(|&at| calls.op(at)).collect();
            for op in ops {
                for arg in &op.args {
                    if let GenericArg::UserFunc(id) = arg
                        && let Some(callee) = position.get(id)
                    {
                        calls.callers.entry(*callee).or_default().push(function);
                    }
                }
            }
            calls.bodies.push(body);
        }
        calls
    }

    /// The operations that can run after this statement in the same function, with itself.
    pub(super) fn reach(&self, from: usize) -> Vec<usize> {
        let (mut seen, mut todo) = (HashSet::new(), vec![from]);
        let mut out = Vec::new();
        while let Some(at) = todo.pop() {
            let Some(statement) = self.program.statements.get(at) else { continue };
            if !seen.insert(at) {
                continue;
            }
            out.push(at);
            if let Statement::Invoke(call) = statement {
                todo.extend(call.branches.iter().map(|branch| next_statement(at, branch.target)));
            }
        }
        out
    }

    pub(super) fn call(&self, at: usize) -> Option<&'a Invocation> {
        match self.program.statements.get(at) {
            Some(Statement::Invoke(call)) => Some(call),
            _ => None,
        }
    }

    pub(super) fn op(&self, at: usize) -> Option<&'a LongId> {
        self.ops.get(&self.call(at)?.libfunc).copied()
    }

    /// The positions of the functions that have a statement like this, by themselves or by a call.
    pub(super) fn reaching(&self, is: impl Fn(usize, usize) -> bool) -> BTreeSet<usize> {
        let own = |function: &usize| self.bodies[*function].iter().any(|&at| is(*function, at));
        let mut found: BTreeSet<usize> = (0..self.bodies.len()).filter(own).collect();
        let mut todo: Vec<usize> = found.iter().copied().collect();
        while let Some(callee) = todo.pop() {
            for caller in self.callers.get(&callee).into_iter().flatten() {
                if found.insert(*caller) {
                    todo.push(*caller);
                }
            }
        }
        found
    }
}
