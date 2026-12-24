//! What an entry point can reach in its program: statements, and the constants in them.

use std::collections::{BTreeSet, HashMap, HashSet};

use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::{GenericArg, Program, Statement, StatementIdx};
use cairo_vm::Felt252;
use num_bigint::BigInt;

/// Beginnings of the names of operations that never fail in a search: the gas is always enough, and
/// the runner always does these system calls. A branch for their failure says nothing about the inputs.
const STEADY: [&str; 6] = [
    "withdraw_gas",
    "storage_read_syscall",
    "storage_write_syscall",
    "emit_event_syscall",
    "send_message_to_l1_syscall",
    "get_execution_info",
];

/// The part of a program that one function can reach.
#[derive(Debug, Default)]
pub(super) struct Reach {
    /// Positions of the statements with machine code. The others leave no trace.
    pub(super) statements: BTreeSet<usize>,
    /// Statements with several branches, and the first statement with machine code on each of them.
    pub(super) branches: Vec<(usize, Vec<usize>)>,
    /// Constants of the operations and of their types.
    pub(super) constants: BTreeSet<Felt252>,
    /// Whether it can write into the storage.
    pub(super) writes: bool,
}

impl Reach {
    /// Follows all branches and calls from the function at this position. `code` says for each
    /// statement whether it has machine code.
    pub(super) fn of(program: &Program, function: usize, code: &[bool]) -> Self {
        let ops: HashMap<_, _> =
            program.libfunc_declarations.iter().map(|d| (&d.id, &d.long_id)).collect();
        let has_code = |at: usize| code.get(at) == Some(&true);
        // Follows a branch to its first statement with machine code.
        let first = |mut at: StatementIdx| {
            while !has_code(at.0)
                && let Some(Statement::Invocation(call)) = program.get_statement(at)
                && let [only] = &call.branches[..]
            {
                at = at.next(only.target);
            }
            at.0
        };
        let mut reach = Self::default();
        let mut todo = vec![program.funcs[function].entry_point];
        let (mut seen, mut types) = (HashSet::new(), HashSet::new());
        while let Some(at) = todo.pop() {
            if !seen.insert(at) {
                continue;
            }
            let Some(Statement::Invocation(call)) = program.get_statement(at) else { continue };
            todo.extend(call.branches.iter().map(|branch| at.next(branch.target)));
            let Some(op) = ops.get(&call.libfunc_id) else { continue };
            reach.writes |= op.generic_id.0 == "storage_write_syscall";
            let steady = STEADY.iter().any(|name| op.generic_id.0.starts_with(name));
            if call.branches.len() > 1 && !steady {
                let ways = call.branches.iter().map(|branch| first(at.next(branch.target)));
                reach.branches.push((at.0, ways.filter(|at| has_code(*at)).collect()));
            }
            for arg in &op.generic_args {
                if let GenericArg::UserFunc(id) = arg {
                    todo.extend(program.funcs.iter().find(|f| f.id == *id).map(|f| f.entry_point));
                }
                reach.collect(program, arg, &mut types);
            }
        }
        reach.statements = seen.into_iter().map(|at| at.0).filter(|at| has_code(*at)).collect();
        reach.branches.sort_unstable();
        reach
    }

    fn collect(&mut self, program: &Program, arg: &GenericArg, seen: &mut HashSet<ConcreteTypeId>) {
        match arg {
            GenericArg::Value(n) => {
                self.constants.insert(Felt252::from(n));
                // The compiler can write a comparison with a number as the addition of its negative.
                if *n < BigInt::ZERO {
                    self.constants.insert(Felt252::from(-n));
                }
            }
            GenericArg::Type(id) if seen.insert(id.clone()) => {
                let declared = program.type_declarations.iter().find(|d| d.id == *id);
                for arg in declared.iter().flat_map(|d| &d.long_id.generic_args) {
                    self.collect(program, arg, seen);
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn follows_calls_and_types_and_nothing_else() {
        let text = "type felt252 = felt252; type A = Const<felt252, 7>; type B = Const<felt252, 9>;
             type C = Const<felt252, -11>;
             libfunc a = const_as_immediate<A>; libfunc b = const_as_immediate<B>;
             libfunc c = const_as_immediate<C>; libfunc call = function_call<user@g>;
             a() -> ([0]); call() -> ([1]); return([0]);
             c() -> ([0]); return([0]);
             b() -> ([0]); return([0]);
             f@0() -> (felt252); g@3() -> (felt252); h@5() -> (felt252);";
        let program = cairo_lang_sierra::ProgramParser::new().parse(text).expect("a program");
        let code = [true, true, false, true, true, true, true];
        let reach = Reach::of(&program, 0, &code);
        assert_eq!(reach.statements, BTreeSet::from([0, 1, 3, 4]));
        assert_eq!(reach.branches, []);
        let expected = [7, 11, -11].map(Felt252::from);
        assert_eq!(reach.constants, BTreeSet::from(expected));
        assert_eq!(Reach::of(&program, 2, &code).constants, BTreeSet::from([Felt252::from(9)]));
    }

    #[test]
    fn a_branch_leads_to_the_next_machine_code() {
        let text = "type felt252 = felt252; type NZ = NonZero<felt252>;
             libfunc is_zero = felt252_is_zero; libfunc align = branch_align;
             libfunc nop = nop; libfunc drop = drop<NZ>; libfunc read = storage_read_syscall;
             is_zero([0]) { fallthrough() 4([1]) };
             align() -> (); nop() -> (); return();
             align() -> (); drop([1]) -> (); read() { fallthrough() 7() }; return();
             f@0([0]: felt252) -> ();";
        let program = cairo_lang_sierra::ProgramParser::new().parse(text).expect("a program");
        let code = [true, false, false, true, false, false, true, true];
        let reach = Reach::of(&program, 0, &code);
        assert_eq!(reach.branches, [(0, vec![3, 6])]);
        assert!(!reach.writes);
    }
}
