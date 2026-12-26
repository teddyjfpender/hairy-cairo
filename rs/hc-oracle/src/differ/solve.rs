//! Values that make an equality test come out the other way.
//!
//! No value that is drawn passes a test such as `caller == owner` or `c * c == 123456789`. A program
//! decides an equality by a jump that asks whether a difference is zero, and the host sees this
//! difference. Here the input is changed at one place after another, by one and by two. If the difference
//! is a polynomial of degree one or two in that place, three runs determine it, and its roots are the
//! values to try. Nothing here is trusted: a root is a proposal for an input, which then runs as any other.

use std::collections::HashMap;

use cairo_lang_casm::instructions::{Instruction, InstructionBody};
use cairo_lang_casm::operand::{CellRef, Register};
use cairo_lang_sierra::program::{Program, Statement};
use cairo_lang_sierra_to_casm::compiler::CairoProgram;
use cairo_vm::Felt252;
use cairo_vm::vm::vm_core::VirtualMachine;

/// The last tests of a run that failed are the ones that stopped it.
const LAST: usize = 4;

/// A jump that asks whether a cell is zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Test {
    statement: usize,
    from_ap: bool,
    offset: i16,
}

/// A difference that a run compared with zero, with the statement.
pub(super) type Seen = (usize, Felt252);

impl Test {
    const NAME: &'static str = "hc: test";

    /// The text of the hint that reads the cell.
    pub(super) fn code(&self) -> String {
        format!("{} {} {} {}", Self::NAME, self.statement, u8::from(self.from_ap), self.offset)
    }

    pub(super) fn parse(code: &str) -> Option<Self> {
        let mut parts = code.strip_prefix(Self::NAME)?.split_whitespace();
        let statement = parts.next()?.parse().ok()?;
        let from_ap = parts.next()? == "1";
        Some(Self { statement, from_ap, offset: parts.next()?.parse().ok()? })
    }

    pub(super) fn read(&self, vm: &VirtualMachine) -> Option<Seen> {
        let base = if self.from_ap { vm.get_ap() } else { vm.get_fp() };
        let cell = (base + i32::from(self.offset)).ok()?;
        Some((self.statement, vm.get_integer(cell).ok()?.into_owned()))
    }
}

/// All tests for equality in a program, by the statement: the first word of the jump and its cell.
pub(super) fn tests(program: &Program, code: &CairoProgram) -> HashMap<usize, Vec<(usize, Test)>> {
    let equal = |name: &str| name.ends_with("_is_zero") || name.ends_with("_eq");
    let ops: HashMap<_, _> = program
        .libfunc_declarations
        .iter()
        .map(|op| (&op.id, equal(op.long_id.generic_id.0.as_str())))
        .collect();
    let mut out = HashMap::new();
    for (statement, place) in code.debug_info.sierra_statement_info.iter().enumerate() {
        let Some(Statement::Invocation(call)) = program.statements.get(statement) else { continue };
        if ops.get(&call.libfunc_id) != Some(&true) {
            continue;
        }
        let mut at = place.start_offset;
        let mut found = Vec::new();
        for Instruction { body, .. } in code.instructions.iter().skip(place.instruction_idx) {
            if at >= place.end_offset {
                break;
            }
            if let InstructionBody::Jnz(jump) = body {
                let CellRef { register, offset } = jump.condition;
                found.push((at, Test { statement, from_ap: register == Register::AP, offset }));
            }
            at += body.op_size();
        }
        out.insert(statement, found);
    }
    out
}

/// The positions of the last tests that found a difference, the last one first. Only one for a statement.
pub(super) fn last(seen: &[Seen]) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    for (at, (statement, value)) in seen.iter().enumerate().rev() {
        if *value != Felt252::ZERO && out.iter().all(|&other| seen[other].0 != *statement) {
            out.push(at);
            if out.len() == LAST {
                break;
            }
        }
    }
    out
}

/// What to add for a zero, if the function has degree one or two and these values for 0, 1 and 2.
pub(super) fn roots([zero, one, two]: [Felt252; 3]) -> Vec<Felt252> {
    let ratio = |top: Felt252, bottom: Felt252| Some(top.field_div(&bottom.try_into().ok()?));
    // Twice the coefficients, so that nothing has to be halved.
    let square = two - one - one + zero;
    let slope = Felt252::from(4) * one - Felt252::from(3) * zero - two;
    if square == Felt252::ZERO {
        return ratio(-(zero + zero), slope).into_iter().collect();
    }
    let Some(root) = (slope * slope - Felt252::from(8) * square * zero).sqrt() else {
        return vec![];
    };
    [root, -root].into_iter().filter_map(|root| ratio(root - slope, square + square)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn three_values_give_the_roots() {
        let felt = Felt252::from;
        let of = |f: &dyn Fn(Felt252) -> Felt252| roots([0, 1, 2].map(|x| f(felt(x))));
        assert_eq!(of(&|x| x - felt(77)), [felt(77)]);
        assert_eq!(of(&|x| felt(3) * x + felt(12)), [-felt(4)]);
        let mut both = of(&|x| (x - felt(5)) * (x + felt(9)));
        both.sort_unstable();
        assert_eq!(both, [felt(5), -felt(9)]);
        // A value that does not depend on the place, and an equation without a root.
        assert!(of(&|_| felt(8)).is_empty());
        let no = (2..50).map(felt).find(|n| n.sqrt().is_none()).expect("a number without a root");
        assert!(of(&|x| x * x - no).is_empty());
    }

    #[test]
    fn the_last_differences_come_first_and_once() {
        let seen = [(4, 1), (9, 5), (9, 7), (2, 0), (4, 3)].map(|(at, v)| (at, Felt252::from(v)));
        assert_eq!(last(&seen), [4, 2]);
        let test = Test { statement: 31, from_ap: true, offset: -2 };
        assert_eq!(Test::parse(&test.code()), Some(test));
        assert_eq!(Test::parse("another hint"), None);
    }
}
