//! Mutation operators: where to edit a genuine triple so that it becomes a forgery.
//!
//! Each operator lists its candidate sites in a deterministic order. Every candidate changes
//! something the checker must notice: CASM edits keep every word decodable (so the forgery is not
//! merely an encoding error, class F-ENCODE) but no longer equal the oracle's instance of the
//! libfunc; certificate edits contradict a fact upstream's own metadata states. Classes and
//! obligation ids are those of docs/spec/09-conformance-and-forgeries.md §9.3 and 04 §4.3.

use hc_casm::{ApUpdate, Opcode, PcUpdate, Register, Res};
use serde_json::{Value, json};

use super::Triple;
use super::edits::Edit;
use super::view::{self, Placed, Statement};

/// Bit of the `assert_eq` opcode flag in an instruction word (flags start at bit 48).
const ASSERT_EQ_BIT: u32 = 48 + 14;
/// Bit of the `ap++` flag.
const AP_ADD1_BIT: u32 = 48 + 11;

/// One candidate forgery.
#[derive(Debug, Clone)]
pub struct Candidate {
    /// What to change.
    pub edits: Vec<Edit>,
    /// What the change means, for a human reading the recipe.
    pub description: String,
}

/// What an operator sees.
#[derive(Debug)]
pub struct Base<'a> {
    /// Corpus case name.
    pub case: &'a str,
    /// The genuine triple.
    pub triple: &'a Triple,
    /// Its decoded instructions.
    pub placed: &'a [Placed],
    /// Its statement layout.
    pub statements: &'a [Statement],
    /// The next corpus case (for binding forgeries).
    pub neighbour: &'a str,
}

/// A mutation operator.
#[derive(Debug, Clone, Copy)]
pub struct Operator {
    /// Stable name, used in recipe file names.
    pub name: &'static str,
    /// Forgery class.
    pub class: &'static str,
    /// The obligation whose check must reject it.
    pub reject: &'static str,
    /// Candidate sites.
    pub candidates: fn(&Base<'_>) -> Vec<Candidate>,
}

/// Every operator, in recipe order.
pub const OPERATORS: [Operator; 13] = [
    Operator {
        name: "drop-hint-assert",
        class: "F-HINT",
        reject: "OBL-GLUE-HINT",
        candidates: drop_hint_assert,
    },
    Operator {
        name: "drop-ap-increment",
        class: "F-AP",
        reject: "OBL-GLUE-INSTANCE",
        candidates: drop_ap_increment,
    },
    Operator {
        name: "function-ap-change",
        class: "F-AP",
        reject: "OBL-GLUE-AP",
        candidates: function_ap_change,
    },
    Operator {
        name: "branch-ap-change",
        class: "F-AP",
        reject: "OBL-GLUE-AP",
        candidates: branch_ap_change,
    },
    Operator {
        name: "retarget-jump",
        class: "F-BRANCH",
        reject: "OBL-GLUE-BRANCH",
        candidates: retarget_jump,
    },
    Operator {
        name: "retarget-branch",
        class: "F-BRANCH",
        reject: "OBL-GLUE-BRANCH",
        candidates: retarget_branch,
    },
    Operator {
        name: "shrink-pc-range",
        class: "F-BRANCH",
        reject: "OBL-GLUE-BRANCH",
        candidates: shrink_pc_range,
    },
    Operator {
        name: "undercharge-branch",
        class: "F-GAS",
        reject: "OBL-GLUE-GAS",
        candidates: undercharge_branch,
    },
    Operator {
        name: "undercharge-function",
        class: "F-GAS",
        reject: "OBL-GLUE-GAS",
        candidates: undercharge_function,
    },
    Operator {
        name: "perturb-gas-constant",
        class: "F-GAS",
        reject: "OBL-GLUE-INSTANCE",
        candidates: perturb_gas_constant,
    },
    Operator {
        name: "swap-operands",
        class: "F-INSTANCE",
        reject: "OBL-GLUE-INSTANCE",
        candidates: swap_operands,
    },
    Operator {
        name: "truncate-body",
        class: "F-INSTANCE",
        reject: "OBL-GLUE-INSTANCE",
        candidates: truncate_body,
    },
    Operator {
        name: "bind-other-programs",
        class: "F-BIND",
        reject: "OBL-GLUE-INSTANCE",
        candidates: bind_other_programs,
    },
];

fn word_edit(p: &Placed, word: u128) -> Option<Edit> {
    let decodes = hc_casm::decode(word).is_ok_and(|i| hc_casm::encode(&i) == word);
    (decodes && word != p.word).then(|| Edit::SetWord {
        pc: p.pc,
        from: p.word.to_string(),
        to: word.to_string(),
    })
}

fn text_at(base: &Base<'_>, pc: usize) -> String {
    base.triple
        .casm
        .instructions
        .iter()
        .find(|i| i.pc == pc)
        .map_or_else(String::new, |i| i.text.lines().last().unwrap_or_default().to_owned())
}

fn statement_of<'a>(base: &'a Base<'_>, pc: usize) -> Option<&'a Statement> {
    base.statements.iter().find(|s| s.start <= pc && pc < s.end)
}

fn in_range<'a>(base: &'a Base<'_>, s: &Statement) -> impl Iterator<Item = &'a Placed> + use<'a> {
    let (start, end) = (s.start, s.end);
    base.placed.iter().filter(move |p| start <= p.pc && p.pc < end)
}

/// F-HINT: turn the first `assert_eq` that reads a hint's output cell into a no-op, so that the
/// prover may choose that cell. Searched along the straight line from the hinted instruction to
/// the end of its statement, tracking `ap` so that `[ap + k]` is followed as `ap` moves.
fn drop_hint_assert(base: &Base<'_>) -> Vec<Candidate> {
    let mut out = Vec::new();
    for (s, statement) in
        base.triple.cert["statements"].as_array().into_iter().flatten().enumerate()
    {
        let Some(layout) = base.statements.get(s) else { continue };
        for hint in statement["hints"].as_array().into_iter().flatten() {
            let Some(hint_pc) = hint["pc"].as_u64().and_then(|p| usize::try_from(p).ok()) else {
                continue;
            };
            for output in hint["outputs"].as_array().into_iter().flatten() {
                let Some((register, offset)) = output.as_str().and_then(view::parse_cell) else {
                    continue;
                };
                if let Some(candidate) = pin_of(base, layout, hint_pc, register, offset, hint) {
                    out.push(candidate);
                }
            }
        }
    }
    out
}

fn pin_of(
    base: &Base<'_>,
    layout: &Statement,
    hint_pc: usize,
    register: Register,
    offset: i16,
    hint: &Value,
) -> Option<Candidate> {
    let mut ap_moved: i128 = 0;
    // Set once a `jnz` branches on the output: from then on the output is justified by the
    // range check on the fallthrough path (e.g. `TestLessThan` followed by `[x] = [[fp - 5]]`).
    let mut branched_at = None;
    for p in in_range(base, layout).filter(|p| p.pc >= hint_pc) {
        let wanted = match register {
            Register::Fp => (Register::Fp, i128::from(offset)),
            Register::Ap => (Register::Ap, i128::from(offset) - ap_moved),
        };
        let reads = p.cells().iter().any(|&(r, o)| (r, i128::from(o)) == wanted);
        let range_check = p.instruction.op1_addr == hc_casm::Op1Addr::Op0;
        if p.instruction.opcode == Opcode::AssertEq
            && (reads || (branched_at.is_some() && range_check))
        {
            let edit = word_edit(p, p.word & !(1 << ASSERT_EQ_BIT))?;
            let role = match branched_at {
                Some(jnz) if !reads => format!(
                    "is the range check that justifies the branch at pc {jnz} on output {}",
                    hint_cell(register, offset)
                ),
                _ => format!("pinned output {}", hint_cell(register, offset)),
            };
            return Some(Candidate {
                edits: vec![edit],
                description: format!(
                    "statement {} ({}): the assertion at pc {} (`{}`) is made a no-op; it {role} \
                     of the {} hint at pc {hint_pc}",
                    layout.index,
                    layout.libfunc,
                    p.pc,
                    text_at(base, p.pc),
                    hint["kind"].as_str().unwrap_or("?"),
                ),
            });
        }
        if p.instruction.pc_update == PcUpdate::Jnz && reads && branched_at.is_none() {
            branched_at = Some(p.pc);
        }
        if p.ends_straight_line() {
            return None;
        }
        ap_moved += p.ap_delta()?;
    }
    None
}

fn hint_cell(register: Register, offset: i16) -> String {
    let r = if register == Register::Ap { "ap" } else { "fp" };
    if offset < 0 { format!("[{r}{offset}]") } else { format!("[{r}+{offset}]") }
}

/// F-AP: drop the `ap++` of an instruction inside a libfunc body.
fn drop_ap_increment(base: &Base<'_>) -> Vec<Candidate> {
    base.placed
        .iter()
        .filter(|p| {
            p.instruction.ap_update == ApUpdate::Add1 && p.instruction.opcode != Opcode::Call
        })
        .filter_map(|p| {
            let edit = word_edit(p, p.word & !(1 << AP_ADD1_BIT))?;
            let s = statement_of(base, p.pc)?;
            Some(Candidate {
                edits: vec![edit],
                description: format!(
                    "statement {} ({}): `ap++` removed from pc {} (`{}`)",
                    s.index,
                    s.libfunc,
                    p.pc,
                    text_at(base, p.pc)
                ),
            })
        })
        .collect()
}

fn known_plus_one(at: &str, value: &Value, what: &str) -> Option<Candidate> {
    let n = value["known"].as_u64()?;
    Some(Candidate {
        edits: vec![Edit::SetCert {
            pointer: format!("{at}/known"),
            from: json!(n),
            to: json!(n + 1),
        }],
        description: format!("{what}: certificate claims ap change {} instead of {n}", n + 1),
    })
}

/// F-AP: a function's claimed ap change is off by one.
fn function_ap_change(base: &Base<'_>) -> Vec<Candidate> {
    base.triple.cert["functions"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
        .filter_map(|(f, function)| {
            let id = function["id"].as_str().unwrap_or("?");
            known_plus_one(
                &format!("/functions/{f}/ap_change"),
                &function["ap_change"],
                &format!("function {id}"),
            )
        })
        .collect()
}

fn branches<'a>(base: &Base<'a>) -> Vec<(usize, usize, &'a Value)> {
    let mut out = Vec::new();
    for (s, statement) in
        base.triple.cert["statements"].as_array().into_iter().flatten().enumerate()
    {
        for (b, branch) in statement["branches"].as_array().into_iter().flatten().enumerate() {
            out.push((s, b, branch));
        }
    }
    out
}

fn libfunc_of<'a>(base: &Base<'a>, s: usize) -> &'a str {
    base.statements.get(s).map_or("?", |l| l.libfunc.as_str())
}

/// F-AP: one branch's claimed ap change is off by one.
fn branch_ap_change(base: &Base<'_>) -> Vec<Candidate> {
    branches(base)
        .into_iter()
        .filter_map(|(s, b, branch)| {
            known_plus_one(
                &format!("/statements/{s}/branches/{b}/ap_change"),
                &branch["ap_change"],
                &format!("statement {s} ({}) branch {b}", libfunc_of(base, s)),
            )
        })
        .collect()
}

/// The start of the first statement after `pc` whose start differs from `avoid`.
fn other_start(base: &Base<'_>, pc: usize, avoid: usize) -> Option<usize> {
    let mut starts: Vec<usize> = base.statements.iter().map(|s| s.start).collect();
    starts.sort_unstable();
    starts.dedup();
    starts
        .iter()
        .copied()
        .find(|&s| s > pc && s != avoid)
        .or_else(|| starts.iter().copied().find(|&s| s != avoid))
}

/// F-BRANCH: a relative jump inside a body lands on another statement.
fn retarget_jump(base: &Base<'_>) -> Vec<Candidate> {
    base.placed
        .iter()
        .filter(|p| p.instruction.opcode != Opcode::Call)
        .filter_map(|p| {
            let target = p.relative_target()?;
            let new_target = other_start(base, target, target)?;
            let offset = i128::try_from(new_target).ok()? - i128::try_from(p.pc).ok()?;
            let s = statement_of(base, p.pc)?;
            Some(Candidate {
                edits: vec![Edit::SetWord {
                    pc: p.pc + 1,
                    from: p.immediate?.to_string(),
                    to: offset.to_string(),
                }],
                description: format!(
                    "statement {} ({}): the jump at pc {} (`{}`) now lands on pc {new_target} \
                     instead of {target}",
                    s.index,
                    s.libfunc,
                    p.pc,
                    text_at(base, p.pc)
                ),
            })
        })
        .collect()
}

/// F-BRANCH: a branch's claimed target is another statement.
fn retarget_branch(base: &Base<'_>) -> Vec<Candidate> {
    branches(base)
        .into_iter()
        .filter_map(|(s, b, branch)| {
            let target = branch["target_pc"].as_u64()?;
            let new_target =
                other_start(base, usize::try_from(target).ok()?, usize::try_from(target).ok()?)?;
            Some(Candidate {
                edits: vec![Edit::SetCert {
                    pointer: format!("/statements/{s}/branches/{b}/target_pc"),
                    from: json!(target),
                    to: json!(new_target),
                }],
                description: format!(
                    "statement {s} ({}) branch {b}: certificate claims target pc {new_target} \
                     instead of {target}",
                    libfunc_of(base, s)
                ),
            })
        })
        .collect()
}

/// F-BRANCH: a statement's claimed range stops before its last instruction, so the range no
/// longer meets its successor (fallthrough adjacency).
fn shrink_pc_range(base: &Base<'_>) -> Vec<Candidate> {
    base.statements
        .iter()
        .filter_map(|s| {
            let last = in_range(base, s).last()?;
            if last.pc == s.start {
                return None;
            }
            Some(Candidate {
                edits: vec![Edit::SetCert {
                    pointer: format!("/statements/{}/pc_range/1", s.index),
                    from: json!(s.end),
                    to: json!(last.pc),
                }],
                description: format!(
                    "statement {} ({}): certificate range ends at {} instead of {}, leaving `{}` \
                     outside every statement",
                    s.index,
                    s.libfunc,
                    last.pc,
                    s.end,
                    text_at(base, last.pc)
                ),
            })
        })
        .collect()
}

fn undercharge(at: &str, costs: &Value, what: &str) -> Vec<Candidate> {
    costs
        .as_object()
        .into_iter()
        .flatten()
        .filter_map(|(token, cost)| {
            let cost = cost.as_i64().filter(|c| *c > 0)?;
            Some(Candidate {
                edits: vec![Edit::SetCert {
                    pointer: format!("{at}/{token}"),
                    from: json!(cost),
                    to: json!(cost - 1),
                }],
                description: format!(
                    "{what}: certificate charges {} {token} instead of {cost}",
                    cost - 1
                ),
            })
        })
        .collect()
}

/// F-GAS: a branch is charged one unit less than upstream's gas metadata.
fn undercharge_branch(base: &Base<'_>) -> Vec<Candidate> {
    branches(base)
        .into_iter()
        .flat_map(|(s, b, branch)| {
            undercharge(
                &format!("/statements/{s}/branches/{b}/gas_cost"),
                &branch["gas_cost"],
                &format!("statement {s} ({}) branch {b}", libfunc_of(base, s)),
            )
        })
        .collect()
}

/// F-GAS: a function's declared cost is one unit less than upstream's.
fn undercharge_function(base: &Base<'_>) -> Vec<Candidate> {
    base.triple.cert["functions"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
        .flat_map(|(f, function)| {
            let id = function["id"].as_str().unwrap_or("?");
            undercharge(&format!("/functions/{f}/gas"), &function["gas"], &format!("function {id}"))
        })
        .collect()
}

/// F-GAS: the gas amount compared or subtracted in a `withdraw_gas` body moves one unit towards
/// zero, so the wallet is charged less than the cost the body was proved against.
fn perturb_gas_constant(base: &Base<'_>) -> Vec<Candidate> {
    let mut out = Vec::new();
    for s in base.statements.iter().filter(|s| s.libfunc.starts_with("withdraw_gas")) {
        for p in in_range(base, s) {
            let arithmetic =
                p.instruction.pc_update == PcUpdate::Regular && p.instruction.res == Res::Add;
            let Some(imm) = p.immediate.filter(|i| arithmetic && *i != 0) else { continue };
            let moved = imm - imm.signum();
            out.push(Candidate {
                edits: vec![Edit::SetWord {
                    pc: p.pc + 1,
                    from: imm.to_string(),
                    to: moved.to_string(),
                }],
                description: format!(
                    "statement {} ({}): gas constant at pc {} (`{}`) changed from {imm} to {moved}",
                    s.index,
                    s.libfunc,
                    p.pc,
                    text_at(base, p.pc)
                ),
            });
            break;
        }
    }
    out
}

/// F-INSTANCE: `a = b + c` becomes `b = a + c` (likewise for `*`), a well-formed instruction
/// that computes something else.
fn swap_operands(base: &Base<'_>) -> Vec<Candidate> {
    base.placed
        .iter()
        .filter(|p| {
            let i = &p.instruction;
            i.opcode == Opcode::AssertEq
                && matches!(i.res, Res::Add | Res::Mul)
                && (i.dst_register, i.off0) != (i.op0_register, i.off1)
        })
        .filter_map(|p| {
            let i = p.instruction;
            let swapped = hc_casm::Instruction {
                off0: i.off1,
                off1: i.off0,
                dst_register: i.op0_register,
                op0_register: i.dst_register,
                ..i
            };
            let edit = word_edit(p, hc_casm::encode(&swapped))?;
            let s = statement_of(base, p.pc)?;
            Some(Candidate {
                edits: vec![edit],
                description: format!(
                    "statement {} ({}): destination and first operand of pc {} (`{}`) swapped",
                    s.index,
                    s.libfunc,
                    p.pc,
                    text_at(base, p.pc)
                ),
            })
        })
        .collect()
}

/// F-INSTANCE: the last instruction of a multi-instruction libfunc body is removed; jumps and
/// the certificate are adjusted so that everything else stays consistent.
fn truncate_body(base: &Base<'_>) -> Vec<Candidate> {
    base.statements
        .iter()
        .filter(|s| s.libfunc != "return")
        .filter_map(|s| {
            let last = in_range(base, s).last()?;
            if last.pc == s.start {
                return None;
            }
            Some(Candidate {
                edits: vec![Edit::RemoveInstruction { pc: last.pc, size: last.size() }],
                description: format!(
                    "statement {} ({}): last instruction of the body (pc {}, `{}`) removed; \
                     jumps and certificate pcs shifted to match",
                    s.index,
                    s.libfunc,
                    last.pc,
                    text_at(base, last.pc)
                ),
            })
        })
        .collect()
}

/// F-BIND: the genuine certificate presented with another case's Sierra and CASM.
fn bind_other_programs(base: &Base<'_>) -> Vec<Candidate> {
    vec![Candidate {
        edits: vec![Edit::SwapPrograms { with: base.neighbour.to_owned() }],
        description: format!(
            "the certificate of {} presented with the Sierra and CASM of {}",
            base.case, base.neighbour
        ),
    }]
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::{Base, OPERATORS};
    use crate::sierra_casm::{Triple, edits, view};

    fn corpus() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance/corpus")
    }

    /// Every operator finds a site on a straight-line and on a looping case, and every site
    /// yields a triple whose CASM still decodes but differs from the genuine one.
    #[test]
    fn every_operator_forges() {
        let corpus = corpus();
        let mut fired = vec![0; OPERATORS.len()];
        for (case, neighbour) in [("u128_math", "u256_math"), ("loop_sum", "match_enum")] {
            let triple = Triple::genuine(&corpus.join(case)).unwrap();
            let placed = view::decode(&triple.casm).unwrap();
            let statements = view::statements(&triple.cert).unwrap();
            let base =
                Base { case, triple: &triple, placed: &placed, statements: &statements, neighbour };
            let genuine = triple.digests().unwrap();
            for (count, operator) in fired.iter_mut().zip(OPERATORS) {
                for candidate in (operator.candidates)(&base) {
                    let mut forged = triple.clone();
                    edits::apply(&mut forged, &candidate.edits, &corpus).unwrap();
                    assert_ne!(forged.digests().unwrap(), genuine, "{}", operator.name);
                    view::decode(&forged.casm).unwrap();
                    *count += 1;
                }
            }
        }
        for (count, operator) in fired.iter().zip(OPERATORS) {
            assert!(*count > 0, "{} found no site", operator.name);
        }
    }

    /// Removing an instruction keeps the certificate's ranges contiguous and the jumps aimed.
    #[test]
    fn truncation_stays_consistent() {
        let corpus = corpus();
        let triple = Triple::genuine(&corpus.join("loop_sum")).unwrap();
        let placed = view::decode(&triple.casm).unwrap();
        let statements = view::statements(&triple.cert).unwrap();
        let base = Base {
            case: "loop_sum",
            triple: &triple,
            placed: &placed,
            statements: &statements,
            neighbour: "match_enum",
        };
        let truncate = OPERATORS.iter().find(|o| o.name == "truncate-body").unwrap();
        for candidate in (truncate.candidates)(&base) {
            let mut forged = triple.clone();
            edits::apply(&mut forged, &candidate.edits, &corpus).unwrap();
            let layout = view::statements(&forged.cert).unwrap();
            assert!(layout.windows(2).all(|w| w[0].end == w[1].start));
            let after = view::decode(&forged.casm).unwrap();
            assert_eq!(after.len() + 1, placed.len());
            let code_end = after.last().map_or(0, |p| p.pc + p.size());
            for target in after.iter().filter_map(view::Placed::relative_target) {
                assert!(
                    target >= code_end || after.iter().any(|p| p.pc == target),
                    "{}: a jump lands inside an instruction at {target}",
                    candidate.description
                );
            }
        }
    }
}
