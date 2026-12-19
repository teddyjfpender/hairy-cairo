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
use super::paired;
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
    /// The statement the change lies in, or `None` when it concerns the whole program (function
    /// entries, the binding of the certificate to its programs).
    pub statement: Option<usize>,
}

/// What an operator sees.
#[derive(Debug)]
pub struct Base<'a> {
    /// Corpus case name.
    pub case: &'a str,
    /// The genuine triple.
    pub triple: &'a Triple,
    /// Upstream's record of the lowering (layout, hint outputs); never part of the triple.
    pub facts: &'a Value,
    /// Its decoded instructions.
    pub placed: &'a [Placed],
    /// Its statement layout.
    pub statements: &'a [Statement],
    /// The next corpus case (for binding forgeries).
    pub neighbour: &'a str,
}

impl Base<'_> {
    /// Whether the certificate claims the site of `candidate` (a claimed forgery must be
    /// rejected; an unclaimed one lies outside what a partial certificate asserts).
    pub fn claims(&self, candidate: &Candidate) -> bool {
        candidate.statement.is_none_or(|s| self.statements.get(s).is_some_and(Statement::claimed))
    }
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

/// Every operator, in recipe order. The v1 certificate carries no branch targets and no gas, so
/// there is no certificate field to forge for those (targets are re-derived; gas is open,
/// OBL-GLUE-GAS): F-BRANCH and F-GAS forgeries edit the CASM.
pub const OPERATORS: [Operator; 18] = [
    Operator {
        name: "drop-hint-assert",
        class: "F-HINT",
        reject: "OBL-GLUE-HINT",
        candidates: drop_hint_assert,
    },
    Operator {
        name: "cite-wrong-lemma",
        class: "F-HINT",
        reject: "OBL-GLUE-HINT",
        candidates: cite_wrong_lemma,
    },
    Operator {
        name: "swap-hint-kind",
        class: "F-HINT",
        reject: "OBL-GLUE-HINT",
        candidates: swap_hint_kind,
    },
    Operator {
        name: "drop-ap-increment",
        class: "F-AP",
        reject: "OBL-GLUE-INSTANCE",
        candidates: drop_ap_increment,
    },
    Operator {
        name: "call-ap-change",
        class: "F-AP",
        reject: "OBL-GLUE-AP",
        candidates: call_ap_change,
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
        name: "shrink-pc-range",
        class: "F-BRANCH",
        reject: "OBL-GLUE-BRANCH",
        candidates: shrink_pc_range,
    },
    Operator {
        name: "perturb-refs-out",
        class: "F-REFS",
        reject: "OBL-GLUE-REFS",
        candidates: perturb_refs_out,
    },
    Operator {
        name: "perturb-params",
        class: "F-ENTRY",
        reject: "OBL-GLUE-ENTRY",
        candidates: perturb_params,
    },
    Operator {
        name: "resplit-params",
        class: "F-ENTRY",
        reject: "OBL-GLUE-ENTRY",
        candidates: resplit_params,
    },
    Operator {
        name: "resplit-call-results",
        class: "F-STACK",
        reject: "OBL-GLUE-STACK",
        candidates: resplit_call_results,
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
        name: "code-prefix",
        class: "F-INSTANCE",
        reject: "OBL-GLUE-INSTANCE",
        candidates: paired::code_prefix,
    },
    Operator {
        name: "paired-call-ap-change",
        class: "F-AP",
        reject: "OBL-GLUE-AP",
        candidates: paired::paired_call_ap_change,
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

fn libfunc_of<'a>(base: &Base<'a>, s: usize) -> &'a str {
    base.statements.get(s).map_or("?", |l| l.libfunc.as_str())
}

/// The certificate's statements.
fn cert_statements<'a>(base: &Base<'a>) -> impl Iterator<Item = (usize, &'a Value)> + use<'a> {
    base.triple.cert["statements"].as_array().into_iter().flatten().enumerate()
}

/// F-HINT: turn the first `assert_eq` that reads a hint's output cell into a no-op, so that the
/// prover may choose that cell. Searched along the straight line from the hinted instruction to
/// the end of its statement, tracking `ap` so that `[ap + k]` is followed as `ap` moves.
fn drop_hint_assert(base: &Base<'_>) -> Vec<Candidate> {
    let mut out = Vec::new();
    for (s, statement) in base.facts["statements"].as_array().into_iter().flatten().enumerate() {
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
                statement: Some(layout.index),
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

/// F-HINT: a hint cites the soundness lemma of another implementation.
fn cite_wrong_lemma(base: &Base<'_>) -> Vec<Candidate> {
    let mut lemmas: Vec<&str> = cert_statements(base)
        .flat_map(|(_, st)| st["hints"].as_array().into_iter().flatten())
        .filter_map(|h| h["constrained_by"]["lemma"].as_str())
        .collect();
    lemmas.sort_unstable();
    lemmas.dedup();
    let mut out = Vec::new();
    for (s, statement) in cert_statements(base) {
        for (k, hint) in statement["hints"].as_array().into_iter().flatten().enumerate() {
            let Some(lemma) = hint["constrained_by"]["lemma"].as_str() else { continue };
            let other = lemmas
                .iter()
                .find(|l| **l != lemma)
                .copied()
                .unwrap_or("HairyCairoSpec.Refine.felt252BinOpImpl_sound");
            if other == lemma {
                continue;
            }
            out.push(Candidate {
                edits: vec![Edit::SetCert {
                    pointer: format!("/statements/{s}/hints/{k}/constrained_by/lemma"),
                    from: json!(lemma),
                    to: json!(other),
                }],
                description: format!(
                    "statement {s} ({}): the hint at pc {} cites `{other}` instead of `{lemma}`",
                    libfunc_of(base, s),
                    hint["pc"]
                ),
                statement: Some(s),
            });
        }
    }
    out
}

/// A hint with effects beyond memory: what a hint swapped in for a pure one looks like.
const SYSCALL_HINT: &str =
    "Starknet(SystemCall { system: Deref(CellRef { register: FP, offset: -3 }) })";

/// F-HINT: a hint keeps its place but changes kind (to a Starknet system call), so a checker
/// that compares only hint positions accepts code whose hints no longer match the proof's.
fn swap_hint_kind(base: &Base<'_>) -> Vec<Candidate> {
    base.triple
        .casm
        .instructions
        .iter()
        .filter_map(|i| {
            let hint = i.hints.first().filter(|h| *h != SYSCALL_HINT)?;
            let s = statement_of(base, i.pc)?;
            Some(Candidate {
                edits: vec![Edit::SetHint {
                    pc: i.pc,
                    index: 0,
                    from: hint.clone(),
                    to: SYSCALL_HINT.into(),
                }],
                description: format!(
                    "statement {} ({}): the hint at pc {} becomes a system call",
                    s.index, s.libfunc, i.pc
                ),
                statement: Some(s.index),
            })
        })
        .collect()
}

/// Moves the first cell of reference `j + 1` to the end of reference `j`: the cells stay
/// contiguous, only the split between two neighbouring values changes. `None` if `j + 1` has no
/// cell.
fn resplit(refs: &Value, j: usize) -> Option<Value> {
    let mut refs = refs.as_array()?.clone();
    let cell = refs.get_mut(j + 1)?.as_array_mut()?;
    if cell.is_empty() {
        return None;
    }
    let moved = cell.remove(0);
    refs.get_mut(j)?.as_array_mut()?.push(moved);
    Some(Value::Array(refs))
}

/// The first neighbouring pair of a reference list that can be re-split, and the new list.
fn first_resplit(refs: &Value) -> Option<(usize, Value)> {
    let n = refs.as_array()?.len();
    (0..n.saturating_sub(1)).find_map(|j| resplit(refs, j).map(|r| (j, r)))
}

/// F-ENTRY: a function's parameter cells are split differently between two neighbouring
/// parameters (the class of review finding M1-1).
fn resplit_params(base: &Base<'_>) -> Vec<Candidate> {
    let functions = base.triple.cert["functions"].as_array().into_iter().flatten();
    functions
        .enumerate()
        .filter_map(|(f, function)| {
            let params = &function["params"];
            let (j, to) = first_resplit(params)?;
            Some(Candidate {
                edits: vec![Edit::SetCert {
                    pointer: format!("/functions/{f}/params"),
                    from: params.clone(),
                    to,
                }],
                description: format!(
                    "function {f}: the first cell of parameter {} is claimed as the last of                      parameter {j}",
                    j + 1
                ),
                statement: None,
            })
        })
        .collect()
}

/// F-STACK: the results of a `function_call` are split differently between two neighbouring
/// results (the class of review finding M1-2).
fn resplit_call_results(base: &Base<'_>) -> Vec<Candidate> {
    cert_statements(base)
        .filter(|(_, st)| st["impl"] == "function_call")
        .filter_map(|(s, st)| {
            let refs = &st["branches"][0]["refs_out"];
            let (j, to) = first_resplit(refs)?;
            Some(Candidate {
                edits: vec![Edit::SetCert {
                    pointer: format!("/statements/{s}/branches/0/refs_out"),
                    from: refs.clone(),
                    to,
                }],
                description: format!(
                    "statement {s} (function_call): the first cell of result {} is claimed as                      the last of result {j}",
                    j + 1
                ),
                statement: Some(s),
            })
        })
        .collect()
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
                statement: Some(s.index),
            })
        })
        .collect()
}

/// Every branch whose claimed ap change is known: (statement, branch, ap change).
fn known_branches(base: &Base<'_>) -> Vec<(usize, usize, u64)> {
    let mut out = Vec::new();
    for (s, statement) in cert_statements(base) {
        for (b, branch) in statement["branches"].as_array().into_iter().flatten().enumerate() {
            if let Some(n) = branch["ap_change"].as_u64() {
                out.push((s, b, n));
            }
        }
    }
    out
}

fn ap_plus_one(base: &Base<'_>, s: usize, b: usize, n: u64) -> Candidate {
    Candidate {
        edits: vec![Edit::SetCert {
            pointer: format!("/statements/{s}/branches/{b}/ap_change"),
            from: json!(n),
            to: json!(n + 1),
        }],
        description: format!(
            "statement {s} ({}) branch {b}: certificate claims ap change {} instead of {n}",
            libfunc_of(base, s),
            n + 1
        ),
        statement: Some(s),
    }
}

/// F-AP: the ap change claimed for a function call (the callee's, taken from the certificate)
/// is off by one.
fn call_ap_change(base: &Base<'_>) -> Vec<Candidate> {
    known_branches(base)
        .into_iter()
        .filter(|(s, _, _)| base.triple.cert["statements"][s]["impl"] == "function_call")
        .map(|(s, b, n)| ap_plus_one(base, s, b, n))
        .collect()
}

/// F-AP: one libfunc branch's claimed ap change is off by one.
fn branch_ap_change(base: &Base<'_>) -> Vec<Candidate> {
    known_branches(base)
        .into_iter()
        .filter(|(s, _, _)| base.triple.cert["statements"][s]["impl"] != "function_call")
        .map(|(s, b, n)| ap_plus_one(base, s, b, n))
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
                statement: Some(s.index),
            })
        })
        .collect()
}

/// F-BRANCH: the certificate starts a statement at its predecessor's last instruction, so the
/// predecessor's code no longer fills its range (fallthrough adjacency).
fn shrink_pc_range(base: &Base<'_>) -> Vec<Candidate> {
    base.statements
        .iter()
        .filter(|s| s.index + 1 < base.statements.len())
        .filter_map(|s| {
            let last = in_range(base, s).last()?;
            if last.pc == s.start {
                return None;
            }
            let next = s.index + 1;
            Some(Candidate {
                edits: vec![Edit::SetCert {
                    pointer: format!("/statements/{next}/pc"),
                    from: json!(s.end),
                    to: json!(last.pc),
                }],
                description: format!(
                    "statement {} ({}): certificate starts statement {next} at {} instead of {}, \
                     inside `{}`",
                    s.index,
                    s.libfunc,
                    last.pc,
                    s.end,
                    text_at(base, last.pc)
                ),
                statement: Some(s.index),
            })
        })
        .collect()
}

/// F-REFS: one output reference of a branch names the next cell.
fn perturb_refs_out(base: &Base<'_>) -> Vec<Candidate> {
    let mut out = Vec::new();
    for (s, statement) in cert_statements(base) {
        for (b, branch) in statement["branches"].as_array().into_iter().flatten().enumerate() {
            for (r, cells) in branch["refs_out"].as_array().into_iter().flatten().enumerate() {
                for (c, cell) in cells.as_array().into_iter().flatten().enumerate() {
                    let Some(off) = cell["deref"]["off"].as_i64() else { continue };
                    out.push(Candidate {
                        edits: vec![Edit::SetCert {
                            pointer: format!(
                                "/statements/{s}/branches/{b}/refs_out/{r}/{c}/deref/off"
                            ),
                            from: json!(off),
                            to: json!(off + 1),
                        }],
                        description: format!(
                            "statement {s} ({}) branch {b}: result {r} cell {c} claimed at \
                             offset {} instead of {off}",
                            libfunc_of(base, s),
                            off + 1
                        ),
                        statement: Some(s),
                    });
                }
            }
        }
    }
    out
}

/// F-ENTRY: a function's first parameter cell is claimed one cell later.
fn perturb_params(base: &Base<'_>) -> Vec<Candidate> {
    let functions = base.triple.cert["functions"].as_array().into_iter().flatten();
    functions
        .enumerate()
        .filter_map(|(f, function)| {
            let off = function["params"][0][0]["deref"]["off"].as_i64()?;
            Some(Candidate {
                edits: vec![Edit::SetCert {
                    pointer: format!("/functions/{f}/params/0/0/deref/off"),
                    from: json!(off),
                    to: json!(off + 1),
                }],
                description: format!(
                    "function {f}: first parameter claimed at [fp{:+}] instead of [fp{off:+}]",
                    off + 1
                ),
                statement: None,
            })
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
                statement: Some(s.index),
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
                statement: Some(s.index),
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
                statement: Some(s.index),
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
        statement: None,
    }]
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::{Base, OPERATORS};
    use crate::sierra_casm::{Triple, edits, view};

    fn corpus() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|dir| dir.ends_with("rs"))
            .expect("workspace under rs")
            .join("../conformance/corpus")
    }

    /// Every operator finds a site on a straight-line and on a looping case, and every site
    /// yields a triple whose CASM still decodes but differs from the genuine one.
    #[test]
    fn every_operator_forges() {
        let corpus = corpus();
        let mut fired = vec![0; OPERATORS.len()];
        for (case, neighbour) in [("u128_math", "u256_math"), ("loop_sum", "match_enum")] {
            let triple = Triple::genuine(&corpus.join(case)).unwrap();
            let facts = Triple::facts(&corpus.join(case)).unwrap();
            let placed = view::decode(&triple.casm).unwrap();
            let statements = view::statements(&facts, &triple.cert).unwrap();
            let base = Base {
                case,
                triple: &triple,
                facts: &facts,
                placed: &placed,
                statements: &statements,
                neighbour,
            };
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

    /// Removing an instruction keeps the certificate's statement pcs ordered and the jumps aimed.
    #[test]
    fn truncation_stays_consistent() {
        let corpus = corpus();
        let triple = Triple::genuine(&corpus.join("loop_sum")).unwrap();
        let facts = Triple::facts(&corpus.join("loop_sum")).unwrap();
        let placed = view::decode(&triple.casm).unwrap();
        let statements = view::statements(&facts, &triple.cert).unwrap();
        let base = Base {
            case: "loop_sum",
            triple: &triple,
            facts: &facts,
            placed: &placed,
            statements: &statements,
            neighbour: "match_enum",
        };
        let truncate = OPERATORS.iter().find(|o| o.name == "truncate-body").unwrap();
        for candidate in (truncate.candidates)(&base) {
            let mut forged = triple.clone();
            edits::apply(&mut forged, &candidate.edits, &corpus).unwrap();
            let pcs: Vec<u64> = forged.cert["statements"]
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["pc"].as_u64().unwrap())
                .collect();
            assert!(pcs.windows(2).all(|w| w[0] <= w[1]));
            let after = view::decode(&forged.casm).unwrap();
            assert_eq!(after.len() + 1, placed.len());
            let code_end = after.last().map_or(0, |p| p.pc + p.size());
            let removed = match candidate.edits.as_slice() {
                [edits::Edit::RemoveInstruction { size, .. }] => *size as u64,
                _ => panic!("truncate-body makes one removal"),
            };
            assert_eq!(
                forged.cert["code_size"].as_u64().unwrap() + removed,
                triple.cert["code_size"].as_u64().unwrap()
            );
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
