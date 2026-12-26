//! A builder for straight-line and branching CASM with symbolic variables, labels, automatic
//! `ap++` and per-branch final states. It behaves as upstream `CasmBuilder`
//! (`cairo-lang-casm-2.22.0/src/builder.rs`, cited, not copied): byte equality with upstream
//! depends on matching it exactly, including when an instruction gets `ap++` and how branch
//! states are intersected. Upstream panics are [`BuildError`]s: compiler bugs, never user errors.

use std::collections::BTreeMap;

use hc_casm::{Body, CasmInstr, CellRef, DerefOrImm, Hint, Operation, ResOperand};
use num_bigint::BigInt;

use crate::expression::{CellExpr, CellOperator, cell_apply_known, res_apply_known};

/// A symbolic variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Var(usize);

/// An internal invariant failed (upstream would panic).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildError(pub String);

/// Results of builder operations.
pub type Built<T> = Result<T, BuildError>;

fn internal<T>(why: impl Into<String>) -> Built<T> {
    Err(BuildError(why.into()))
}

/// The state of one control-flow path.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BuildState {
    vars: BTreeMap<Var, CellExpr>,
    allocated: usize,
    /// `ap` change so far.
    pub ap_change: usize,
    steps: usize,
}

impl BuildState {
    /// A variable's value relative to `ap` at this state.
    pub fn adjusted(&self, v: Var) -> Built<CellExpr> {
        match self.vars.get(&v).and_then(|e| e.apply_known(self.ap_change)) {
            Some(e) => Ok(e),
            None => internal(format!("variable {v:?} is not available at this exit")),
        }
    }
}

#[derive(Debug, Clone)]
struct LabelInfo {
    state: BuildState,
    offset: Option<usize>,
}

/// A jump or call to a label: label, instruction index, its code offset.
#[derive(Debug, Clone)]
struct Reloc {
    label: &'static str,
    index: usize,
    offset: usize,
}

/// One exit of a built body: its final state and the instructions to relocate to its target.
#[derive(Debug, Clone)]
pub struct Branch {
    /// Final state.
    pub state: BuildState,
    /// Instruction indices whose target is this exit.
    pub relocations: Vec<usize>,
}

/// The instructions and one [`Branch`] per requested exit.
#[derive(Debug, Clone)]
pub struct BuildResult {
    /// Instructions.
    pub instructions: Vec<CasmInstr>,
    /// Exits, in the requested order.
    pub branches: Vec<Branch>,
}

/// The builder.
#[derive(Debug, Clone)]
pub struct CasmBuilder {
    labels: BTreeMap<&'static str, LabelInfo>,
    main: BuildState,
    instructions: Vec<CasmInstr>,
    relocs: Vec<Reloc>,
    hints: Vec<Hint>,
    var_count: usize,
    reachable: bool,
    next_offset: usize,
}

impl Default for CasmBuilder {
    fn default() -> Self {
        Self {
            labels: BTreeMap::new(),
            main: BuildState::default(),
            instructions: Vec::new(),
            relocs: Vec::new(),
            hints: Vec::new(),
            var_count: 0,
            reachable: true,
            next_offset: 0,
        }
    }
}

fn to_res(e: &CellExpr) -> Built<ResOperand> {
    Ok(match e {
        CellExpr::Deref(c) => ResOperand::Deref(*c),
        CellExpr::DoubleDeref(c, k) => ResOperand::DoubleDeref(*c, *k),
        CellExpr::Imm(v) => ResOperand::Imm(v.clone()),
        CellExpr::BinOp(CellOperator::Add, a, b) => {
            ResOperand::BinOp(Operation::Add, *a, b.clone())
        }
        CellExpr::BinOp(CellOperator::Mul, a, b) => {
            ResOperand::BinOp(Operation::Mul, *a, b.clone())
        }
        CellExpr::BinOp(..) => {
            return internal("hints to non ResOperand references are not supported");
        }
    })
}

impl CasmBuilder {
    /// Upstream `CasmBuilder::build` with the given exit names.
    pub fn build(self, names: &[&'static str]) -> Built<BuildResult> {
        if !self.hints.is_empty() {
            return internal("build called with pending hints");
        }
        let mut instructions = self.instructions;
        let mut branch_relocs: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for r in &self.relocs {
            let Some(li) = self.labels.get(r.label) else {
                return internal(format!("unknown label {}", r.label));
            };
            match li.offset {
                Some(target) => {
                    let delta = BigInt::from(target) - BigInt::from(r.offset);
                    if let Some(t) = instructions[r.index].body.target_mut() {
                        *t = DerefOrImm::Imm(delta);
                    }
                }
                None => match names.iter().position(|n| *n == r.label) {
                    Some(bi) => branch_relocs.entry(bi).or_default().push(r.index),
                    None => {
                        return internal(format!(
                            "label {} is neither placed nor an exit",
                            r.label
                        ));
                    }
                },
            }
        }
        let mut labels: BTreeMap<&str, BuildState> = self
            .labels
            .iter()
            .filter(|(_, li)| li.offset.is_none())
            .map(|(k, li)| (*k, li.state.clone()))
            .collect();
        if self.reachable {
            labels.insert("Fallthrough", self.main.clone());
        }
        let mut branches = Vec::with_capacity(names.len());
        for (i, name) in names.iter().enumerate() {
            let Some(state) = labels.get(name) else {
                return internal(format!("requested a non existing final label {name}"));
            };
            if state.ap_change < state.allocated {
                return internal("not enough instructions to update ap");
            }
            branches.push(Branch {
                state: state.clone(),
                relocations: branch_relocs.remove(&i).unwrap_or_default(),
            });
        }
        let mut wanted: Vec<&str> = names.to_vec();
        wanted.sort_unstable();
        wanted.dedup();
        if labels.keys().copied().collect::<Vec<_>>() != wanted {
            return internal("did not use all branches");
        }
        Ok(BuildResult { instructions, branches })
    }

    /// Introduces a variable with the given value.
    pub fn add_var(&mut self, e: CellExpr) -> Var {
        let v = Var(self.var_count);
        self.var_count += 1;
        self.main.vars.insert(v, e);
        v
    }

    /// `tempvar x;`: allocates the next stack cell.
    pub fn tempvar(&mut self) -> Var {
        let n = i16::try_from(self.main.allocated).unwrap_or(i16::MAX);
        let v = self.add_var(CellExpr::Deref(CellRef::ap(n)));
        self.main.allocated += 1;
        v
    }

    /// `localvar x;`: allocates the next cell of the frame, `fp`-based.
    pub fn localvar(&mut self) -> Var {
        let n = i16::try_from(self.main.allocated).unwrap_or(i16::MAX);
        let v = self.add_var(CellExpr::Deref(CellRef::fp(n)));
        self.main.allocated += 1;
        v
    }

    /// Upstream `State::validate_finality`: every allocation has had its `ap++`.
    fn validate_finality(&self) -> Built<()> {
        if self.main.ap_change < self.main.allocated {
            return internal("not enough instructions to update ap");
        }
        Ok(())
    }

    /// `call L;` (upstream `CasmBuilder::call`): `ap`-based variables pass to the callee's state,
    /// rebased to `fp` past the two cells the call pushes, and leave the caller's; `fp`-based
    /// ones stay with the caller; immediates go to both; a binary expression mixing the two
    /// registers is dropped from both. The caller continues with a fresh frame accounting.
    pub fn call(&mut self, label: &'static str) -> Built<()> {
        self.validate_finality()?;
        let ap_change = self.main.ap_change;
        let mut function_vars = BTreeMap::new();
        let mut main_vars = BTreeMap::new();
        let by_reg = |c: &CellRef| {
            if c.register == hc_casm::Register::Ap { (true, false) } else { (false, true) }
        };
        let to_fp = |c: CellRef| CellRef::fp(c.offset);
        for (v, e) in &self.main.vars {
            let (to_function, to_main) = match e {
                CellExpr::Deref(c) | CellExpr::DoubleDeref(c, _) => by_reg(c),
                CellExpr::Imm(_) | CellExpr::BinOp(_, _, DerefOrImm::Imm(_)) => (true, true),
                CellExpr::BinOp(_, a, DerefOrImm::Deref(c)) => {
                    if a.register == c.register {
                        by_reg(c)
                    } else {
                        (false, false)
                    }
                }
            };
            if to_function {
                let Some(adjusted) = e.apply_known(ap_change + 2) else {
                    return internal("ap adjustment overflow");
                };
                let moved = match adjusted {
                    CellExpr::Deref(c) => CellExpr::Deref(to_fp(c)),
                    CellExpr::DoubleDeref(c, k) => CellExpr::DoubleDeref(to_fp(c), k),
                    CellExpr::Imm(x) => CellExpr::Imm(x),
                    CellExpr::BinOp(op, a, b) => CellExpr::BinOp(
                        op,
                        to_fp(a),
                        match b {
                            DerefOrImm::Deref(c) => DerefOrImm::Deref(to_fp(c)),
                            i @ DerefOrImm::Imm(_) => i,
                        },
                    ),
                };
                function_vars.insert(*v, moved);
            }
            if to_main {
                main_vars.insert(*v, e.clone());
            }
        }
        self.push_labeled(
            label,
            Body::Call { relative: true, target: DerefOrImm::Imm(BigInt::from(0)) },
            false,
        )?;
        self.main.vars = main_vars;
        self.main.allocated = 0;
        self.main.ap_change = 0;
        self.set_or_test_label(label, BuildState { vars: function_vars, ..BuildState::default() })
    }

    /// `ret;`
    pub fn ret(&mut self) -> Built<()> {
        self.validate_finality()?;
        self.push(Body::Ret, false)?;
        self.reachable = false;
        Ok(())
    }

    /// `rescope { new = value, ... };` (upstream `CasmBuilder::rescope`): only the listed
    /// variables survive, each holding its source's adjusted value; the frame accounting restarts.
    pub fn rescope(&mut self, pairs: &[(Var, Var)]) -> Built<()> {
        self.validate_finality()?;
        let values = pairs
            .iter()
            .map(|(new, value)| Ok((*new, self.main.adjusted(*value)?)))
            .collect::<Built<BTreeMap<_, _>>>()?;
        self.main.vars = values;
        self.main.ap_change = 0;
        self.main.allocated = 0;
        Ok(())
    }

    /// Upstream `reset_steps` (`#{ steps = 0; }`): the step count matters only to the read-only
    /// label intersection, which must match upstream's.
    pub fn reset_steps(&mut self) {
        self.main.steps = 0;
    }

    /// `let y = x;`: a new variable with `x`'s value (upstream `duplicate_var`).
    pub fn duplicate_var(&mut self, v: Var) -> Built<Var> {
        let e = self.unadjusted(v)?;
        Ok(self.add_var(e))
    }

    /// `const x = v;`
    pub fn constant(&mut self, v: impl Into<BigInt>) -> Var {
        self.add_var(CellExpr::Imm(v.into()))
    }

    fn unadjusted(&self, v: Var) -> Built<CellExpr> {
        self.main
            .vars
            .get(&v)
            .cloned()
            .map_or_else(|| internal(format!("unknown variable {v:?}")), Ok)
    }

    /// Instructions built so far.
    pub(crate) fn len(&self) -> usize {
        self.instructions.len()
    }

    /// Current `ap` change of the main path.
    pub fn ap_change(&self) -> usize {
        self.main.ap_change
    }

    fn adjust_cell(&self, c: CellRef) -> Built<CellRef> {
        cell_apply_known(self.main.ap_change, c)
            .map_or_else(|| internal("ap adjustment overflow"), Ok)
    }

    fn adjust_res(&self, r: &ResOperand) -> Built<ResOperand> {
        res_apply_known(self.main.ap_change, r)
            .map_or_else(|| internal("ap adjustment overflow"), Ok)
    }

    fn adjusted_cell_ref(&self, v: Var) -> Built<CellRef> {
        match self.unadjusted(v)? {
            CellExpr::Deref(c) => self.adjust_cell(c),
            e => internal(format!("expected a deref, got {e}")),
        }
    }

    /// Attaches a hint to the next instruction.
    pub fn hint(
        &mut self,
        name: &'static str,
        ins: &[(&'static str, Var)],
        outs: &[(&'static str, Var)],
    ) -> Built<()> {
        let inputs = ins
            .iter()
            .map(|(n, v)| Ok((*n, self.adjust_res(&to_res(&self.unadjusted(*v)?)?)?)))
            .collect::<Built<Vec<_>>>()?;
        let outputs = outs
            .iter()
            .map(|(n, v)| Ok((*n, self.adjusted_cell_ref(*v)?)))
            .collect::<Built<Vec<_>>>()?;
        self.hints.push(Hint { name, inputs, outputs });
        Ok(())
    }

    /// `assert dst = res;` (upstream `assert_vars_eq`).
    pub fn assert_eq(&mut self, dst: Var, res: Var) -> Built<()> {
        self.equality(dst, res, Body::AssertEq)
    }

    /// QM31 keeps the operand rewrites for subtraction and division, with
    /// addition and multiplication interpreted by the extension opcode.
    pub fn qm31_eq(&mut self, dst: Var, res: Var) -> Built<()> {
        self.equality(dst, res, Body::Qm31Eq)
    }

    fn equality(&mut self, dst: Var, res: Var, make: fn(CellRef, ResOperand) -> Body) -> Built<()> {
        let a = match self.unadjusted(dst)? {
            CellExpr::Deref(c) => c,
            e => return internal(format!("assert destination is not a deref: {e}")),
        };
        let (a, b) = match self.unadjusted(res)? {
            CellExpr::Deref(c) => (a, ResOperand::Deref(c)),
            CellExpr::DoubleDeref(c, k) => (a, ResOperand::DoubleDeref(c, k)),
            CellExpr::Imm(v) => (a, ResOperand::Imm(v)),
            CellExpr::BinOp(CellOperator::Add, x, y) => {
                (a, ResOperand::BinOp(Operation::Add, x, y))
            }
            CellExpr::BinOp(CellOperator::Mul, x, y) => {
                (a, ResOperand::BinOp(Operation::Mul, x, y))
            }
            CellExpr::BinOp(CellOperator::Sub, x, y) => {
                (x, ResOperand::BinOp(Operation::Add, a, y))
            }
            CellExpr::BinOp(CellOperator::Div, x, y) => {
                (x, ResOperand::BinOp(Operation::Mul, a, y))
            }
        };
        let a = self.adjust_cell(a)?;
        let b = self.adjust_res(&b)?;
        self.push(make(a, b), true)
    }

    /// `assert dst = lhs op rhs;`
    pub fn assert_bin_op(&mut self, dst: Var, op: CellOperator, lhs: Var, rhs: Var) -> Built<()> {
        let e = self.bin_op(op, lhs, rhs)?;
        self.assert_eq(dst, e)
    }

    fn cell_ref_plus_const(&self, v: Var, extra: i16) -> Built<(CellRef, i16)> {
        match self.unadjusted(v)? {
            CellExpr::Deref(c) => Ok((c, extra)),
            CellExpr::BinOp(CellOperator::Add, a, DerefOrImm::Imm(k)) => {
                let k = i16::try_from(&k).ok();
                match k.and_then(|k| k.checked_add(extra)) {
                    Some(sum) => Ok((a, sum)),
                    None => internal("not a valid pointer"),
                }
            }
            _ => internal("not a valid pointer"),
        }
    }

    /// `assert value = *(buffer++);`
    pub fn buffer_write_and_inc(&mut self, buffer: Var, value: Var) -> Built<()> {
        let (base, off) = self.cell_ref_plus_const(buffer, 0)?;
        self.main.vars.insert(
            buffer,
            CellExpr::BinOp(CellOperator::Add, base, DerefOrImm::Imm(BigInt::from(off) + 1)),
        );
        let loc = self.add_var(CellExpr::DoubleDeref(base, off));
        self.assert_eq(value, loc)
    }

    /// `maybe_tempvar x = v;`: reuses `v`'s cell when it is a deref or a trivial `+0` / `*1`.
    pub fn maybe_tempvar(&mut self, v: Var) -> Built<Var> {
        let one = BigInt::from(1);
        let zero = BigInt::from(0);
        match self.unadjusted(v)? {
            CellExpr::Deref(c) => Ok(self.add_var(CellExpr::Deref(c))),
            CellExpr::BinOp(CellOperator::Add | CellOperator::Sub, a, DerefOrImm::Imm(k))
                if k == zero =>
            {
                Ok(self.add_var(CellExpr::Deref(a)))
            }
            CellExpr::BinOp(CellOperator::Mul | CellOperator::Div, a, DerefOrImm::Imm(k))
                if k == one =>
            {
                Ok(self.add_var(CellExpr::Deref(a)))
            }
            _ => {
                let t = self.tempvar();
                self.assert_eq(t, v)?;
                Ok(t)
            }
        }
    }

    /// `maybe_tempvar x = lhs op rhs;`
    pub fn maybe_tempvar_bin_op(&mut self, op: CellOperator, lhs: Var, rhs: Var) -> Built<Var> {
        let e = self.bin_op(op, lhs, rhs)?;
        self.maybe_tempvar(e)
    }

    /// `ap += n;`
    pub fn add_ap(&mut self, n: usize) -> Built<()> {
        self.push(Body::AddAp(ResOperand::Imm(BigInt::from(n))), false)?;
        self.main.ap_change += n;
        Ok(())
    }

    /// Upstream `increase_ap_change`: accounts for `ap` moved by instructions emitted outside the
    /// builder (before it), without emitting anything.
    pub fn increase_ap_change(&mut self, n: usize) {
        self.main.ap_change += n;
        self.main.allocated += n;
    }

    /// `tempvar x = res;` as an allocation followed by an assertion.
    pub fn assert_eq_store_to(&mut self, res: Var) -> Built<Var> {
        let t = self.tempvar();
        self.assert_eq(t, res)?;
        Ok(t)
    }

    /// `let x = *(buffer++);`
    pub fn get_ref_and_inc(&mut self, buffer: Var) -> Built<Var> {
        let (cell, off) = self.cell_ref_plus_const(buffer, 0)?;
        self.main.vars.insert(
            buffer,
            CellExpr::BinOp(CellOperator::Add, cell, DerefOrImm::Imm(BigInt::from(off) + 1)),
        );
        Ok(self.add_var(CellExpr::DoubleDeref(cell, off)))
    }

    /// `let x = buffer[offset];`
    pub fn double_deref(&mut self, v: Var, off: i16) -> Built<Var> {
        let (c, k) = self.cell_ref_plus_const(v, off)?;
        Ok(self.add_var(CellExpr::DoubleDeref(c, k)))
    }

    /// `fail;`: an unsatisfiable `[fp - 1] = [fp - 1] + 1`, then unreachable.
    pub fn fail(&mut self) -> Built<()> {
        let c = CellRef::fp(-1);
        self.push(
            Body::AssertEq(
                c,
                ResOperand::BinOp(Operation::Add, c, DerefOrImm::Imm(BigInt::from(1))),
            ),
            false,
        )?;
        self.reachable = false;
        Ok(())
    }

    /// `let x = lhs op rhs;` (a deferred expression).
    pub fn bin_op(&mut self, op: CellOperator, lhs: Var, rhs: Var) -> Built<Var> {
        let (a, b) = match self.unadjusted(lhs)? {
            CellExpr::Deref(c) => match self.unadjusted(rhs)? {
                CellExpr::Deref(r) => (c, DerefOrImm::Deref(r)),
                CellExpr::Imm(v) => (c, DerefOrImm::Imm(v)),
                _ => return internal("wrong usage of bin_op operand"),
            },
            CellExpr::BinOp(CellOperator::Add, a, DerefOrImm::Imm(k))
                if op == CellOperator::Add =>
            {
                match self.unadjusted(rhs)? {
                    CellExpr::Imm(r) => (a, DerefOrImm::Imm(k + r)),
                    _ => return internal("bin_op: add_with_const needs an immediate"),
                }
            }
            _ => return internal("bin_op is supported only between a deref and a deref_or_imm"),
        };
        Ok(self.add_var(CellExpr::BinOp(op, a, b)))
    }

    fn next_instruction(&mut self, body: Body, inc_supported: bool) -> Built<CasmInstr> {
        if !self.reachable {
            return internal("cannot add instructions at unreachable code");
        }
        let inc = inc_supported && self.main.allocated > self.main.ap_change;
        if inc {
            self.main.ap_change += 1;
        }
        self.main.steps += 1;
        let i = CasmInstr { body, inc_ap: inc, hints: std::mem::take(&mut self.hints) };
        self.next_offset += i.size();
        Ok(i)
    }

    fn push(&mut self, body: Body, inc_supported: bool) -> Built<()> {
        let i = self.next_instruction(body, inc_supported)?;
        self.instructions.push(i);
        Ok(())
    }

    fn push_labeled(&mut self, label: &'static str, body: Body, inc_supported: bool) -> Built<()> {
        self.relocs.push(Reloc { label, index: self.instructions.len(), offset: self.next_offset });
        self.push(body, inc_supported)
    }

    fn intersect(read_only: bool, this: &BuildState, other: &BuildState) -> Built<BuildState> {
        if this.ap_change != other.ap_change {
            return internal(format!(
                "merged branches not aligned on ap change: one moved ap by {}, the other by {}",
                this.ap_change, other.ap_change
            ));
        }
        if this.allocated != other.allocated {
            return internal("merged branches not aligned on allocations");
        }
        let steps = if read_only {
            if this.steps < other.steps {
                return internal("finalized branch cannot be updated");
            }
            this.steps
        } else {
            this.steps.max(other.steps)
        };
        let mut vars = BTreeMap::new();
        for (v, e) in &this.vars {
            match other.vars.get(v) {
                None => {}
                Some(e2) if e2 == e => {
                    vars.insert(*v, e.clone());
                }
                Some(_) => return internal("var mismatch between branches"),
            }
        }
        Ok(BuildState { vars, steps, ..this.clone() })
    }

    fn set_or_test_label(&mut self, label: &'static str, state: BuildState) -> Built<()> {
        let li = match self.labels.get(label) {
            Some(li) => LabelInfo {
                state: Self::intersect(li.offset.is_some(), &li.state, &state)?,
                offset: li.offset,
            },
            None => LabelInfo { state, offset: None },
        };
        self.labels.insert(label, li);
        Ok(())
    }

    /// `jump L;`
    pub fn jump(&mut self, label: &'static str) -> Built<()> {
        self.push_labeled(
            label,
            Body::Jump { relative: true, target: DerefOrImm::Imm(BigInt::from(0)) },
            true,
        )?;
        let state = std::mem::take(&mut self.main);
        self.set_or_test_label(label, state)?;
        self.reachable = false;
        Ok(())
    }

    /// `jump L if cond != 0;`
    pub fn jump_nz(&mut self, cond: Var, label: &'static str) -> Built<()> {
        let condition = self.adjusted_cell_ref(cond)?;
        self.push_labeled(
            label,
            Body::Jnz { condition, target: DerefOrImm::Imm(BigInt::from(0)) },
            true,
        )?;
        self.set_or_test_label(label, self.main.clone())
    }

    /// `L:`
    pub fn label(&mut self, name: &'static str) -> Built<()> {
        let mut li = match self.labels.get(name) {
            Some(li) if self.reachable => LabelInfo {
                state: Self::intersect(false, &li.state, &self.main)?,
                offset: li.offset,
            },
            Some(li) => li.clone(),
            None if self.reachable => LabelInfo { state: self.main.clone(), offset: None },
            None => return internal(format!("no known value for state on reaching {name}")),
        };
        li.offset = Some(self.next_offset);
        self.main = li.state.clone();
        self.labels.insert(name, li);
        self.reachable = true;
        Ok(())
    }
}
