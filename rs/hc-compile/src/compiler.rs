//! The statement loop: reference annotations, branch propagation and relocation, following
//! upstream `cairo-lang-sierra-to-casm-2.22.0/src/compiler.rs`, `annotations.rs` and
//! `relocations.rs` (cited, not copied).
//!
//! The gas solver checks wallet balances on each branch and at control-flow
//! joins before the statement loop. Invalid programs return errors. The
//! frame state, relocations and constant data tail are modelled.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use hc_casm::{Body, CasmInstr, CellRef, DerefOrImm, ResOperand};
use hc_sierra::{
    BranchTarget, FunctionId, Invocation, SierraProgram, Statement, TypeId, VarId, next_statement,
};
use num_bigint::BigInt;

use crate::ap_change::{Metadata, ap_metadata, compute_metadata};
use crate::decl_cache::DeclCache;
use crate::describe::{Code, Native};
use crate::expression::{ApChange, CellExpr};
use crate::invocation::{
    ApTracking, ApTrackingBase, BranchChanges, Ctx, Environment, FrameState, Intro, IntroPoint,
    RefValue, RelocTarget, TrackingChange, references_on_stack,
};
use crate::libfuncs::compile_invocation;
use crate::registry::{Registry, RegistryError, Signature};

/// Why compilation stopped.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CompileError {
    /// The Sierra JSON could not be read.
    Json(String),
    /// The registry rejected the program.
    Registry(RegistryError),
    /// The ap-change metadata could not be solved.
    Metadata(String),
    /// A statement could not be compiled.
    Statement(usize, String),
    /// Relocation or assembly failed.
    Assembly(String),
}

impl CompileError {
    /// The program lies outside the supported subset (exit 3), rather than being malformed or
    /// exposing a compiler bug.
    pub fn is_unsupported(&self) -> bool {
        matches!(self, Self::Registry(e) if e.is_unsupported())
    }
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Json(e) => write!(f, "invalid Sierra JSON: {e}"),
            Self::Registry(e) => e.fmt(f),
            Self::Metadata(e) => write!(f, "ap change metadata: {e}"),
            Self::Statement(i, e) => write!(f, "statement #{i}: {e}"),
            Self::Assembly(e) => write!(f, "assembly: {e}"),
        }
    }
}

impl std::error::Error for CompileError {}

type Compiling<T> = Result<T, CompileError>;

/// One branch of an invocation, as compiled.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BranchOut {
    /// Target statement.
    pub target: usize,
    /// `ap` change.
    pub ap_change: ApChange,
    /// Each result variable's cells, relative to `ap` at the target.
    pub refs: Vec<Vec<CellExpr>>,
}

/// Where a statement's code lies (upstream `SierraStatementDebugInfo`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementInfo {
    /// First word.
    pub start: usize,
    /// One past the last word.
    pub end: usize,
    /// Branches (empty for `return`).
    pub branches: Vec<BranchOut>,
}

/// A compiled program.
#[derive(Debug, Clone)]
pub struct CompiledProgram {
    /// Relocated instructions.
    pub instructions: Vec<CasmInstr>,
    /// One per Sierra statement.
    pub statements: Vec<StatementInfo>,
    /// Words, as upstream prints them (immediates signed).
    pub bytecode: Vec<BigInt>,
    /// Solved metadata.
    pub metadata: Metadata,
}

/// A deliberate, consistent miscompilation, for generating forgeries whose CASM matches a forged
/// certificate (`hc-conform forge`, docs/spec/09 §9.3). The compiler applies the one change and
/// then compiles everything downstream consistently with it, as a cheating compiler would; the
/// check a perturbation necessarily violates (the function's total ap change at `return`) is
/// skipped. [`compile`] never perturbs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Perturbation {
    /// The `function_call` at this statement claims one more `ap` change than the callee's
    /// (review finding M1-3, shown as a miscompile).
    CallApChange {
        /// Statement index.
        statement: usize,
    },
}

/// Compiles with one [`Perturbation`] (forgery generation only).
pub fn compile_perturbed(
    prog: &SierraProgram,
    perturbation: Perturbation,
) -> Compiling<CompiledProgram> {
    compile_with(prog, shipped(prog)?, true, Some(perturbation), &BTreeMap::new(), &[])
}

/// Per-statement annotations (upstream `StatementAnnotations`).
#[derive(Debug, Clone)]
struct Annotation {
    refs: BTreeMap<VarId, RefValue>,
    function: FunctionId,
    convergence: bool,
    env: Environment,
}

// Most statements have one forward successor. Reuse the same live slots
// through straight-line code, with one small index per statement. A backward
// target keeps its original state for the later convergence check.
struct Annotations {
    positions: Vec<usize>,
    retained: Vec<bool>,
    live: Vec<Option<Annotation>>,
    vacant: Vec<usize>,
}

impl Annotations {
    const EMPTY: usize = usize::MAX;

    fn new(prog: &SierraProgram) -> Self {
        let mut retained = vec![false; prog.statements.len()];
        for (idx, st) in prog.statements.iter().enumerate() {
            if let Statement::Invoke(inv) = st {
                for b in &inv.branches {
                    if let BranchTarget::Statement(t) = b.target
                        && t <= idx
                    {
                        retained[t] = true;
                    }
                }
            }
        }
        Self {
            positions: vec![Self::EMPTY; retained.len()],
            retained,
            live: Vec::with_capacity(prog.functions.len()),
            vacant: Vec::new(),
        }
    }

    fn get(&self, idx: usize) -> Option<&Annotation> {
        self.live.get(*self.positions.get(idx)?)?.as_ref()
    }

    fn insert(&mut self, idx: usize, ann: Annotation) -> Compiling<()> {
        let Some(position) = self.positions.get_mut(idx) else {
            return stmt_err(idx, "branch target outside program");
        };
        debug_assert_eq!(*position, Self::EMPTY);
        *position = if let Some(slot) = self.vacant.pop() {
            self.live[slot] = Some(ann);
            slot
        } else {
            self.live.push(Some(ann));
            self.live.len() - 1
        };
        Ok(())
    }

    fn take(&mut self, idx: usize) -> Compiling<Annotation> {
        let slot = self.positions[idx];
        let Some(value) = self.live.get_mut(slot) else {
            return stmt_err(idx, "statement is unreachable or has no annotations");
        };
        let ann = if self.retained[idx] {
            value.clone()
        } else {
            self.positions[idx] = Self::EMPTY;
            self.vacant.push(slot);
            value.take()
        };
        ann.map_or_else(|| stmt_err(idx, "missing live annotation"), Ok)
    }
}

struct Loop<'a> {
    prog: &'a SierraProgram,
    reg: &'a Registry,
    declarations: DeclCache<&'a crate::registry::Libfunc>,
    md: Metadata,
    annotations: Annotations,
    instructions: Vec<CasmInstr>,
    offset: usize,
    /// (program-wide instruction index, target).
    relocs: Vec<(usize, RelocTarget)>,
    infos: Vec<StatementInfo>,
    perturbation: Option<Perturbation>,
}

/// Decodes and compiles `program.sierra.json` bytes.
pub fn compile_sierra_json(bytes: &[u8]) -> Compiling<(SierraProgram, CompiledProgram)> {
    let prog = hc_sierra::parse_json(bytes).map_err(|e| CompileError::Json(e.0))?;
    let compiled = compile(&prog)?;
    Ok((prog, compiled))
}

/// Upstream `compile`.
pub fn compile(prog: &SierraProgram) -> Compiling<CompiledProgram> {
    compile_with_gas(prog, true)
}

/// Compile unmetered Sierra with the AP solver alone when `gas` is false.
pub fn compile_with_gas(prog: &SierraProgram, gas: bool) -> Compiling<CompiledProgram> {
    compile_with(prog, shipped(prog)?, gas, None, &BTreeMap::new(), &[])
}

/// Compile metered Sierra whose libfuncs were specialised from other descriptions. No
/// certificate covers the result.
pub fn compile_registry(prog: &SierraProgram, reg: Registry) -> Compiling<CompiledProgram> {
    compile_registry_with_costs(prog, reg, &BTreeMap::new())
}

/// The same with required Const costs by function entry statement.
pub fn compile_registry_with_costs(
    prog: &SierraProgram,
    reg: Registry,
    costs: &BTreeMap<usize, i64>,
) -> Compiling<CompiledProgram> {
    check_costs(prog, costs)?;
    compile_with(prog, reg, true, None, costs, &[])
}

/// Compile metered Sierra with required Const costs by function entry statement.
/// This does not validate or package a Starknet class.
pub fn compile_with_entry_costs(
    prog: &SierraProgram,
    costs: &BTreeMap<usize, i64>,
) -> Compiling<CompiledProgram> {
    compile_metered(prog, costs, &[])
}

/// The profiles of the shared descriptions' variants.
const PRODUCTS: &str = "compact_products";
const DIVISIONS: &str = "compact_divisions";

/// Off-chain alternative. The caller must check this against the
/// six-range-check semantics and the original program's trusted charges.
/// Ordinary compilation always retains the upstream verifier.
pub fn compile_compact_products(
    prog: &SierraProgram,
    costs: &BTreeMap<usize, i64>,
) -> Compiling<CompiledProgram> {
    compile_metered(prog, costs, &[PRODUCTS])
}

/// Whether the compact arithmetic mode can shorten any ordinary small-factor
/// division. Only instantiated calls count, never unused declarations.
pub fn has_constant_division(prog: &SierraProgram) -> Compiling<bool> {
    let reg = Registry::new(prog).map_err(CompileError::Registry)?;
    Ok(prog.statements.iter().any(|stmt| {
        let Statement::Invoke(inv) = stmt else { return false };
        reg.libfunc(inv.libfunc)
            .is_some_and(|lf| lf.compact.iter().any(|(profile, ..)| *profile == DIVISIONS))
    }))
}

/// Checked off-chain small-factor divisions plus six-cell product verification.
/// Solve the original gas equations before changing any AP deltas.
pub fn compile_compact_arithmetic(
    prog: &SierraProgram,
    costs: &BTreeMap<usize, i64>,
) -> Compiling<CompiledProgram> {
    compile_metered(prog, costs, &[PRODUCTS, DIVISIONS])
}

fn compile_metered(
    prog: &SierraProgram,
    costs: &BTreeMap<usize, i64>,
    profiles: &[&str],
) -> Compiling<CompiledProgram> {
    check_costs(prog, costs)?;
    compile_with(prog, shipped(prog)?, true, None, costs, profiles)
}

fn check_costs(prog: &SierraProgram, costs: &BTreeMap<usize, i64>) -> Compiling<()> {
    let starts: BTreeSet<_> = prog.functions.iter().map(|f| f.entry).collect();
    if costs.iter().any(|(k, v)| !starts.contains(k) || !(0..=i64::from(i32::MAX)).contains(v)) {
        return Err(CompileError::Metadata("invalid entry cost or statement".into()));
    }
    Ok(())
}

/// The statements that do not compile, with the reasons. After the first one, a statement counts only
/// if some path reaches it without an error, so there can be more. A program without any compiles.
pub fn faults(
    prog: &SierraProgram,
    costs: &BTreeMap<usize, i64>,
) -> Compiling<Vec<(usize, String)>> {
    let reg = shipped(prog)?;
    let md =
        crate::ap_change::metadata_with_costs(prog, &reg, costs).map_err(CompileError::Metadata)?;
    let mut lp = Loop::new(prog, &reg, md, None)?;
    let mut faults = Vec::new();
    for (idx, st) in prog.statements.iter().enumerate() {
        if !faults.is_empty() && lp.annotations.get(idx).is_none() {
            continue;
        }
        match lp.statement(idx, st) {
            Err(CompileError::Statement(row, why)) => faults.push((row, why)),
            other => other?,
        }
    }
    if faults.is_empty() {
        lp.finish()?;
    }
    Ok(faults)
}

fn shipped(prog: &SierraProgram) -> Compiling<Registry> {
    Registry::new(prog).map_err(CompileError::Registry)
}

// One argument per choice of a public entry point.
#[allow(clippy::too_many_arguments)]
fn compile_with(
    prog: &SierraProgram,
    mut reg: Registry,
    gas: bool,
    perturbation: Option<Perturbation>,
    costs: &BTreeMap<usize, i64>,
    profiles: &[&str],
) -> Compiling<CompiledProgram> {
    let solve = if gas { compute_metadata } else { ap_metadata };
    let mut md = if costs.is_empty() {
        solve(prog, &reg)
    } else {
        crate::ap_change::metadata_with_costs(prog, &reg, costs)
    }
    .map_err(CompileError::Metadata)?;
    if !profiles.is_empty() {
        reg.select(profiles);
        crate::ap_change::relayout(prog, &reg, &mut md).map_err(CompileError::Metadata)?;
    }
    let mut lp = Loop::new(prog, &reg, md, perturbation)?;
    for (idx, st) in prog.statements.iter().enumerate() {
        lp.statement(idx, st)?;
    }
    lp.finish()
}

fn stmt_err<T>(idx: usize, why: impl Into<String>) -> Compiling<T> {
    Err(CompileError::Statement(idx, why.into()))
}

impl<'a> Loop<'a> {
    /// The state before the first statement.
    fn new(
        prog: &'a SierraProgram,
        reg: &'a Registry,
        md: Metadata,
        perturbation: Option<Perturbation>,
    ) -> Compiling<Self> {
        let mut lp = Loop {
            prog,
            reg,
            declarations: DeclCache::new(prog.libfuncs.len()),
            md,
            annotations: Annotations::new(prog),
            instructions: Vec::with_capacity(prog.statements.len()),
            offset: 0,
            relocs: Vec::new(),
            infos: Vec::with_capacity(prog.statements.len()),
            perturbation,
        };
        for f in &prog.functions {
            let refs = lp.param_refs(f)?;
            let ann = Annotation {
                refs,
                function: f.id,
                convergence: false,
                env: Environment {
                    ap_tracking: ApTracking::Enabled(0, ApTrackingBase::FunctionStart),
                    stack_size: 0,
                    frame: FrameState::BeforeAllocation,
                },
            };
            set_or_assert(&mut lp.annotations, f.entry, ann)?;
        }
        Ok(lp)
    }
}

impl Loop<'_> {
    fn param_refs(&self, f: &hc_sierra::Function) -> Compiling<BTreeMap<VarId, RefValue>> {
        let mut offset: i32 = -3;
        let mut refs = BTreeMap::new();
        for (param_idx, (var, ty)) in f.params.iter().rev().enumerate() {
            let Some(size) = self.reg.type_size(*ty) else {
                return stmt_err(f.entry, "parameter of unsized type");
            };
            let size =
                i32::try_from(size).map_err(|_| CompileError::Statement(f.entry, "size".into()))?;
            let cells = (offset - size + 1..=offset)
                .map(|i| i16::try_from(i).map(|i| CellExpr::Deref(CellRef::fp(i))))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|_| CompileError::Statement(f.entry, "parameter offset".into()))?;
            let rv = RefValue {
                cells,
                ty: *ty,
                stack_idx: None,
                intro: IntroPoint { source: None, destination: f.entry, output: param_idx },
            };
            if refs.insert(*var, rv).is_some() {
                return stmt_err(f.entry, "duplicate parameter");
            }
            offset -= size;
        }
        Ok(refs)
    }

    fn take_vars(
        idx: usize,
        vars: &[VarId],
        mut refs: BTreeMap<VarId, RefValue>,
    ) -> Compiling<(Vec<RefValue>, BTreeMap<VarId, RefValue>)> {
        let mut taken = Vec::with_capacity(vars.len());
        for v in vars {
            match refs.remove(v) {
                Some(rv) => taken.push(rv),
                None => return stmt_err(idx, format!("missing reference [{}]", v.0)),
            }
        }
        Ok((taken, refs))
    }

    fn validate_size(&self, idx: usize, rv: &RefValue) -> Compiling<()> {
        match self.reg.type_size(rv.ty) {
            Some(s) if s == rv.cells.len() => Ok(()),
            _ => stmt_err(idx, "reference size does not match its type"),
        }
    }

    fn emit(
        &mut self,
        instrs: Vec<CasmInstr>,
        relocs: &[crate::invocation::Reloc],
        branches: Vec<BranchOut>,
    ) {
        let size: usize = instrs.iter().map(CasmInstr::size).sum();
        let base = self.instructions.len();
        self.relocs.extend(relocs.iter().map(|r| (base + r.instruction, r.target)));
        self.infos.push(StatementInfo { start: self.offset, end: self.offset + size, branches });
        self.instructions.extend(instrs);
        self.offset += size;
    }

    fn statement(&mut self, idx: usize, st: &Statement) -> Compiling<()> {
        let ann = self.annotations.take(idx)?;
        match st {
            Statement::Return(vars) => {
                let (taken, remaining) = Self::take_vars(idx, vars, ann.refs)?;
                if let Some(v) = remaining.keys().next() {
                    return stmt_err(idx, format!("variable [{}] is dangling at a return", v.0));
                }
                let expected = self
                    .md
                    .function_ap_change
                    .get(&ann.function)
                    .map_or(ApTracking::Disabled, |c| {
                        ApTracking::Enabled(*c, ApTrackingBase::FunctionStart)
                    });
                if ann.env.ap_tracking != expected && self.perturbation.is_none() {
                    return stmt_err(
                        idx,
                        format!(
                            "function ap change mismatch: expected {expected:?}, found {:?}",
                            ann.env.ap_tracking
                        ),
                    );
                }
                if matches!(ann.env.frame, FrameState::Allocating(..)) {
                    return stmt_err(
                        idx,
                        "locals were allocated but finalize_locals was not called",
                    );
                }
                let Some(f) = self.prog.functions.iter().find(|f| f.id == ann.function) else {
                    return stmt_err(idx, "unknown function");
                };
                if taken.iter().map(|r| r.ty).ne(f.ret_types.iter().copied()) {
                    return stmt_err(idx, "return types do not match the signature");
                }
                for rv in &taken {
                    self.validate_size(idx, rv)?;
                }
                if !references_on_stack(&taken) {
                    return stmt_err(idx, "return arguments are not on the stack");
                }
                self.emit(vec![CasmInstr::ret()], &[], vec![]);
                Ok(())
            }
            Statement::Invoke(inv) => self.invoke(idx, inv, ann),
        }
    }

    fn invoke(&mut self, idx: usize, inv: &Invocation, ann: Annotation) -> Compiling<()> {
        let lf = *self.declarations.get_or_try_init(inv.libfunc, || {
            self.reg
                .libfunc(inv.libfunc)
                .ok_or_else(|| CompileError::Statement(idx, "undeclared libfunc".into()))
        })?;
        let (taken, remaining) = Self::take_vars(idx, &inv.args, ann.refs)?;
        check_basic_structure(idx, inv, &lf.sig)?;
        if taken.iter().map(|r| r.ty).ne(lf.sig.params.iter().copied()) {
            return stmt_err(idx, "argument types do not match the libfunc signature");
        }
        for rv in &taken {
            self.validate_size(idx, rv)?;
        }
        let ctx = Ctx { reg: self.reg, md: &self.md, idx, inv, lf, refs: &taken, env: &ann.env };
        let mut compiled =
            compile_invocation(&ctx).map_err(|e| CompileError::Statement(idx, e.to_string()))?;
        if self.perturbation == Some(Perturbation::CallApChange { statement: idx }) {
            match compiled.branches.first_mut().map(|b| &mut b.ap_change) {
                Some(ApChange::Known(n)) => *n += 1,
                _ => return stmt_err(idx, "perturbation: no known call ap change"),
            }
        }
        if compiled.branches.len() != inv.branches.len() {
            return stmt_err(idx, "branch count mismatch");
        }
        let outs = inv
            .branches
            .iter()
            .zip(&compiled.branches)
            .map(|(bi, bc)| BranchOut {
                target: next_statement(idx, bi.target),
                ap_change: bc.ap_change,
                refs: bc.refs.iter().map(|o| o.cells.clone()).collect(),
            })
            .collect();
        self.emit(compiled.instructions, &compiled.relocations, outs);
        let branching = compiled.branches.len() > 1;
        if branching {
            for bi in &inv.branches {
                let dst = next_statement(idx, bi.target);
                if !self.is_branch_align(dst) {
                    return stmt_err(idx, format!("expected branch_align at #{dst}"));
                }
            }
        }
        // The common single-successor path can transfer its live references
        // directly. Only earlier arms of a true branch need distinct copies.
        let ann = Annotation { refs: remaining, env: compiled.environment, ..ann };
        if let Some((last, rest)) = inv.branches.split_last() {
            let final_changes = compiled
                .branches
                .pop()
                .ok_or_else(|| CompileError::Statement(idx, "missing branch changes".into()))?;
            for (bi, bc) in rest.iter().zip(compiled.branches) {
                self.propagate(
                    idx,
                    next_statement(idx, bi.target),
                    ann.clone(),
                    &bi.results,
                    bc,
                    branching,
                )?;
            }
            self.propagate(
                idx,
                next_statement(idx, last.target),
                ann,
                &last.results,
                final_changes,
                branching,
            )?;
        }
        Ok(())
    }

    fn is_branch_align(&self, dst: usize) -> bool {
        match self.prog.statements.get(dst) {
            Some(Statement::Invoke(inv)) => self
                .reg
                .libfunc(inv.libfunc)
                .is_some_and(|lf| lf.code == Code::Native(Native::BranchAlign)),
            _ => false,
        }
    }

    /// Upstream `propagate_annotations` (its arguments, one for one).
    #[allow(clippy::too_many_arguments)]
    fn propagate(
        &mut self,
        src: usize,
        dst: usize,
        ann: Annotation,
        results: &[VarId],
        bc: BranchChanges,
        must_set: bool,
    ) -> Compiling<()> {
        if must_set && self.annotations.get(dst).is_some() {
            return stmt_err(src, format!("annotation for #{dst} already set by another branch"));
        }
        let mut refs = ann.refs;
        if bc.clear_old_stack || bc.ap_change != ApChange::Known(0) {
            for rv in refs.values_mut() {
                if bc.clear_old_stack {
                    rv.stack_idx = None;
                }
                if bc.ap_change != ApChange::Known(0) {
                    for cell in &mut rv.cells {
                        cell.rebase(bc.ap_change).ok_or_else(|| {
                            CompileError::Statement(
                                src,
                                format!(
                                    "cannot apply the ap change to a reference reaching #{dst}"
                                ),
                            )
                        })?;
                    }
                }
            }
        }
        if results.len() != bc.refs.len() {
            return stmt_err(src, "result count mismatch");
        }
        for (v, o) in results.iter().zip(bc.refs) {
            let intro = match o.intro {
                Intro::Existing(ip) => ip,
                Intro::New(output) => IntroPoint { source: Some(src), destination: dst, output },
            };
            let value = RefValue { cells: o.cells, ty: o.ty, stack_idx: o.stack_idx, intro };
            if refs.insert(*v, value).is_some() {
                return stmt_err(src, "a branch result overrides a live variable");
            }
        }
        let (stack_size, refs) = compact_stack(bc.new_stack_size, refs);
        let tracking = match bc.tracking {
            TrackingChange::Disable => ApTracking::Disabled,
            TrackingChange::Enable => match ann.env.ap_tracking {
                ApTracking::Disabled => ApTracking::Enabled(0, ApTrackingBase::Statement(dst)),
                ApTracking::Enabled(..) => return stmt_err(src, "ap tracking is already enabled"),
            },
            TrackingChange::None => match (ann.env.ap_tracking, bc.ap_change) {
                (ApTracking::Enabled(cur, base), ApChange::Known(c)) => {
                    ApTracking::Enabled(cur + i64::try_from(c).unwrap_or(i64::MAX), base)
                }
                _ => ApTracking::Disabled,
            },
        };
        let new = Annotation {
            refs,
            function: ann.function,
            convergence: !must_set,
            env: Environment { ap_tracking: tracking, stack_size, frame: ann.env.frame },
        };
        set_or_assert(&mut self.annotations, dst, new)
    }

    fn finish(self) -> Compiling<CompiledProgram> {
        let code_end = self.infos.last().map_or(0, |s| s.end);
        let consts = const_segments(self.reg, self.prog).map_err(CompileError::Assembly)?;
        let mut instructions = self.instructions;
        let mut pcs = Vec::with_capacity(instructions.len());
        let mut pc = 0;
        for i in &instructions {
            pcs.push(pc);
            pc += i.size();
        }
        // Upstream `Relocation::apply`.
        let target = |t: RelocTarget| -> Compiling<usize> {
            let segment = |seg: usize| {
                consts
                    .segments
                    .iter()
                    .find(|(i, _)| *i == seg)
                    .map(|(_, s)| s)
                    .ok_or_else(|| CompileError::Assembly("unknown const segment".into()))
            };
            match t {
                RelocTarget::Circuit(t) => consts
                    .circuits
                    .get(&t)
                    .copied()
                    .map(|offset| code_end + offset)
                    .ok_or_else(|| CompileError::Assembly("missing circuit segment".into())),
                RelocTarget::Statement(st) => {
                    self.infos.get(st).map(|s| s.start).ok_or_else(|| {
                        CompileError::Assembly(format!("relocation to unknown statement #{st}"))
                    })
                }
                RelocTarget::EndOfProgram => Ok(code_end + consts.total_size),
                RelocTarget::Segment(seg) => Ok(code_end + segment(seg)?.offset),
                RelocTarget::Const(seg, ty) => {
                    let sg = segment(seg)?;
                    let off = sg
                        .const_offsets
                        .iter()
                        .find(|(t, _)| *t == ty)
                        .map(|(_, o)| *o)
                        .ok_or_else(|| {
                            CompileError::Assembly("const type not found in its segment".into())
                        })?;
                    Ok(code_end + sg.offset + off)
                }
            }
        };
        for (index, t) in self.relocs {
            let delta = BigInt::from(target(t)?) - pcs[index];
            let instr = &mut instructions[index];
            let inc_ap = instr.inc_ap;
            let v = match &mut instr.body {
                Body::Call { relative: true, target: DerefOrImm::Imm(v) } if !inc_ap => v,
                Body::Jump { relative: true, target: DerefOrImm::Imm(v) }
                | Body::Jnz { target: DerefOrImm::Imm(v), .. }
                | Body::AssertEq(_, ResOperand::BinOp(_, _, DerefOrImm::Imm(v))) => v,
                _ => return Err(CompileError::Assembly("bad relocation".into())),
            };
            *v += delta;
        }
        let mut bytecode = Vec::with_capacity(code_end + consts.total_size);
        for i in &instructions {
            i.append_words(&mut bytecode).map_err(CompileError::Assembly)?;
        }
        for (_, seg) in consts.segments {
            CasmInstr::ret().append_words(&mut bytecode).map_err(CompileError::Assembly)?;
            bytecode.extend(seg.values);
        }
        Ok(CompiledProgram { instructions, statements: self.infos, bytecode, metadata: self.md })
    }
}

/// Upstream `ConstSegment`.
struct ConstSegment {
    values: Vec<BigInt>,
    /// Latest first (a repeated type points at its last copy, as upstream's map insert does).
    const_offsets: Vec<(TypeId, usize)>,
    /// From the end of the code.
    offset: usize,
}

/// Constant segments followed by circuit offset tables.
struct ConstsInfo {
    circuits: BTreeMap<TypeId, usize>,
    segments: Vec<(usize, ConstSegment)>,
    total_size: usize,
}

/// Upstream `ConstsInfo::new`: every `const_as_box` declaration, in declaration order, appends its
/// constant to its segment; segments must be numbered in order of first use.
fn const_segments(reg: &Registry, prog: &SierraProgram) -> Result<ConstsInfo, String> {
    let mut segments: Vec<(usize, ConstSegment)> = Vec::new();
    for d in &prog.libfuncs {
        let Some(lf) = reg.libfunc(d.id) else { continue };
        let Code::Native(Native::ConstBox(seg, ty)) = lf.code else { continue };
        let values = reg.const_values(ty)?;
        match segments.iter_mut().find(|(i, _)| *i == seg) {
            Some((_, sg)) => {
                sg.const_offsets.insert(0, (ty, sg.values.len()));
                sg.values.extend(values);
            }
            None => segments
                .push((seg, ConstSegment { values, const_offsets: vec![(ty, 0)], offset: 0 })),
        }
    }
    if segments.iter().enumerate().any(|(k, (i, _))| k != *i) {
        return Err("const segments out of order".into());
    }
    let mut circuits = BTreeMap::new();
    for decl in &prog.libfuncs {
        if let Some(Code::Native(Native::CircuitDescriptor { circuit: t, table, .. })) =
            reg.libfunc(decl.id).map(|lf| &lf.code)
        {
            let idx = segments.len();
            circuits.insert(*t, idx);
            segments.push((
                idx,
                ConstSegment { values: table.clone(), const_offsets: vec![], offset: 0 },
            ));
        }
    }
    let mut offset = 0;
    for (_, sg) in &mut segments {
        sg.offset = offset;
        offset += 1 + sg.values.len();
    }
    for idx in circuits.values_mut() {
        *idx = segments[*idx].1.offset;
    }
    Ok(ConstsInfo { circuits, segments, total_size: offset })
}

/// Upstream `check_basic_structure`.
fn check_basic_structure(idx: usize, inv: &Invocation, sig: &Signature) -> Compiling<()> {
    let fallthrough_ok = match sig.fallthrough {
        Some(k) => inv.branches.get(k).is_some_and(|b| b.target == BranchTarget::Fallthrough),
        None => true,
    };
    let ok = inv.args.len() == sig.params.len()
        && inv.branches.len() == sig.branches.len()
        && inv.branches.iter().zip(&sig.branches).all(|(b, s)| b.results.len() == s.vars.len())
        && fallthrough_ok;
    if ok { Ok(()) } else { stmt_err(idx, "invocation does not match the libfunc signature") }
}

/// The stack compaction at the end of `propagate_annotations`: keeps only the contiguous run of
/// stack slots at the top that are still referenced.
fn compact_stack(
    new_size: usize,
    refs: BTreeMap<VarId, RefValue>,
) -> (usize, BTreeMap<VarId, RefValue>) {
    if new_size == 0 {
        return (0, refs);
    }
    // A contiguous suffix cannot be longer than the number of live
    // references. Track slots by distance from the top, not by raw index.
    let slots = refs
        .values()
        .filter_map(|r| r.stack_idx)
        .filter_map(|k| (new_size - 1).checked_sub(k))
        .filter(|&d| d < refs.len());
    let trailing = if refs.len() <= 64 {
        let mask = slots.fold(0_u64, |mask, d| mask | (1_u64 << d));
        mask.trailing_ones() as usize
    } else {
        let mut used = vec![false; refs.len()];
        for d in slots {
            used[d] = true;
        }
        used.into_iter().take_while(|&x| x).count()
    };
    if trailing == new_size {
        return (new_size, refs);
    }
    let fix_by = new_size - trailing;
    let mut refs = refs;
    for rv in refs.values_mut() {
        rv.stack_idx = rv.stack_idx.and_then(|k| k.checked_sub(fix_by));
    }
    (trailing, refs)
}

/// Upstream `set_or_assert` (environment and reference consistency at merges).
fn set_or_assert(anns: &mut Annotations, idx: usize, new: Annotation) -> Compiling<()> {
    let Some(old) = anns.get(idx) else {
        return anns.insert(idx, new);
    };
    let tracked = matches!(new.env.ap_tracking, ApTracking::Enabled(..));
    if old.function != new.function {
        return stmt_err(idx, "inconsistent function id");
    }
    if old.env.ap_tracking != new.env.ap_tracking {
        return stmt_err(idx, "inconsistent ap tracking at a merge");
    }
    if old.env.frame != new.env.frame {
        return stmt_err(idx, "inconsistent frame state at a merge");
    }
    if old.refs.len() != new.refs.len() {
        return stmt_err(idx, "variable count mismatch at a merge");
    }
    for (v, actual) in &new.refs {
        let n = v.0;
        let Some(expected) = old.refs.get(v) else {
            return stmt_err(idx, format!("missing variable [{n}] at a merge"));
        };
        if actual.ty != expected.ty {
            return stmt_err(idx, format!("type mismatch for [{n}] at a merge"));
        }
        if actual.cells != expected.cells {
            return stmt_err(idx, format!("expression mismatch for [{n}] at a merge"));
        }
        if actual.stack_idx != expected.stack_idx {
            return stmt_err(idx, format!("stack index mismatch for [{n}] at a merge"));
        }
        let consistent = actual.stack_idx.is_some()
            || actual.cells.iter().all(CellExpr::can_apply_unknown)
            || (tracked && actual.intro == expected.intro);
        if !consistent {
            return stmt_err(idx, format!("inconsistent reference [{n}] at a merge"));
        }
    }
    if !old.convergence {
        return stmt_err(idx, "invalid convergence");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{BTreeMap, BTreeSet, IntroPoint, RefValue, TypeId, VarId, compact_stack};

    #[test]
    fn forward_annotations_reuse_slots_and_loop_headers_stay_available() {
        use super::{Annotation, Annotations, ApTracking, Environment, FrameState, set_or_assert};
        use hc_sierra::{
            BranchInfo, BranchTarget, FunctionId, Invocation, LibfuncId, SierraProgram, Statement,
        };

        let mut prog = SierraProgram {
            statements: vec![Statement::Return(Vec::new()); 128],
            ..SierraProgram::default()
        };
        prog.statements.push(Statement::Invoke(Invocation {
            libfunc: LibfuncId(0),
            args: Vec::new(),
            branches: vec![BranchInfo { target: BranchTarget::Statement(3), results: Vec::new() }],
        }));
        let mut states = Annotations::new(&prog);
        let state = |id| Annotation {
            refs: BTreeMap::new(),
            function: FunctionId(id),
            convergence: true,
            env: Environment {
                ap_tracking: ApTracking::Disabled,
                stack_size: 0,
                frame: FrameState::BeforeAllocation,
            },
        };
        for idx in 0..prog.statements.len() {
            set_or_assert(&mut states, idx, state(0)).unwrap();
            assert_eq!(states.take(idx).unwrap().function, FunctionId(0));
            assert_eq!(states.get(idx).is_some(), idx == 3);
        }
        assert_eq!(states.live.len(), 2);
        assert!(states.take(100).is_err());
        assert!(set_or_assert(&mut states, 3, state(0)).is_ok());
        assert!(set_or_assert(&mut states, 3, state(1)).is_err());
        assert!(set_or_assert(&mut states, usize::MAX, state(0)).is_err());
        let mut single = state(2);
        single.convergence = false;
        set_or_assert(&mut states, 100, single).unwrap();
        assert!(set_or_assert(&mut states, 100, state(2)).is_err());
    }

    #[test]
    fn stack_suffix_matches_set_for_sparse_duplicate_and_wide_slots() {
        for count in [0_u64, 1, 9, 63, 64, 65, 137] {
            for size in [0, 1, 6, 32, 64, 65, 127, usize::MAX] {
                for step in [0, 1, 3] {
                    let refs: BTreeMap<_, _> = (0..count)
                        .map(|i| {
                            let depth = usize::try_from(i).unwrap() * step;
                            let idx = size.checked_sub(depth + 1);
                            (
                                VarId(i),
                                RefValue {
                                    cells: vec![],
                                    ty: TypeId(0),
                                    stack_idx: idx,
                                    intro: IntroPoint { source: None, destination: 0, output: 0 },
                                },
                            )
                        })
                        .collect();
                    let used: BTreeSet<_> = refs.values().filter_map(|r| r.stack_idx).collect();
                    let expected = (0..size).rev().take_while(|n| used.contains(n)).count();
                    let (actual, compacted) = compact_stack(size, refs.clone());
                    assert_eq!(expected, actual);
                    for (key, value) in refs {
                        assert_eq!(
                            compacted[&key].stack_idx,
                            value.stack_idx.and_then(|i| i.checked_sub(size - expected))
                        );
                    }
                }
            }
        }
    }
}
