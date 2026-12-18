//! What compiling one invocation produces, and the two ways a libfunc body produces it: directly
//! ([`build`]) or through the CASM builder ([`build_from_casm`]).
//!
//! Behaviour follows `cairo-lang-sierra-to-casm-2.19.6/src/invocations/mod.rs`
//! (`BranchChanges::new`, `build`, `build_from_casm_builder`) and the reference types of
//! `references.rs` and `environment/` (cited, not copied).

use hc_casm::{CasmInstr, Register};
use hc_sierra::{Invocation, TypeId};

use crate::ap_change::{LibApChange, Metadata, libfunc_ap_changes};
use crate::builder::{BuildError, CasmBuilder, Var};
use crate::expression::{ApChange, CellExpr};
use crate::gas::Token;
use crate::registry::{BranchSig, Libfunc, RefInfo, Registry, SierraApChange};

/// Where a reference was introduced (upstream `IntroductionPoint`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntroPoint {
    /// The statement that produced it, if any.
    pub source: Option<usize>,
    /// The statement it flows to.
    pub destination: usize,
    /// Its output index.
    pub output: usize,
}

/// A variable's cells, type and stack position (upstream `ReferenceValue`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RefValue {
    /// Cells.
    pub cells: Vec<CellExpr>,
    /// Type.
    pub ty: TypeId,
    /// Stack index, if on the stack.
    pub stack_idx: Option<usize>,
    /// Introduction point.
    pub intro: IntroPoint,
}

/// What tracked `ap` changes are measured from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApTrackingBase {
    /// A statement (after `enable_ap_tracking`).
    Statement(usize),
    /// The function start.
    FunctionStart,
}

/// Upstream `ApTracking`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApTracking {
    /// Disabled.
    Disabled,
    /// Enabled: change from the base.
    Enabled(i64, ApTrackingBase),
}

/// Upstream `FrameState` (`environment/frame_state.rs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameState {
    /// No local allocated yet.
    BeforeAllocation,
    /// Allocated cells, and the tracked `ap` change at which locals start.
    Allocating(usize, i64),
    /// `finalize_locals` reserved this many cells.
    Finalized(usize),
}

/// Upstream `Environment`, without the gas wallet (which upstream only uses to double-check the
/// gas metadata).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Environment {
    /// `ap` tracking.
    pub ap_tracking: ApTracking,
    /// Stack size.
    pub stack_size: usize,
    /// Frame state.
    pub frame: FrameState,
}

/// Upstream `ApTrackingChange`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TrackingChange {
    /// Enable.
    Enable,
    /// Disable.
    Disable,
    /// No change.
    None,
}

/// An output's introduction point: an existing one, or a new output index.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Intro {
    /// Inherited from a parameter.
    Existing(IntroPoint),
    /// New, with this output index.
    New(usize),
}

/// An output reference, before it is given a variable id.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutRef {
    /// Cells.
    pub cells: Vec<CellExpr>,
    /// Type.
    pub ty: TypeId,
    /// Stack index.
    pub stack_idx: Option<usize>,
    /// Introduction point.
    pub intro: Intro,
}

/// Upstream `BranchChanges` (without gas costs).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BranchChanges {
    /// Outputs.
    pub refs: Vec<OutRef>,
    /// `ap` change.
    pub ap_change: ApChange,
    /// Tracking change.
    pub tracking: TrackingChange,
    /// The old stack is no longer usable.
    pub clear_old_stack: bool,
    /// New stack size.
    pub new_stack_size: usize,
}

/// Upstream `Relocation`: where an instruction's immediate must point.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocTarget {
    /// Start of the circuit descriptor segment.
    Circuit(TypeId),
    /// A statement's start.
    Statement(usize),
    /// A constant segment's start (its `ret` word).
    Segment(usize),
    /// A constant in a constant segment.
    Const(usize, TypeId),
    /// Past the code and every constant segment.
    EndOfProgram,
}

/// Relocate an instruction (by index within the invocation).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Reloc {
    /// Instruction index.
    pub instruction: usize,
    /// Target.
    pub target: RelocTarget,
}

impl Reloc {
    /// To a statement's start.
    pub fn statement(instruction: usize, statement: usize) -> Self {
        Self { instruction, target: RelocTarget::Statement(statement) }
    }
}

/// Upstream `CompiledInvocation`.
#[derive(Debug, Clone)]
pub struct Compiled {
    /// Instructions.
    pub instructions: Vec<CasmInstr>,
    /// Relocations.
    pub relocations: Vec<Reloc>,
    /// One per branch.
    pub branches: Vec<BranchChanges>,
    /// The environment every branch continues with (the frame state may have changed).
    pub environment: Environment,
}

/// Everything a libfunc body may consult (upstream `CompiledInvocationBuilder`).
#[derive(Debug, Clone, Copy)]
pub struct Ctx<'a> {
    /// Registry.
    pub reg: &'a Registry,
    /// Metadata.
    pub md: &'a Metadata,
    /// Statement index.
    pub idx: usize,
    /// The invocation.
    pub inv: &'a Invocation,
    /// The libfunc.
    pub lf: &'a Libfunc,
    /// Argument references.
    pub refs: &'a [RefValue],
    /// Environment.
    pub env: &'a Environment,
}

/// Why an invocation could not be compiled; upstream reports these as errors or panics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvocationError {
    /// An argument does not fit the libfunc.
    InvalidArgument(String),
    /// The builder failed.
    Builder(String),
    /// An internal invariant failed.
    Internal(String),
}

impl std::fmt::Display for InvocationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidArgument(e) => write!(f, "invalid argument: {e}"),
            Self::Builder(e) => write!(f, "builder: {e}"),
            Self::Internal(e) => write!(f, "internal: {e}"),
        }
    }
}

impl From<BuildError> for InvocationError {
    fn from(e: BuildError) -> Self {
        Self::Builder(e.0)
    }
}

/// Results of compiling one invocation.
pub type Invoked<T> = Result<T, InvocationError>;

/// An internal error.
pub fn internal<T>(why: impl Into<String>) -> Invoked<T> {
    Err(InvocationError::Internal(why.into()))
}

/// The invocation's token usages from the gas metadata (upstream `token_usages`).
pub fn token_usage(ctx: &Ctx<'_>, t: Token) -> i64 {
    ctx.md.gas.value(ctx.idx, t)
}

/// Upstream `CompiledInvocationBuilder::build`.
pub fn build(
    ctx: &Ctx<'_>,
    instructions: Vec<CasmInstr>,
    relocations: Vec<Reloc>,
    outputs: Vec<Vec<Vec<CellExpr>>>,
) -> Invoked<Compiled> {
    let changes = libfunc_ap_changes(ctx.reg, |t| token_usage(ctx, t), ctx.lf)
        .map_err(InvocationError::Internal)?;
    build_with_changes(ctx, instructions, relocations, outputs, changes)
}

fn build_with_changes(
    ctx: &Ctx<'_>,
    instructions: Vec<CasmInstr>,
    relocations: Vec<Reloc>,
    outputs: Vec<Vec<Vec<CellExpr>>>,
    changes: Vec<LibApChange>,
) -> Invoked<Compiled> {
    let sigs = &ctx.lf.sig.branches;
    if sigs.len() != outputs.len() || sigs.len() != changes.len() {
        return internal("output expressions do not match the signature");
    }
    let branches = sigs
        .iter()
        .zip(changes)
        .zip(outputs)
        .map(|((sig, change), exprs)| branch_changes(ctx, sig, change, exprs))
        .collect::<Invoked<_>>()?;
    Ok(Compiled { instructions, relocations, branches, environment: *ctx.env })
}

fn branch_changes(
    ctx: &Ctx<'_>,
    sig: &BranchSig,
    change: LibApChange,
    exprs: Vec<Vec<CellExpr>>,
) -> Invoked<BranchChanges> {
    if exprs.len() != sig.vars.len() {
        return internal("the number of expressions does not match the branch's outputs");
    }
    let tracking = match change {
        LibApChange::EnableApTracking => TrackingChange::Enable,
        LibApChange::DisableApTracking => TrackingChange::Disable,
        _ => TrackingChange::None,
    };
    let ap_change = match change {
        LibApChange::Known(x) => ApChange::Known(x),
        LibApChange::EnableApTracking
        | LibApChange::DisableApTracking
        | LibApChange::AtLocalsFinalization(_) => ApChange::Known(0),
        LibApChange::FinalizeLocals => match ctx.env.frame {
            FrameState::Finalized(n) => ApChange::Known(n),
            _ => return internal("unexpected frame state"),
        },
        LibApChange::FunctionCall(f) => ctx
            .md
            .function_ap_change
            .get(&f)
            .and_then(|x| usize::try_from(x + 2).ok())
            .map_or(ApChange::Unknown, ApChange::Known),
        LibApChange::FromMetadata => ApChange::Known(
            usize::try_from(ctx.md.variable_values.get(&ctx.idx).copied().unwrap_or(0))
                .map_err(|_| InvocationError::Internal("negative branch_align".into()))?,
        ),
        LibApChange::Unknown => ApChange::Unknown,
    };
    let clear = sig.ap_change != SierraApChange::Known(true);
    let base = if clear { 0 } else { ctx.env.stack_size };
    let param = |p: usize| ctx.refs.get(p).ok_or_else(|| InvocationError::Internal("param".into()));
    let mut refs = Vec::with_capacity(exprs.len());
    for (out_idx, (cells, var)) in exprs.into_iter().zip(&sig.vars).enumerate() {
        let stack_idx = match var.reference {
            RefInfo::NewTempVar(k) => Some(base + k),
            RefInfo::SameAsParam(p) if !clear => param(p)?.stack_idx,
            _ => None,
        };
        let intro = match var.reference {
            RefInfo::SameAsParam(p) => Intro::Existing(param(p)?.intro),
            _ => Intro::New(out_idx),
        };
        refs.push(OutRef { cells, ty: var.ty, stack_idx, intro });
    }
    let new_stack_size =
        refs.iter().filter_map(|r| r.stack_idx.map(|k| k + 1)).fold(base, usize::max);
    Ok(BranchChanges { refs, ap_change, tracking, clear_old_stack: clear, new_stack_size })
}

/// A builder exit: its label, the variables (cells) of each output, and its target statement.
pub type Exit = (&'static str, Vec<Vec<Var>>, Option<usize>);

/// Upstream `build_from_casm_builder`: builds the body, checks each exit's `ap` change against
/// the libfunc's declared one, and reads each exit's outputs.
pub fn build_from_casm(ctx: &Ctx<'_>, builder: CasmBuilder, exits: Vec<Exit>) -> Invoked<Compiled> {
    build_from_casm_pre(ctx, vec![], vec![], builder, exits)
}

/// Upstream `build_from_casm_builder_ex`: as [`build_from_casm`], after fixed pre-instructions
/// (with their own relocations) that the body's `ap` accounting already includes.
pub fn build_from_casm_pre(
    ctx: &Ctx<'_>,
    pre: Vec<CasmInstr>,
    pre_relocs: Vec<Reloc>,
    builder: CasmBuilder,
    exits: Vec<Exit>,
) -> Invoked<Compiled> {
    let names: Vec<&'static str> = exits.iter().map(|(n, _, _)| *n).collect();
    let result = builder.build(&names)?;
    let expected = libfunc_ap_changes(ctx.reg, |t| token_usage(ctx, t), ctx.lf)
        .map_err(InvocationError::Internal)?;
    let actual = result.branches.iter().map(|b| LibApChange::Known(b.state.ap_change));
    if expected.iter().copied().ne(actual.clone()) {
        let actual: Vec<_> = actual.collect();
        return internal(format!("wrong ap changes: expected {expected:?}, built {actual:?}"));
    }
    let offset = pre.len();
    let mut relocations = pre_relocs;
    let mut outputs = Vec::with_capacity(exits.len());
    for (branch, (_, vars, target)) in result.branches.iter().zip(exits) {
        match (branch.relocations.is_empty(), target) {
            (true, None) => {}
            (false, Some(t)) => relocations
                .extend(branch.relocations.iter().map(|&i| Reloc::statement(offset + i, t))),
            _ => return internal("no relocations if nowhere to relocate to"),
        }
        outputs.push(
            vars.iter()
                .map(|cells| {
                    cells.iter().map(|v| branch.state.adjusted(*v)).collect::<Result<_, _>>()
                })
                .collect::<Result<Vec<_>, _>>()?,
        );
    }
    let mut instructions = pre;
    instructions.extend(result.instructions);
    build_with_changes(ctx, instructions, relocations, outputs, expected)
}

/// The target of the second branch of a two-way branching invocation.
pub fn non_fallthrough_target(ctx: &Ctx<'_>) -> Invoked<usize> {
    match ctx.inv.branches.as_slice() {
        [first, second]
            if first.target == hc_sierra::BranchTarget::Fallthrough
                && matches!(second.target, hc_sierra::BranchTarget::Statement(_)) =>
        {
            match second.target {
                hc_sierra::BranchTarget::Statement(t) => Ok(t),
                hc_sierra::BranchTarget::Fallthrough => internal("malformed invocation"),
            }
        }
        _ => internal("malformed invocation"),
    }
}

/// Upstream `check_references_on_stack`: the cells end exactly at `[ap - 1]`, contiguously.
pub fn references_on_stack(refs: &[RefValue]) -> bool {
    let mut expected: i32 = -1;
    for cell in refs.iter().flat_map(|r| r.cells.iter()).rev() {
        match cell {
            CellExpr::Deref(c) if c.register == Register::Ap && i32::from(c.offset) == expected => {
                expected -= 1;
            }
            _ => return false,
        }
    }
    true
}
