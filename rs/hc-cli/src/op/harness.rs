//! A small Sierra program around one specialisation of an operation: a function that passes its
//! arguments to the operation and returns an enum of the branches with all their outputs.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command as Process;

use anyhow::{Context, Result, anyhow, bail, ensure};
use hc_casm::CasmInstr;
use hc_compile::ap_change::LibApChange;
use hc_compile::certificate::casm_artifact;
use hc_compile::compiler::{CompiledProgram, compile_registry};
use hc_compile::describe::meaning::Argument;
use hc_compile::describe::{ApRule, Code, Descriptions};
use hc_compile::libfuncs::trace;
use hc_compile::registry::{Libfunc, Registry, variant_selector};
use hc_sierra::{
    BranchInfo, BranchTarget, Function, FunctionId, GenericArg, Invocation, LibfuncId,
    SierraProgram, Statement, TypeId, VarId, to_json,
};
use num_bigint::BigUint;

use super::Located;
use super::pool::Pool;

/// The operation's id in every harness.
const OPERATION: LibfuncId = LibfuncId(0);

/// A compiled harness.
pub(super) struct Harness {
    pub(super) program: SierraProgram,
    pub(super) registry: Registry,
    pub(super) compiled: CompiledProgram,
    pub(super) libfunc: Libfunc,
    /// For every branch, the number of cells that are not builtins.
    pub(super) payloads: Vec<usize>,
    /// The builtin outputs of every branch, as positions in its outputs.
    pub(super) builtins: Vec<Vec<usize>>,
}

/// Specialises an operation and builds the program around it.
pub(super) fn build(
    ds: &Descriptions,
    operation: &str,
    arguments: &[Argument],
) -> std::result::Result<Harness, Vec<Located>> {
    let mut pool = Pool::new(ds);
    let general = |e: anyhow::Error| vec![Located::new(None, e.to_string())];
    let args = arguments.iter().map(|a| pool.argument(a)).collect::<Result<Vec<_>>>();
    let args = args.map_err(general)?;
    pool.libfunc(operation, args).map_err(general)?;
    let registry = pool.registry().map_err(|e| vec![e])?;
    let libfunc = registry.libfunc(OPERATION).cloned();
    let libfunc = libfunc.context("the operation is not registered").map_err(general)?;
    changes(ds, operation, &libfunc)?;
    let (payloads, builtins) = surround(&mut pool, &registry, &libfunc).map_err(general)?;
    let registry = pool.registry().map_err(|e| vec![e])?;
    let compiled = compile_registry(&pool.program, registry.clone())
        .map_err(|e| vec![Located::new(None, e.to_string())])?;
    Ok(Harness { program: pool.program, registry, compiled, libfunc, payloads, builtins })
}

/// Compares the declared `ap` changes with those of the code. Both backends refuse a difference,
/// but without the line.
fn changes(
    ds: &Descriptions,
    operation: &str,
    lf: &Libfunc,
) -> std::result::Result<(), Vec<Located>> {
    let Code::Template(t) = &lf.code else { return Ok(()) };
    let trace = trace(t).map_err(|(line, why)| vec![Located::new(line, why)])?;
    let lines = ds.lines(operation).map(|(_, branches)| branches).unwrap_or_default();
    let mut wrong = Vec::new();
    for (i, unset) in trace.unset.iter().enumerate() {
        for output in unset {
            let line = lines.get(i).map(|(line, _)| *line);
            let why = format!("output {} is not set on every path to this branch", output + 1);
            wrong.push(Located::new(line, why));
        }
    }
    for (i, (rule, built)) in lf.ap.iter().zip(&trace.ap).enumerate() {
        if let ApRule::Fixed(LibApChange::Known(says)) = rule
            && says != built
        {
            let line = lines.get(i).map(|(line, _)| *line);
            let why = format!("the branch says `ap {says}`, but its code moves ap by {built}");
            wrong.push(Located::new(line, why));
        }
    }
    if wrong.is_empty() { Ok(()) } else { Err(wrong) }
}

const BUILTINS: [&str; 11] = [
    "RangeCheck",
    "RangeCheck96",
    "Pedersen",
    "Bitwise",
    "EcOp",
    "Poseidon",
    "AddMod",
    "MulMod",
    "SegmentArena",
    "GasBuiltin",
    "System",
];

/// The registry also has addresses under the same kind of type.
pub(super) fn is_builtin(program: &SierraProgram, t: TypeId) -> bool {
    BUILTINS.contains(&program.type_name(t).as_str())
}

fn surround(
    pool: &mut Pool<'_>,
    registry: &Registry,
    lf: &Libfunc,
) -> Result<(Vec<usize>, Vec<Vec<usize>>)> {
    let sig = &lf.sig;
    ensure!(!sig.branches.is_empty(), "an operation without branches has no result to test");
    let tuple = pool.ds.tag("tuple").cloned().context("missing tuple tag")?;
    let mut structs = Vec::new();
    let (mut payloads, mut builtins) = (Vec::new(), Vec::new());
    for branch in &sig.branches {
        let mut members = vec![GenericArg::UserType(tuple.clone())];
        let (mut size, mut pointers) = (0, Vec::new());
        for (i, var) in branch.vars.iter().enumerate() {
            if is_builtin(&pool.program, var.ty) {
                pointers.push(i);
            } else {
                size += registry.type_size(var.ty).context("an output without a size")?;
                members.push(GenericArg::Type(var.ty));
            }
        }
        structs.push(pool.ty("Struct", members).context("an output cannot be stored")?);
        payloads.push(size);
        builtins.push(pointers);
    }
    let types = |ps: &[usize], b: usize| ps.iter().map(|i| sig.branches[b].vars[*i].ty).collect();
    let returned: Vec<TypeId> = types(&builtins[0], 0);
    for (b, ps) in builtins.iter().enumerate() {
        let other: Vec<TypeId> = types(ps, b);
        ensure!(other == returned, "the branches return different builtins");
    }
    // The first user type argument only names the enum.
    let mut variants = vec![GenericArg::UserType(BigUint::from(1u32))];
    variants.extend(structs.iter().map(|t| GenericArg::Type(*t)));
    let result = pool.ty("Enum", variants).context("an output cannot be stored")?;

    let params: Vec<(VarId, TypeId)> = (0..).map(VarId).zip(sig.params.iter().copied()).collect();
    let mut next = u64::try_from(params.len())?;
    let mut fresh = || {
        next += 1;
        VarId(next - 1)
    };
    let plain = |libfunc, args, results| {
        let branches = vec![BranchInfo { target: BranchTarget::Fallthrough, results }];
        Statement::Invoke(Invocation { libfunc, args, branches })
    };
    let mut bodies = Vec::new();
    let mut results = Vec::new();
    for (b, branch) in sig.branches.iter().enumerate() {
        let outputs: Vec<VarId> = branch.vars.iter().map(|_| fresh()).collect();
        let mut body = Vec::new();
        if sig.branches.len() > 1 {
            body.push(plain(pool.libfunc("branch_align", vec![])?, vec![], vec![]));
        }
        let inner = (0..outputs.len()).filter(|i| !builtins[b].contains(i));
        let (packed, chosen) = (fresh(), fresh());
        let make = pool.libfunc("struct_construct", vec![GenericArg::Type(structs[b])])?;
        body.push(plain(make, inner.map(|i| outputs[i]).collect(), vec![packed]));
        let index = GenericArg::Value(b.into());
        let init = pool.libfunc("enum_init", vec![GenericArg::Type(result), index])?;
        body.push(plain(init, vec![packed], vec![chosen]));
        let mut last = Vec::new();
        for i in &builtins[b] {
            let store = pool.libfunc("store_temp", vec![GenericArg::Type(branch.vars[*i].ty)])?;
            let cell = fresh();
            body.push(plain(store, vec![outputs[*i]], vec![cell]));
            last.push(cell);
        }
        let store = pool.libfunc("store_temp", vec![GenericArg::Type(result)])?;
        let cell = fresh();
        body.push(plain(store, vec![chosen], vec![cell]));
        last.push(cell);
        body.push(Statement::Return(last));
        bodies.push(body);
        results.push(outputs);
    }
    let mut start = 1;
    let mut branches = Vec::new();
    for (b, (outputs, body)) in results.into_iter().zip(&bodies).enumerate() {
        let target = if sig.fallthrough == Some(b) {
            ensure!(b == 0, "only the first branch can fall through");
            BranchTarget::Fallthrough
        } else {
            BranchTarget::Statement(start)
        };
        branches.push(BranchInfo { target, results: outputs });
        start += body.len();
    }
    let args = params.iter().map(|(v, _)| *v).collect();
    let call = Invocation { libfunc: OPERATION, args, branches };
    let p = &mut pool.program;
    p.statements = vec![Statement::Invoke(call)];
    p.statements.extend(bodies.into_iter().flatten());
    p.functions = vec![Function {
        id: FunctionId(0),
        param_types: sig.params.clone(),
        ret_types: returned.into_iter().chain([result]).collect(),
        params,
        entry: 0,
    }];
    p.function_names = BTreeMap::from([(FunctionId(0), "harness".into())]);
    Ok((payloads, builtins))
}

impl Harness {
    /// The operation's instructions with the word of each.
    pub(super) fn code(&self) -> Vec<(usize, &CasmInstr)> {
        let mut pc = 0;
        let end = self.compiled.statements[0].end;
        let mut out = Vec::new();
        for i in &self.compiled.instructions {
            if pc >= end {
                break;
            }
            out.push((pc, i));
            pc += i.size();
        }
        out
    }

    pub(super) fn type_name(&self, t: TypeId) -> String {
        self.program.type_name(t)
    }

    /// Builtins at the front of the returned cells.
    pub(super) fn returned_builtins(&self) -> usize {
        self.builtins[0].len()
    }

    /// Cells of the returned enum.
    pub(super) fn returned(&self) -> usize {
        self.returned_builtins() + 1 + self.payloads.iter().max().unwrap_or(&0)
    }

    /// The branch and the output cells in the cells that the harness returned.
    pub(super) fn split<'a>(&self, cells: &'a [String]) -> Option<(usize, &'a [String])> {
        let cells = cells.get(self.returned_builtins()..)?;
        let n = self.payloads.len();
        let branch = (0..n).find(|b| cells[0] == variant_selector(n, *b).to_string())?;
        cells.get(cells.len() - self.payloads[branch]..).map(|out| (branch, out))
    }

    /// Compiles the harness with the Haskell backend. An error is a difference.
    pub(super) fn compare(&self, text: &str, dir: &Path, tool: &Path) -> Result<()> {
        let paths = ["operations.sierra-ops", "harness.sierra.json", "haskell.casm.json"];
        let [ops, sierra, out] = paths.map(|name| dir.join(name));
        std::fs::write(&ops, text)?;
        std::fs::write(&sierra, to_json(&self.program))?;
        let done = Process::new(tool)
            .arg("compile-described")
            .args([&ops, &sierra])
            .arg("-o")
            .arg(&out)
            .output()
            .with_context(|| format!("running {}", tool.display()))?;
        if !done.status.success() {
            bail!(
                "the Haskell backend refuses it: {}",
                String::from_utf8_lossy(&done.stderr).trim()
            );
        }
        let theirs: serde_json::Value = serde_json::from_slice(&std::fs::read(&out)?)?;
        let ours = casm_artifact(&self.compiled, "hc").map_err(|e| anyhow!(e))?;
        ensure!(theirs["bytecode"] == ours["bytecode"], "the backends emit different words");
        ensure!(
            theirs["instructions"] == ours["instructions"],
            "the backends emit different instructions or hints"
        );
        Ok(())
    }
}
