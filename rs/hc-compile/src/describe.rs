//! Turns an operation's description into a [`Libfunc`] at concrete generic arguments: its
//! signature, `ap` changes, prices and straight-line code over numbered variables.

pub mod meaning;
mod rules;
mod syntax;

use std::cell::Cell as Shared;
use std::collections::BTreeMap;

use hc_sierra::{Function, FunctionId, GenericArg, LongId, TypeId};
use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::ap_change::LibApChange;
use crate::expression::CellOperator;
use crate::gas::{BranchCost, ConstCost, Token};
use crate::registry::{
    BranchSig, CoreType, DeferredKind, Libfunc, OutVar, Range, RefInfo, Registry, RegistryError,
    SierraApChange, Signature, TypeEntry, match_ap_deltas, variant_selector,
};
pub use rules::goals;
pub(crate) use syntax::SHIPPED;
use syntax::{Binder, Body, Clause, Expr, GenericKind, Infix, Mode, Operation, Param, Pattern};
use syntax::{Block, Stmt, Word};
pub use syntax::{Descriptions, HintUse, ParameterName, TEXT, expand};

/// A branch's `ap` change.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApRule {
    /// The same at every statement.
    Fixed(LibApChange),
    /// A gas withdrawal: extra cells if it fails, and whether the cost table is an argument.
    Withdraw { failed: usize, table: bool },
    /// The cells that compute a price from the cost table.
    Tokens,
}

/// How to lower a libfunc.
#[derive(Debug, Clone, PartialEq)]
pub enum Code {
    /// The cells of every branch's outputs.
    Reuse(Vec<Vec<Vec<Cell>>>),
    /// Straight-line code.
    Template(Template),
    /// An algorithm of this backend.
    Native(Native),
}

/// An output cell that needs no code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cell {
    /// A cell of an argument.
    Arg(usize, usize),
    /// A constant.
    Imm(BigInt),
}

/// How a template reads one argument cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Input {
    /// A memory cell.
    Deref,
    /// A memory cell or a constant.
    DerefOrImm,
    /// A pointer that advances by at most this much.
    Buffer(i64),
    /// Any expression.
    Raw,
}

/// Instantiated code. The input cells are the first variables. Every defining step adds one.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Template {
    /// Each argument's cells.
    pub inputs: Vec<Vec<Input>>,
    /// The code.
    pub steps: Vec<Step>,
    /// The line of the description that each step comes from.
    pub lines: Vec<usize>,
    /// Each branch's label and the variables of its outputs.
    pub exits: Vec<(&'static str, Vec<Vec<usize>>)>,
}

/// One step. Operands are variable numbers. The first group defines a variable.
#[derive(Debug, Clone, PartialEq)]
pub enum Step {
    /// A new cell.
    Temp,
    /// A constant.
    Const(BigInt),
    /// Another name with its own later updates.
    Copy(usize),
    /// A deferred binary operation.
    Defer(CellOperator, usize, usize),
    /// The cell at an offset from a pointer.
    Load(usize, i16),
    /// A new cell unless the value has one.
    TempUnlessCell(usize),
    /// Reads from a buffer and advances it.
    Read(usize),
    /// Asserts equality.
    Equal(usize, usize),
    /// Asserts that the first variable is a binary operation of the others.
    Assert(usize, CellOperator, usize, usize),
    /// The QM31 form of an equality.
    QmEqual(usize, usize),
    /// Writes to a buffer and advances it.
    Write(usize, usize),
    /// Jumps if nonzero.
    IfNonZero(usize, &'static str),
    /// Jumps.
    Jump(&'static str),
    /// Places a label.
    Label(&'static str),
    /// An unsatisfiable assertion.
    Fail,
    /// Advances `ap`.
    AdvanceAp(usize),
    /// A hint with its named inputs and outputs.
    Hint(&'static str, Vec<(&'static str, usize)>, Vec<(&'static str, usize)>),
    /// Allocates a cell if the steps leave `ap` unchanged.
    Pad(Vec<Step>),
}

/// The algorithms that work on reference expressions. Sizes are in cells.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Native {
    /// Pushes a value of this size.
    StoreTemp(usize),
    /// Writes to allocated locals.
    StoreLocal,
    /// Reserves locals.
    AllocLocal(usize),
    /// Advances `ap` past the locals.
    FinalizeLocals,
    /// Pads `ap` as the solver decided.
    BranchAlign,
    /// Calls a function, and whether its arguments must be on the stack.
    Call(FunctionId, bool),
    /// Dispatches on a selector cell.
    EnumMatch(Vec<usize>),
    /// Dispatches on a boxed selector.
    BoxedEnum(Vec<usize>),
    /// Dispatches by a checked search.
    EnumSearch { boxed: bool, sizes: Vec<usize>, deltas: Vec<usize> },
    /// Pointers to the fields of a boxed struct.
    BoxedStruct(Vec<usize>),
    /// Loads a boxed value.
    Unbox(usize),
    /// A pointer to consecutive locals.
    LocalBox,
    /// A pointer into a constant segment.
    ConstBox(usize, TypeId),
    /// Withdraws gas, and whether the cost table is an argument.
    WithdrawGas(bool),
    /// Returns gas, or only reads the counter.
    RedepositGas { query: bool },
    /// The cost table pointer.
    BuiltinCosts,
    /// Squashes a dictionary.
    DictSquash,
    /// A BLAKE2s block, and whether it is the last.
    Blake(bool),
    /// A circuit's tables: gate counts and offsets.
    CircuitDescriptor { circuit: TypeId, adds: usize, muls: usize, table: Vec<BigInt> },
}

type Spec<T> = Result<T, RegistryError>;

#[derive(Debug, Clone, PartialEq)]
enum Value {
    Int(BigInt),
    Bool(bool),
    Text(Word),
    Type(TypeId),
    User(BigUint),
    Function(FunctionId),
    Reference(RefInfo),
    List(Vec<Value>),
    Cell(Cell),
    /// A variable of the code.
    Var(usize),
}

impl From<usize> for Value {
    fn from(n: usize) -> Self {
        Self::Int(n.into())
    }
}

/// Bindings, the latest last.
#[derive(Debug, Clone, Default)]
struct Scope(Vec<(Word, Value)>);

impl Scope {
    fn get(&self, name: &str) -> Option<&Value> {
        self.0.iter().rev().find(|(k, _)| *k == name).map(|(_, v)| v)
    }

    fn set(&mut self, name: Word, value: Value) {
        if name != "_" {
            self.0.push((name, value));
        }
    }

    fn with(&self, name: Word, value: Value) -> Self {
        let mut out = self.clone();
        out.set(name, value);
        out
    }
}

/// Specialises declared libfuncs against the program's types and functions.
pub(crate) struct Specializer<'a> {
    pub(crate) descriptions: &'a Descriptions,
    pub(crate) registry: &'a Registry,
    pub(crate) functions: BTreeMap<FunctionId, &'a Function>,
    /// The line in evaluation, for errors.
    pub(crate) line: Shared<usize>,
}

struct Site<'a> {
    s: &'a Specializer<'a>,
    name: &'a str,
}

/// A parameter after `each` and unnamed lists are expanded.
struct Bound<'a> {
    ty: TypeId,
    pattern: Option<&'a Pattern>,
}

enum Operand {
    Known(Value),
    Load(usize, i16),
    Defer(CellOperator, usize, usize),
}

#[derive(Default)]
struct Builder {
    scope: Scope,
    steps: Vec<Step>,
    lines: Vec<usize>,
    vars: usize,
}

impl Builder {
    fn define(&mut self, step: Step) -> usize {
        self.steps.push(step);
        self.vars += 1;
        self.vars - 1
    }

    fn bind(&mut self, name: Word, step: Step) {
        let var = self.define(step);
        self.scope.set(name, Value::Var(var));
    }
}

impl Specializer<'_> {
    pub(crate) fn libfunc(&self, name: &str, long: &LongId) -> Spec<Libfunc> {
        let one = Site { s: self, name };
        let generic = long.generic.as_str();
        let Some(op) = self.descriptions.operations.get(generic) else {
            return Err(RegistryError::Unsupported(generic.to_owned(), name.to_owned()));
        };
        let mut lf = one.operation(op, long)?.ok_or_else(|| one.error("`only` in an operation"))?;
        for ((profile, id), op) in &self.descriptions.variants {
            if *id == generic
                && let Some(v) = one.operation(op, long)?
            {
                lf.compact.push((*profile, v.ap, v.code));
            }
        }
        Ok(lf)
    }
}

impl Site<'_> {
    fn error(&self, why: impl Into<String>) -> RegistryError {
        RegistryError::Specialization(self.name.to_owned(), why.into())
    }

    fn bad<T>(&self, why: &str) -> Spec<T> {
        Err(self.error(why))
    }

    /// `None` if the description applies to other arguments only.
    fn operation(&self, op: &Operation, long: &LongId) -> Spec<Option<Libfunc>> {
        let mut scope = self.generics(&op.generics, &long.args)?;
        let mut params = Vec::new();
        for (line, clause) in &op.clauses {
            self.s.line.set(*line);
            match clause {
                Clause::Let(name, e) => {
                    let value = self.eval(&scope, e)?;
                    scope.set(name, value);
                }
                Clause::Need(condition, message) => {
                    if !self.truth(&scope, condition)? {
                        return match self.eval(&scope, message)? {
                            Value::Text(why) => self.bad(why),
                            _ => self.bad("unmet requirement"),
                        };
                    }
                }
                Clause::Only(condition) => {
                    if !self.truth(&scope, condition)? {
                        return Ok(None);
                    }
                }
                Clause::In(list) => {
                    list.iter().try_for_each(|p| self.param(&mut scope, p, &mut params))?;
                }
            }
        }
        // One entry per branch, with the index of an `each` in scope.
        let mut branches = Vec::new();
        for branch in &op.branches {
            self.s.line.set(branch.line);
            for scope in self.each(&scope, &branch.each)? {
                branches.push((scope, branch));
            }
        }
        let falls = !op.no_fallthrough && !branches.is_empty();
        let mut lf = Libfunc {
            generic: long.generic.clone(),
            args: long.args.clone(),
            sig: Signature {
                params: params.iter().map(|p| p.ty).collect(),
                branches: Vec::with_capacity(branches.len()),
                fallthrough: falls.then_some(0),
            },
            ap: Vec::with_capacity(branches.len()),
            price: Vec::with_capacity(branches.len()),
            code: Code::Reuse(vec![]),
            compact: vec![],
        };
        for (scope, branch) in &branches {
            self.s.line.set(branch.line);
            let vars = self.results(scope, branch)?;
            let rule = self.ap_rule(&self.sequence(scope, &branch.ap)?)?;
            let new_vars = self.truth(scope, &branch.new_vars)?;
            let ap_change = match rule {
                ApRule::Fixed(LibApChange::Unknown) => SierraApChange::Unknown,
                ApRule::Fixed(LibApChange::FromMetadata) => SierraApChange::BranchAlign,
                ApRule::Fixed(LibApChange::FunctionCall(f)) => SierraApChange::FunctionCall(f),
                _ => SierraApChange::Known(new_vars),
            };
            lf.sig.branches.push(BranchSig { vars, ap_change });
            lf.ap.push(rule);
            lf.price.push(self.price(scope, &branch.cost)?);
        }
        let code = match &op.body {
            Body::Native(name, args) => {
                lf.code = Code::Native(self.native(name, self.sequence(&scope, args)?)?);
                return Ok(Some(lf));
            }
            Body::Code(guard, code) => match guard {
                Some(guard) if !self.truth(&scope, guard)? => None,
                _ => Some(code),
            },
            Body::Reuse => None,
        };
        lf.code = if let Some(code) = code {
            Code::Template(self.template(scope, &params, &branches, falls, code)?)
        } else {
            let cells = self.argument_cells(scope, &params);
            let outputs = branches
                .iter()
                .map(|(scope, branch)| {
                    self.s.line.set(branch.line);
                    self.outputs(scope, &cells, branch, |v| match v {
                        Value::Cell(cell) => Some(cell),
                        _ => None,
                    })
                })
                .collect::<Spec<_>>()?;
            Code::Reuse(outputs)
        };
        Ok(Some(lf))
    }

    fn template(
        &self,
        scope: Scope,
        params: &[Bound<'_>],
        branches: &[(Scope, &syntax::Branch)],
        falls: bool,
        code: &Block,
    ) -> Spec<Template> {
        let mut b = Builder { scope, ..Builder::default() };
        let inputs = self.inputs(&mut b, params)?;
        self.block(&mut b, code)?;
        let mut exits = Vec::with_capacity(branches.len());
        for (i, (scope, branch)) in branches.iter().enumerate() {
            self.s.line.set(branch.line);
            let label = if falls && i == 0 { "Fallthrough" } else { branch.label };
            // The branch's own index is visible with the code's variables.
            let outputs = self.outputs(scope, &b.scope, branch, |v| match v {
                Value::Var(var) => Some(var),
                _ => None,
            })?;
            exits.push((label, outputs));
        }
        Ok(Template { inputs, steps: b.steps, lines: b.lines, exits })
    }

    /// The output types of a branch with their reference kinds.
    fn results(&self, scope: &Scope, branch: &syntax::Branch) -> Spec<Vec<OutVar>> {
        let mut vars = Vec::new();
        for output in &branch.outputs {
            for scope in self.each(scope, &output.each)? {
                let ty = self.ty(&scope, &output.ty)?;
                let Value::Reference(reference) = self.eval(&scope, &output.reference)? else {
                    return self.bad("expected a reference kind");
                };
                vars.push(OutVar { ty, reference });
            }
        }
        Ok(vars)
    }

    fn generics(&self, kinds: &[(GenericKind, Word)], args: &[GenericArg]) -> Spec<Scope> {
        let mut scope = Scope::default();
        let mut args = args.iter();
        for (kind, name) in kinds {
            if *kind == GenericKind::Rest {
                let rest = args.by_ref().map(|a| self.generic(a)).collect::<Spec<_>>()?;
                scope.set(name, Value::List(rest));
                break;
            }
            let arg = args.next().ok_or_else(|| self.error("wrong number of generic arguments"))?;
            let value = self.generic(arg)?;
            match (kind, &value) {
                (GenericKind::Type, Value::Type(t)) => drop(self.entry(*t)?),
                (GenericKind::Function, Value::Function(f)) => drop(self.function(*f)?),
                (GenericKind::Integer, Value::Int(_)) => {}
                _ => return self.bad("unexpected generic argument"),
            }
            scope.set(name, value);
        }
        if args.next().is_some() {
            return self.bad("wrong number of generic arguments");
        }
        Ok(scope)
    }

    fn generic(&self, arg: &GenericArg) -> Spec<Value> {
        Ok(match arg {
            GenericArg::Type(t) => Value::Type(*t),
            GenericArg::Value(v) => Value::Int(v.clone()),
            GenericArg::UserType(u) => Value::User(u.clone()),
            GenericArg::UserFunc(f) => Value::Function(*f),
            GenericArg::Libfunc(_) => return self.bad("unsupported generic argument"),
        })
    }

    fn param<'p>(&self, scope: &mut Scope, param: &'p Param, out: &mut Vec<Bound<'p>>) -> Spec<()> {
        match param {
            Param::Unnamed(types) => {
                for v in self.list(scope, types)? {
                    out.push(Bound { ty: self.as_type(&v)?, pattern: None });
                }
            }
            Param::Named { each, pattern, ty } => {
                let elements = match each {
                    None => vec![scope.clone()],
                    Some((name, list)) => {
                        // Every element adds its cells to one list.
                        if let Pattern::Whole(cells, _) = pattern {
                            scope.set(cells, Value::List(vec![]));
                        }
                        let list = self.list(scope, list)?;
                        list.into_iter().map(|v| scope.with(name, v)).collect()
                    }
                };
                for scope in elements {
                    out.push(Bound { ty: self.ty(&scope, ty)?, pattern: Some(pattern) });
                }
            }
        }
        Ok(())
    }

    /// The scope once, or once per list index.
    fn each(&self, scope: &Scope, binder: &Binder) -> Spec<Vec<Scope>> {
        let Some((name, list)) = binder else { return Ok(vec![scope.clone()]) };
        let n = self.list(scope, list)?.len();
        Ok((0..n).map(|i| scope.with(name, i.into())).collect())
    }

    fn outputs<T>(
        &self,
        local: &Scope,
        code: &Scope,
        branch: &syntax::Branch,
        pick: impl Fn(Value) -> Option<T>,
    ) -> Spec<Vec<Vec<T>>> {
        let mut merged = code.clone();
        if let Some((name, _)) = &branch.each
            && let Some(index) = local.get(name)
        {
            merged.set(name, index.clone());
        }
        let mut out = Vec::new();
        for output in &branch.outputs {
            for scope in self.each(&merged, &output.each)? {
                let mut cells = Vec::new();
                flatten(self.eval(&scope, &output.cells)?, &mut cells);
                let cells = cells.into_iter().map(&pick).collect::<Option<_>>();
                out.push(cells.ok_or_else(|| self.error("an output has no cell"))?);
            }
        }
        Ok(out)
    }

    /// Without code, names stand for the cells of the arguments.
    fn argument_cells(&self, mut scope: Scope, params: &[Bound<'_>]) -> Scope {
        let mut all = Vec::new();
        for (i, param) in params.iter().enumerate() {
            let cells: Vec<_> = (0..self.size(param.ty).unwrap_or(0))
                .map(|j| Value::Cell(Cell::Arg(i, j)))
                .collect();
            all.extend(cells.iter().cloned());
            match param.pattern {
                None => {}
                Some(Pattern::Whole(name, _)) => scope.set(name, Value::List(cells)),
                Some(Pattern::Cells(names)) => {
                    for ((name, _), cell) in names.iter().zip(cells) {
                        scope.set(name, cell);
                    }
                }
            }
        }
        scope.set("all", Value::List(all));
        scope
    }

    // Prices and `ap` changes ---------------------------------------------------------------------

    fn ap_rule(&self, values: &[Value]) -> Spec<ApRule> {
        use LibApChange as L;
        let count = |v: &BigInt| v.to_usize().ok_or_else(|| self.error("ap change out of range"));
        Ok(ApRule::Fixed(match values {
            [Value::Int(n)] => L::Known(count(n)?),
            [Value::Text("@unknown")] => L::Unknown,
            [Value::Text("@enable")] => L::EnableApTracking,
            [Value::Text("@disable")] => L::DisableApTracking,
            [Value::Text("@align")] => L::FromMetadata,
            [Value::Text("@finalize")] => L::FinalizeLocals,
            [Value::Text("@local"), Value::Int(n)] => L::AtLocalsFinalization(count(n)?),
            [Value::Text("@call"), Value::Function(f)] => L::FunctionCall(*f),
            [Value::Text("@tokens")] => return Ok(ApRule::Tokens),
            [Value::Text("@withdraw"), Value::Int(failed), Value::Bool(table)] => {
                return Ok(ApRule::Withdraw { failed: count(failed)?, table: *table });
            }
            _ => return self.bad("malformed ap change"),
        }))
    }

    fn price(&self, scope: &Scope, words: &[Expr]) -> Spec<BranchCost> {
        let mut words = words.iter();
        let Some(first) = words.next() else { return self.bad("missing price") };
        let args = words.as_slice();
        let number = |e: &Expr| match self.eval(scope, e)? {
            Value::Int(n) => n.to_i64().ok_or_else(|| self.error("price out of range")),
            _ => self.bad("expected a number"),
        };
        let entry = |e: &Expr| match self.eval(scope, e)? {
            Value::Function(f) => Ok(self.function(f)?.entry),
            _ => self.bad("expected a function"),
        };
        let flag = |e: &Expr| match self.eval(scope, e)? {
            Value::Bool(b) => Ok(b),
            _ => self.bad("expected a flag"),
        };
        Ok(match (first, args) {
            (Expr::Text("@call"), [steps, f]) => {
                let fixed = ConstCost { steps: number(steps)?, ..ConstCost::default() };
                BranchCost::Function(fixed, entry(f)?)
            }
            (Expr::Text("@refund"), [f]) => BranchCost::Refund(entry(f)?),
            (Expr::Text("@align"), []) => BranchCost::BranchAlign,
            (Expr::Text("@withdraw"), [success, table]) => {
                BranchCost::Withdraw(flag(success)?, flag(table)?)
            }
            (Expr::Text("@redeposit"), []) => BranchCost::Redeposit,
            (Expr::Text("@unspent"), []) => BranchCost::Unspent,
            (steps, pairs) => {
                let mut fixed = ConstCost { steps: number(steps)?, ..ConstCost::default() };
                let mut tokens = Vec::new();
                for pair in pairs.chunks(2) {
                    let [Expr::Name(resource), count] = pair else {
                        return self.bad("malformed price");
                    };
                    let count = number(count)?;
                    tokens.push((
                        match *resource {
                            "hole" => {
                                fixed.holes += count;
                                continue;
                            }
                            "rc" => {
                                fixed.range_checks += count;
                                continue;
                            }
                            "rc96" => {
                                fixed.range_checks96 += count;
                                continue;
                            }
                            "pedersen" => Token::Pedersen,
                            "poseidon" => Token::Poseidon,
                            "bitwise" => Token::Bitwise,
                            "ecop" => Token::EcOp,
                            "addmod" => Token::AddMod,
                            "mulmod" => Token::MulMod,
                            "blake" => Token::Blake,
                            _ => return self.bad("unknown resource"),
                        },
                        count,
                    ));
                }
                BranchCost::regular(fixed, tokens)
            }
        })
    }

    fn native(&self, name: &str, args: Vec<Value>) -> Spec<Native> {
        let mut args = args.into_iter();
        let mut next = || args.next().ok_or_else(|| self.error("missing algorithm argument"));
        let size = |v: Value| match v {
            Value::Int(n) => n.to_usize().ok_or_else(|| self.error("size out of range")),
            _ => self.bad("expected a size"),
        };
        let sizes = |v: Value| match v {
            Value::List(vs) => vs.into_iter().map(size).collect::<Spec<Vec<_>>>(),
            _ => self.bad("expected sizes"),
        };
        let flag = |v: Value| match v {
            Value::Bool(b) => Ok(b),
            _ => self.bad("expected a flag"),
        };
        let out = match name {
            "store_temp" => Native::StoreTemp(size(next()?)?),
            "store_local" => Native::StoreLocal,
            "alloc_local" => Native::AllocLocal(size(next()?)?),
            "finalize_locals" => Native::FinalizeLocals,
            "branch_align" => Native::BranchAlign,
            "call" => match next()? {
                Value::Function(f) => Native::Call(f, flag(next()?)?),
                _ => return self.bad("expected a function"),
            },
            "enum_match" => Native::EnumMatch(sizes(next()?)?),
            "boxed_enum" => Native::BoxedEnum(sizes(next()?)?),
            "enum_search" => Native::EnumSearch {
                boxed: flag(next()?)?,
                sizes: sizes(next()?)?,
                deltas: sizes(next()?)?,
            },
            "boxed_struct" => Native::BoxedStruct(sizes(next()?)?),
            "unbox" => Native::Unbox(size(next()?)?),
            "local_box" => Native::LocalBox,
            "const_box" => Native::ConstBox(size(next()?)?, self.as_type(&next()?)?),
            "withdraw_gas" => Native::WithdrawGas(flag(next()?)?),
            "redeposit_gas" => Native::RedepositGas { query: flag(next()?)? },
            "builtin_costs" => Native::BuiltinCosts,
            "dict_squash" => Native::DictSquash,
            "blake" => Native::Blake(flag(next()?)?),
            "circuit_descriptor" => Native::CircuitDescriptor {
                circuit: self.as_type(&next()?)?,
                adds: size(next()?)?,
                muls: size(next()?)?,
                table: match next()? {
                    Value::List(vs) => vs.into_iter().map(|v| self.int(v)).collect::<Spec<_>>()?,
                    _ => return self.bad("expected a table"),
                },
            },
            _ => return self.bad("unknown algorithm"),
        };
        if args.next().is_some() { self.bad("extra algorithm argument") } else { Ok(out) }
    }

    // Values --------------------------------------------------------------------------------------

    fn entry(&self, t: TypeId) -> Spec<&TypeEntry> {
        self.s.registry.ty(t).ok_or_else(|| self.error("unknown type argument"))
    }

    fn function(&self, f: FunctionId) -> Spec<&Function> {
        self.s.functions.get(&f).copied().ok_or_else(|| self.error("unknown function"))
    }

    fn size(&self, t: TypeId) -> Spec<usize> {
        self.s.registry.type_size(t).ok_or_else(|| self.error("unsized type"))
    }

    fn range(&self, t: TypeId) -> Spec<Range> {
        self.s.registry.type_range(t).ok_or_else(|| self.error("not a numeric type"))
    }

    fn int(&self, v: Value) -> Spec<BigInt> {
        if let Value::Int(n) = v { Ok(n) } else { self.bad("expected an integer") }
    }

    fn as_type(&self, v: &Value) -> Spec<TypeId> {
        if let Value::Type(t) = v { Ok(*t) } else { self.bad("expected a type") }
    }

    fn ty(&self, scope: &Scope, e: &Expr) -> Spec<TypeId> {
        self.as_type(&self.eval(scope, e)?)
    }

    fn truth(&self, scope: &Scope, e: &Expr) -> Spec<bool> {
        match self.eval(scope, e)? {
            Value::Bool(b) => Ok(b),
            _ => self.bad("expected a condition"),
        }
    }

    fn list(&self, scope: &Scope, e: &Expr) -> Spec<Vec<Value>> {
        match self.eval(scope, e)? {
            Value::List(vs) => Ok(vs),
            _ => self.bad("expected a list"),
        }
    }

    /// Evaluates arguments, splicing the lists marked with `*`.
    fn sequence(&self, scope: &Scope, es: &[Expr]) -> Spec<Vec<Value>> {
        let mut out = Vec::with_capacity(es.len());
        for e in es {
            match e {
                Expr::Splat(list) => out.extend(self.list(scope, list)?),
                _ => out.push(self.eval(scope, e)?),
            }
        }
        Ok(out)
    }

    fn eval(&self, scope: &Scope, e: &Expr) -> Spec<Value> {
        Ok(match e {
            Expr::Int(n) => Value::Int(n.clone()),
            Expr::Text(s) => Value::Text(s),
            Expr::Tag(t) => match self.s.descriptions.tags.get(t) {
                Some(id) => Value::User(id.clone()),
                None => return self.bad("unknown tag"),
            },
            Expr::List(es) => Value::List(self.sequence(scope, es)?),
            Expr::Splat(_) => return self.bad("misplaced `*`"),
            Expr::Negate(e) => Value::Int(-self.int(self.eval(scope, e)?)?),
            Expr::Not(e) => Value::Bool(!self.truth(scope, e)?),
            Expr::Index(list, index) => {
                let list = self.list(scope, list)?;
                let index = self.int(self.eval(scope, index)?)?.to_usize();
                let item = index.and_then(|i| list.into_iter().nth(i));
                item.ok_or_else(|| self.error("index out of range"))?
            }
            Expr::Infix(op, a, b) => self.infix(scope, *op, a, b)?,
            Expr::Name(name) => match scope.get(name) {
                Some(v) => v.clone(),
                None => self.global(name)?,
            },
            Expr::Call(name, args) => self.call(scope, name, args)?,
        })
    }

    fn infix(&self, scope: &Scope, op: Infix, a: &Expr, b: &Expr) -> Spec<Value> {
        match op {
            Infix::And => {
                return Ok(Value::Bool(self.truth(scope, a)? && self.truth(scope, b)?));
            }
            Infix::Or => {
                return Ok(Value::Bool(self.truth(scope, a)? || self.truth(scope, b)?));
            }
            _ => {}
        }
        let (a, b) = (self.eval(scope, a)?, self.eval(scope, b)?);
        match op {
            Infix::Eq => return Ok(Value::Bool(a == b)),
            Infix::Ne => return Ok(Value::Bool(a != b)),
            _ => {}
        }
        let (a, b) = (self.int(a)?, self.int(b)?);
        if matches!(op, Infix::Div | Infix::Rem) && b.is_zero() {
            return self.bad("division by zero");
        }
        // Division rounds down.
        let floor = |a: &BigInt, b: &BigInt| {
            let q = a / b;
            if (a % b).is_zero() || a.is_negative() == b.is_negative() { q } else { q - 1 }
        };
        Ok(match op {
            Infix::Add => Value::Int(a + b),
            Infix::Sub => Value::Int(a - b),
            Infix::Mul => Value::Int(a * b),
            Infix::Div => Value::Int(floor(&a, &b)),
            Infix::Rem => {
                let q = floor(&a, &b);
                Value::Int(a - q * b)
            }
            Infix::Pow => {
                let exponent =
                    b.to_u32().filter(|e| *e <= 512).ok_or_else(|| self.error("bad exponent"))?;
                Value::Int(a.pow(exponent))
            }
            Infix::Lt => Value::Bool(a < b),
            Infix::Gt => Value::Bool(a > b),
            Infix::Le => Value::Bool(a <= b),
            _ => Value::Bool(a >= b),
        })
    }

    /// A name that nothing in scope binds.
    fn global(&self, name: &str) -> Spec<Value> {
        if let Some((params, body)) = self.s.descriptions.functions.get(name)
            && params.is_empty()
        {
            return self.eval(&Scope::default(), body);
        }
        Ok(match name {
            "true" => Value::Bool(true),
            "false" => Value::Bool(false),
            "none" => Value::Reference(RefInfo::ZeroSized),
            "cells" => Value::Reference(RefInfo::SimpleDerefs),
            "local" => Value::Reference(RefInfo::NewLocalVar),
            "const" => Value::Reference(RefInfo::Deferred(DeferredKind::Const)),
            "add" => Value::Reference(RefInfo::Deferred(DeferredKind::AddConst)),
            "gen" => Value::Reference(RefInfo::Deferred(DeferredKind::Generic)),
            _ => return self.concrete(name, vec![]),
        })
    }

    /// The declared type with this generic id and these arguments.
    fn concrete(&self, generic: &str, args: Vec<Value>) -> Spec<Value> {
        let args = args
            .into_iter()
            .map(|v| {
                Ok(match v {
                    Value::Type(t) => GenericArg::Type(t),
                    Value::Int(n) => GenericArg::Value(n),
                    Value::User(u) => GenericArg::UserType(u),
                    Value::Function(f) => GenericArg::UserFunc(f),
                    _ => return self.bad("invalid type argument"),
                })
            })
            .collect::<Spec<_>>()?;
        let long = LongId { generic: generic.to_owned(), args };
        match self.s.registry.declared(&long) {
            Some(t) => Ok(Value::Type(t)),
            None => {
                Err(RegistryError::MissingDeclaration(format!("{}: {generic}", self.name), long))
            }
        }
    }

    fn call(&self, scope: &Scope, name: Word, args: &[Expr]) -> Spec<Value> {
        match (name, args) {
            ("if", [condition, yes, no]) => {
                return self.eval(scope, if self.truth(scope, condition)? { yes } else { no });
            }
            ("map", [Expr::Name(x), list, body]) => {
                let list = self.list(scope, list)?;
                let out = list.into_iter().map(|v| self.eval(&scope.with(x, v), body));
                return Ok(Value::List(out.collect::<Spec<_>>()?));
            }
            ("filter", [Expr::Name(x), list, body]) => {
                let mut out = Vec::new();
                for v in self.list(scope, list)? {
                    if self.truth(&scope.with(x, v.clone()), body)? {
                        out.push(v);
                    }
                }
                return Ok(Value::List(out));
            }
            _ => {}
        }
        let args = self.sequence(scope, args)?;
        if let Some((params, body)) = self.s.descriptions.functions.get(name) {
            if params.len() != args.len() {
                return self.bad("wrong number of arguments");
            }
            return self.eval(&Scope(params.iter().copied().zip(args).collect()), body);
        }
        match args.as_slice() {
            [Value::Type(t)] => {
                if let Some(v) = self.type_property(name, *t)? {
                    return Ok(v);
                }
            }
            [Value::Function(f)] if name == "params" => {
                return Ok(types(&self.function(*f)?.param_types));
            }
            [Value::Function(f)] if name == "rets" => {
                return Ok(types(&self.function(*f)?.ret_types));
            }
            [Value::Type(t), Value::Text(wrapper)] if name == "is" => {
                return Ok(Value::Bool(match self.entry(*t)?.core {
                    CoreType::NonZero(_) => *wrapper == "NonZero",
                    CoreType::Snapshot(_) => *wrapper == "Snapshot",
                    CoreType::Box(_) => *wrapper == "Box",
                    CoreType::BoundedInt(..) => *wrapper == "BoundedInt",
                    CoreType::Const(..) => *wrapper == "Const",
                    _ => false,
                }));
            }
            [Value::Type(circuit), Value::Type(gate)] if name == "circuit_offset" => {
                let position = self.circuit(*circuit)?.positions.get(gate);
                let position = position.ok_or_else(|| self.error("gate is not in the circuit"))?;
                return Ok((4 * position).into());
            }
            _ => {
                if let Some(v) = self.arithmetic(name, &args)? {
                    return Ok(v);
                }
            }
        }
        if name == "is_type" {
            return Ok(Value::Bool(false));
        }
        self.concrete(name, args)
    }

    fn circuit(&self, t: TypeId) -> Spec<&crate::registry::Layout> {
        self.s.registry.circuit(t).ok_or_else(|| self.error("not a declared circuit"))
    }

    fn type_property(&self, name: &str, t: TypeId) -> Spec<Option<Value>> {
        let entry = || self.entry(t);
        let known = |v| Ok(Some(v));
        match name {
            "lo" => known(Value::Int(self.range(t)?.lower)),
            "up" => known(Value::Int(self.range(t)?.upper)),
            "size" => known(self.size(t)?.into()),
            "dup" => known(Value::Bool(entry()?.info.duplicatable)),
            "droppable" => known(Value::Bool(entry()?.info.droppable)),
            "storable" => known(Value::Bool(entry()?.info.storable)),
            "zst" => known(Value::Bool(entry()?.info.zero_sized)),
            "is_type" => known(Value::Bool(self.s.registry.ty(t).is_some())),
            "is_int" => {
                known(Value::Bool(matches!(entry()?.core, CoreType::Uint(_) | CoreType::Sint(_))))
            }
            "inner" => match &entry()?.core {
                CoreType::NonZero(u)
                | CoreType::Snapshot(u)
                | CoreType::Box(u)
                | CoreType::Const(u, _) => known(Value::Type(*u)),
                _ => self.bad("not a const type"),
            },
            "members" => match &entry()?.core {
                CoreType::Struct(ts) => known(types(ts)),
                _ => self.bad("not a struct"),
            },
            "variants" => match &entry()?.core {
                CoreType::Enum(ts) => known(types(ts)),
                _ => self.bad("not an enum"),
            },
            "function" => match entry()?.core {
                CoreType::Coupon(f) => {
                    self.function(f)?;
                    known(Value::Function(f))
                }
                _ => self.bad("expected a coupon for a declared function"),
            },
            "values" => {
                let cells = self.s.registry.const_values(t).map_err(|e| self.error(e))?;
                known(Value::List(cells.into_iter().map(Value::Int).collect()))
            }
            "circuit_inputs" => known(self.circuit(t)?.input_end().into()),
            "circuit_cells" => known(self.circuit(t)?.cells().into()),
            "circuit_adds" => known(self.circuit(t)?.adds.len().into()),
            "circuit_muls" => known(self.circuit(t)?.muls.len().into()),
            "circuit_table" => {
                known(Value::List(self.circuit(t)?.descriptor().map(Value::from).collect()))
            }
            _ => Ok(None),
        }
    }

    fn arithmetic(&self, name: &str, args: &[Value]) -> Spec<Option<Value>> {
        let small = |n: &BigInt| n.to_usize().ok_or_else(|| self.error("number out of range"));
        let ints =
            |vs: &[Value]| {
                vs.iter()
                    .map(|v| {
                        if let Value::Int(n) = v { Ok(n.clone()) } else { self.bad("not a number") }
                    })
                    .collect::<Spec<Vec<_>>>()
            };
        Ok(Some(match (name, args) {
            ("error", [Value::Text(why)]) => return self.bad(why),
            ("min" | "max", [_, ..]) => {
                let ns = ints(args)?;
                let best = if name == "min" { ns.into_iter().min() } else { ns.into_iter().max() };
                best.map_or(Value::Bool(false), Value::Int)
            }
            ("sum", [Value::List(vs)]) => Value::Int(ints(vs)?.into_iter().sum()),
            ("count", [Value::List(vs)]) => vs.len().into(),
            ("range", [Value::Int(n)]) => Value::List((0..small(n)?).map(Value::from).collect()),
            ("slice", [Value::List(vs), Value::Int(from), Value::Int(n)]) => {
                let from = small(from)?;
                let cut = small(n)?.checked_add(from).and_then(|to| vs.get(from..to));
                Value::List(cut.ok_or_else(|| self.error("slice out of range"))?.to_vec())
            }
            ("ceil_sqrt", [Value::Int(n)]) if !n.is_negative() => {
                let s = n.sqrt();
                Value::Int(if &s * &s == *n { s } else { s + BigInt::one() })
            }
            ("ascii", [Value::Text(s)]) => {
                Value::Int(BigInt::from(BigUint::from_bytes_be(s.as_bytes())))
            }
            ("imm", [Value::Int(n)]) => Value::Cell(Cell::Imm(n.clone())),
            ("same", [Value::Int(n)]) => Value::Reference(RefInfo::SameAsParam(small(n)?)),
            ("part_of", [Value::Int(n)]) => Value::Reference(RefInfo::PartialParam(small(n)?)),
            ("tmp", [Value::Int(n)]) => Value::Reference(RefInfo::NewTempVar(small(n)?)),
            ("selector", [Value::Int(n), Value::Int(i)]) => {
                variant_selector(small(n)?, small(i)?).into()
            }
            ("search_depths", [Value::Int(n), Value::Bool(boxed)]) => Value::List(
                match_ap_deltas(*boxed, small(n)?).into_iter().map(Value::from).collect(),
            ),
            _ => return Ok(None),
        }))
    }

    // Code ----------------------------------------------------------------------------------------

    fn inputs(&self, b: &mut Builder, params: &[Bound<'_>]) -> Spec<Vec<Vec<Input>>> {
        let mut out = Vec::with_capacity(params.len());
        for param in params {
            let mut modes = Vec::new();
            let mut single = |b: &mut Builder, name, mode: &Mode| {
                modes.push(match mode {
                    Mode::DerefOrImm => Input::DerefOrImm,
                    Mode::Buffer(slack) => {
                        let slack = self.int(self.eval(&b.scope, slack)?)?.to_i64();
                        Input::Buffer(slack.ok_or_else(|| self.error("slack out of range"))?)
                    }
                    _ => Input::Deref,
                });
                b.scope.set(name, Value::Var(b.vars));
                b.vars += 1;
                Ok(())
            };
            match param.pattern {
                None => return self.bad("code cannot use an unnamed parameter"),
                Some(Pattern::Whole(name, mode @ (Mode::AllDeref | Mode::AllRaw))) => {
                    let n = self.size(param.ty)?;
                    let input =
                        if matches!(mode, Mode::AllRaw) { Input::Raw } else { Input::Deref };
                    let mut vars = match b.scope.get(name) {
                        Some(Value::List(vs)) => vs.clone(),
                        _ => vec![],
                    };
                    vars.extend((b.vars..b.vars + n).map(Value::Var));
                    b.vars += n;
                    b.scope.set(name, Value::List(vars));
                    modes = vec![input; n];
                }
                Some(Pattern::Whole(name, mode)) => single(b, name, mode)?,
                Some(Pattern::Cells(cells)) => {
                    for (name, mode) in cells {
                        single(b, name, mode)?;
                    }
                }
            }
            out.push(modes);
        }
        Ok(out)
    }

    fn block(&self, b: &mut Builder, code: &Block) -> Spec<()> {
        for (line, statement) in code {
            self.s.line.set(*line);
            self.statement(b, statement)?;
            b.lines.resize(b.steps.len(), *line);
        }
        Ok(())
    }

    /// The right-hand side of a statement, before any code for it.
    fn operand(&self, b: &mut Builder, e: &Expr) -> Spec<Operand> {
        let is_var = |b: &Builder, e: &Expr| {
            matches!(e, Expr::Name(_) | Expr::Index(..))
                && matches!(self.eval(&b.scope, e), Ok(Value::Var(_)))
        };
        if let Expr::Infix(op, x, y) = e
            && (is_var(b, x) || is_var(b, y))
        {
            let op = match op {
                Infix::Add => CellOperator::Add,
                Infix::Sub => CellOperator::Sub,
                Infix::Mul => CellOperator::Mul,
                Infix::Div => CellOperator::Div,
                _ => return self.bad("no such operation on variables"),
            };
            return Ok(Operand::Defer(op, self.var(b, x)?, self.var(b, y)?));
        }
        if let Expr::Index(p, k) = e
            && let Ok(Value::Var(p)) = self.eval(&b.scope, p)
        {
            let k = self.int(self.eval(&b.scope, k)?)?.to_i16();
            return Ok(Operand::Load(p, k.ok_or_else(|| self.error("offset out of range"))?));
        }
        self.eval(&b.scope, e).map(Operand::Known)
    }

    /// The variable that holds an expression. Constants and deferred expressions get one.
    fn var(&self, b: &mut Builder, e: &Expr) -> Spec<usize> {
        Ok(match self.operand(b, e)? {
            Operand::Known(Value::Var(v)) => v,
            Operand::Known(Value::Int(n)) => b.define(Step::Const(n)),
            Operand::Known(_) => return self.bad("expected a variable or a number"),
            Operand::Load(p, k) => b.define(Step::Load(p, k)),
            Operand::Defer(op, x, y) => b.define(Step::Defer(op, x, y)),
        })
    }

    /// Asserts `target == e`, where `e` was not evaluated yet.
    fn equate(&self, b: &mut Builder, target: usize, e: &Expr) -> Spec<()> {
        let step = if let Expr::Infix(..) = e
            && let Operand::Defer(op, x, y) = self.operand(b, e)?
        {
            Step::Assert(target, op, x, y)
        } else {
            Step::Equal(target, self.var(b, e)?)
        };
        b.steps.push(step);
        Ok(())
    }

    fn label(&self, b: &Builder, e: &Expr) -> Spec<Word> {
        match e {
            Expr::Name(name) if b.scope.get(name).is_none() => Ok(name),
            _ => match self.eval(&b.scope, e)? {
                Value::Text(label) => Ok(label),
                _ => self.bad("expected a label"),
            },
        }
    }

    fn named(&self, b: &mut Builder, list: &[(Word, Expr)]) -> Spec<Vec<(Word, usize)>> {
        list.iter().map(|(name, e)| Ok((*name, self.var(b, e)?))).collect()
    }

    fn statement(&self, b: &mut Builder, s: &Stmt) -> Spec<()> {
        match s {
            Stmt::Let(name, value) => match self.operand(b, value)? {
                Operand::Known(Value::Var(var)) => b.bind(name, Step::Copy(var)),
                Operand::Known(value) => b.scope.set(name, value),
                Operand::Load(pointer, at) => b.bind(name, Step::Load(pointer, at)),
                Operand::Defer(op, left, right) => b.bind(name, Step::Defer(op, left, right)),
            },
            Stmt::Allocate(names) => {
                for name in names {
                    b.bind(name, Step::Temp);
                }
            }
            Stmt::Store(name, value) => {
                // The old meaning of the name holds on the right-hand side. A constant or
                // deferred operand is formed before the cell is allocated.
                let cell = if let Operand::Defer(op, x, y) = self.operand(b, value)? {
                    let cell = b.define(Step::Temp);
                    b.steps.push(Step::Assert(cell, op, x, y));
                    cell
                } else {
                    let var = self.var(b, value)?;
                    let cell = b.define(Step::Temp);
                    b.steps.push(Step::Equal(cell, var));
                    cell
                };
                b.scope.set(name, Value::Var(cell));
            }
            Stmt::StoreUnlessCell(name, value) => {
                let var = self.var(b, value)?;
                b.bind(name, Step::TempUnlessCell(var));
            }
            Stmt::Equal(left, right) => {
                let left = self.var(b, left)?;
                self.equate(b, left, right)?;
            }
            Stmt::QmEqual(left, right) => {
                let (left, right) = (self.var(b, left)?, self.var(b, right)?);
                b.steps.push(Step::QmEqual(left, right));
            }
            Stmt::Put(buffer, values) => {
                let buffer = self.var(b, buffer)?;
                for value in values {
                    let value = self.var(b, value)?;
                    b.steps.push(Step::Write(buffer, value));
                }
            }
            Stmt::Get(buffer, names) => {
                let buffer = self.var(b, buffer)?;
                for name in names {
                    b.bind(name, Step::Read(buffer));
                }
            }
            Stmt::IfNonZero(condition, label) => {
                let condition = self.var(b, condition)?;
                let label = self.label(b, label)?;
                b.steps.push(Step::IfNonZero(condition, label));
            }
            Stmt::Goto(label) => b.steps.push(Step::Jump(self.label(b, label)?)),
            Stmt::At(label) => b.steps.push(Step::Label(self.label(b, label)?)),
            Stmt::Fail => b.steps.push(Step::Fail),
            Stmt::AdvanceAp(e) => {
                let n = self.int(self.eval(&b.scope, e)?)?.to_usize();
                b.steps.push(Step::AdvanceAp(n.ok_or_else(|| self.error("bad ap advance"))?));
            }
            Stmt::Hint(name, inputs, outputs) => {
                let inputs = self.named(b, inputs)?;
                let outputs = self.named(b, outputs)?;
                b.steps.push(Step::Hint(name, inputs, outputs));
            }
            Stmt::When(condition, yes, no) => {
                let taken = if self.truth(&b.scope, condition)? { yes } else { no };
                self.block(b, taken)?;
            }
            Stmt::Each(name, list, body) => {
                for v in self.list(&b.scope, list)? {
                    b.scope.set(name, v);
                    self.block(b, body)?;
                }
            }
            Stmt::Pad(body) => {
                let before = (std::mem::take(&mut b.steps), std::mem::take(&mut b.lines));
                self.block(b, body)?;
                let inside = std::mem::replace(&mut b.steps, before.0);
                b.lines = before.1;
                b.steps.push(Step::Pad(inside));
            }
            Stmt::Do(names, procedure, args) => self.expansion(b, names, procedure, args)?,
        }
        Ok(())
    }

    fn expansion(&self, b: &mut Builder, names: &[Word], name: &str, args: &[Expr]) -> Spec<()> {
        let Some(procedure) = self.s.descriptions.procedures.get(name) else {
            return self.bad("unknown procedure");
        };
        let results = if names.is_empty() { &[][..] } else { procedure.results.as_slice() };
        if procedure.params.len() != args.len() || results.len() != names.len() {
            return self.bad("wrong number of procedure arguments");
        }
        let mut scope = Scope::default();
        for (param, e) in procedure.params.iter().zip(args) {
            // An unbound capitalised name is a label.
            let value = match e {
                Expr::Name(label)
                    if label.starts_with(|c: char| c.is_ascii_uppercase())
                        && b.scope.get(label).is_none()
                        && !self.s.descriptions.functions.contains_key(label) =>
                {
                    Value::Text(label)
                }
                _ => self.eval(&b.scope, e)?,
            };
            scope.set(param, value);
        }
        let caller = std::mem::replace(&mut b.scope, scope);
        self.block(b, &procedure.body)?;
        let inner = std::mem::replace(&mut b.scope, caller);
        for (name, result) in names.iter().zip(results) {
            let value = inner.get(result).ok_or_else(|| self.error("procedure without result"))?;
            b.scope.set(name, value.clone());
        }
        Ok(())
    }
}

fn types(ts: &[TypeId]) -> Value {
    Value::List(ts.iter().copied().map(Value::Type).collect())
}

fn flatten(v: Value, out: &mut Vec<Value>) {
    match v {
        Value::List(vs) => vs.into_iter().for_each(|v| flatten(v, out)),
        v => out.push(v),
    }
}
