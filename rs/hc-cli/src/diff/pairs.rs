//! Are two functions the same Sierra, apart from numbers?
//!
//! Two programs number their statements, variables, types, operations and functions in their own
//! way. This module walks both programs in step and pairs these numbers. It stops at the first
//! place where the programs differ. Nothing here is a proof, and nothing here says that programs
//! that differ behave in another way.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::rc::Rc;

use anyhow::Result;
use hc_sierra::{
    GenericArg, Invocation, LibfuncId, LongId, Statement, TypeId, VarId, next_statement,
};
use num_bigint::BigUint;

use super::program::{Program, last, plain};

/// An operation that another compiler version calls differently. It takes the same values and
/// continues in the same way, but its machine code and its gas can differ.
pub(super) const RENAMED: [(&str, &str, &str); 3] = [
    ("enum_match", "enum_match_v2", ""),
    ("enum_snapshot_match", "enum_match_v2", "Snapshot"),
    ("enum_boxed_match", "enum_match_v2", "Box"),
];

/// What differs first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    /// Other parameters or results of the function.
    Signature,
    Operation,
    /// The same operation with another constant.
    Constant,
    /// The same operation on another type.
    Type,
    /// The same operation on other values.
    Operands,
    /// Another function is called.
    Call,
    /// Paths come together in one version only.
    Flow,
}

impl Kind {
    pub(super) const fn word(self) -> &'static str {
        match self {
            Self::Signature => "signature",
            Self::Operation => "operation",
            Self::Constant => "constant",
            Self::Type => "type",
            Self::Operands => "operands",
            Self::Call => "call",
            Self::Flow => "flow",
        }
    }
}

/// The first place where two functions differ, as a statement of each program.
#[derive(Clone, Debug)]
pub(super) struct Difference {
    pub(super) kind: Kind,
    pub(super) statements: (usize, usize),
    pub(super) texts: (String, String),
}

/// What differs between two parts, without a place.
type Mismatch = (Kind, String, String);
type Env = BTreeMap<VarId, VarId>;

/// Two operations that belong together.
#[derive(Debug, Default)]
struct Operations {
    types: Vec<(TypeId, TypeId)>,
    definitions: Vec<(TypeId, TypeId)>,
    calls: Vec<(usize, usize)>,
    /// The old and the new name if they are not equal.
    renamed: Option<(String, String)>,
    mismatch: Option<Mismatch>,
}

/// The bodies of two functions, without the functions that they call.
#[derive(Debug, Default)]
pub(super) struct Body {
    types: BTreeSet<(TypeId, TypeId)>,
    /// Statements of both calls, and the functions.
    pub(super) calls: Vec<((usize, usize), (usize, usize))>,
    renamed: BTreeSet<(String, String)>,
    /// Structs and enums that have the same name but other parts.
    definitions: BTreeSet<(TypeId, TypeId)>,
    pub(super) difference: Option<Difference>,
}

/// The answer for two functions with all functions that they call.
#[derive(Debug, Default)]
pub(super) struct Answer {
    /// Operations with another name in the other compiler version.
    pub(super) operations: BTreeSet<(String, String)>,
    /// Structs and enums with another name. No name of a type is in the machine code.
    pub(super) types: BTreeSet<(String, String)>,
    /// Structs and enums that have the same name but other parts. Code that only passes them on has no
    /// other difference.
    pub(super) definitions: BTreeSet<String>,
    /// The first difference of each function that has one.
    pub(super) differences: Vec<Found>,
}

/// Two functions, and a statement of each.
pub(super) type Spot = ((usize, usize), (usize, usize));

#[derive(Debug)]
pub(super) struct Found {
    /// The calls that lead to the function, from the outside in, and at the end the difference.
    pub(super) path: Vec<Spot>,
    pub(super) difference: Difference,
}

impl Answer {
    /// Whether nothing differs but names.
    pub(super) fn is_same(&self) -> bool {
        self.differences.is_empty() && self.definitions.is_empty()
    }
}

/// Compares parts of two programs, and remembers the answers.
pub(super) struct Pairs<'a> {
    pub(super) old: &'a Program,
    pub(super) new: &'a Program,
    operations: HashMap<(LibfuncId, LibfuncId), Rc<Operations>>,
    /// Types that are equal with everything in them, apart from the names of structs and enums.
    types: HashSet<(TypeId, TypeId)>,
    /// Types that are equal except for the parts of these structs and enums.
    defined: HashMap<(TypeId, TypeId), Vec<(TypeId, TypeId)>>,
    bodies: HashMap<(usize, usize), Rc<Body>>,
}

/// What two lists of generic arguments have in common.
#[derive(Default)]
struct Args<'a> {
    types: Vec<(TypeId, TypeId)>,
    calls: Vec<(usize, usize)>,
    names: Vec<(&'a BigUint, &'a BigUint)>,
}

impl<'a> Pairs<'a> {
    pub(super) fn new(old: &'a Program, new: &'a Program) -> Self {
        let (operations, types, defined, bodies) = Default::default();
        Self { old, new, operations, types, defined, bodies }
    }

    /// Pair two lists of arguments, or give the position of the first pair that cannot be equal.
    fn args(&self, old: &'a [GenericArg], new: &'a [GenericArg]) -> Result<Args<'a>, usize> {
        let mut out = Args::default();
        for (at, pair) in old.iter().zip(new).enumerate() {
            match pair {
                (GenericArg::Type(a), GenericArg::Type(b)) => out.types.push((*a, *b)),
                (GenericArg::UserType(a), GenericArg::UserType(b)) => out.names.push((a, b)),
                (GenericArg::UserFunc(a), GenericArg::UserFunc(b)) => {
                    out.calls.push((self.old.position(*a), self.new.position(*b)));
                }
                (GenericArg::Value(a), GenericArg::Value(b)) if a == b => {}
                // No operation of Cairo takes an operation, so there is nothing to compare further.
                _ => return Err(at),
            }
        }
        if old.len() == new.len() { Ok(out) } else { Err(old.len().min(new.len())) }
    }

    /// Two types with everything in them. The answer has the structs and enums that differ although
    /// they have the same name. A type can contain itself, so this goes on from new pairs only.
    fn types(&mut self, old: TypeId, new: TypeId) -> Result<Vec<(TypeId, TypeId)>, Mismatch> {
        if let Some(known) = self.defined.get(&(old, new)) {
            return Ok(known.clone());
        }
        let mut seen = HashSet::from([(old, new)]);
        let mut found = vec![];
        // With the closest struct or enum around a type that has the same name in both programs.
        let mut todo = VecDeque::from([(old, new, None)]);
        while let Some((a, b, around)) = todo.pop_front() {
            if self.types.contains(&(a, b)) {
                continue;
            }
            let (left, right) = (self.old.kind(a), self.new.kind(b));
            let name = |long: &'a LongId| match long.args.first() {
                Some(GenericArg::UserType(name)) => Some(name),
                _ => None,
            };
            let named = name(left).is_some() && name(left) == name(right);
            let around = if named { Some((a, b)) } else { around };
            let args = self.args(&left.args, &right.args);
            match (left.generic == right.generic, args, around) {
                (true, Ok(args), _) => {
                    let fresh = args.types.into_iter().filter(|pair| seen.insert(*pair));
                    todo.extend(fresh.map(|(a, b)| (a, b, around)));
                }
                (_, _, Some(outer)) => found.push(outer),
                _ => return Err(self.type_mismatch(a, b)),
            }
        }
        if found.is_empty() {
            self.types.extend(seen);
        } else {
            found.sort_unstable();
            found.dedup();
            self.defined.insert((old, new), found.clone());
        }
        Ok(found)
    }

    fn type_mismatch(&self, a: TypeId, b: TypeId) -> Mismatch {
        let constant = |long: &LongId| long.generic == "Const";
        let both = constant(self.old.kind(a)) && constant(self.new.kind(b));
        let (old, new) = (self.old.describe_type(a), self.new.describe_type(b));
        if old == new {
            // One value as two types, for example.
            return (Kind::Type, self.old.explain_type(a), self.new.explain_type(b));
        }
        (if both { Kind::Constant } else { Kind::Type }, old, new)
    }

    /// An operation of Cairo 2.22.0 under the name that it had before.
    fn before(program: &Program, id: LibfuncId) -> Option<(&'static str, TypeId)> {
        let long = program.operation(id);
        let [GenericArg::Type(ty)] = long.args[..] else { return None };
        let inner = program.kind(ty);
        let inside = match inner.args[..] {
            [GenericArg::Type(inside)] => Some(inside),
            _ => None,
        };
        let wrapped = RENAMED.iter().find(|(_, new, wrapper)| {
            *new == long.generic && *wrapper == inner.generic && inside.is_some()
        });
        let plain =
            RENAMED.iter().find(|(_, new, wrapper)| *new == long.generic && wrapper.is_empty());
        match (wrapped, inside) {
            (Some((old, _, _)), Some(inside)) => Some((old, inside)),
            _ => plain.map(|(old, _, _)| (*old, ty)),
        }
    }

    fn compare_operations(&mut self, old: LibfuncId, new: LibfuncId) -> Operations {
        let (left, right) = (self.old.operation(old), self.new.operation(new));
        let mut out = Operations::default();
        let both = |pairs: &Self| (pairs.old.describe(old), pairs.new.describe(new));
        if left.generic == right.generic {
            match self.args(&left.args, &right.args) {
                Ok(args) => (out.types, out.calls) = (args.types, args.calls),
                Err(at) => {
                    let value =
                        |long: &LongId| matches!(long.args.get(at), Some(GenericArg::Value(_)));
                    let kind =
                        if value(left) && value(right) { Kind::Constant } else { Kind::Type };
                    let (a, b) = both(self);
                    out.mismatch = Some((kind, a, b));
                    return out;
                }
            }
        } else {
            let plain = |long: &LongId| match long.args[..] {
                [GenericArg::Type(ty)] => Some((long.generic.clone(), ty)),
                _ => None,
            };
            let first = Self::before(self.old, old).map(|(name, ty)| (name.to_owned(), ty));
            let second = Self::before(self.new, new).map(|(name, ty)| (name.to_owned(), ty));
            match (first.or_else(|| plain(left)), second.or_else(|| plain(right))) {
                (Some((a, old)), Some((b, new))) if a == b => {
                    out.types.push((old, new));
                    out.renamed = Some((left.generic.clone(), right.generic.clone()));
                }
                _ => {
                    let (a, b) = both(self);
                    out.mismatch = Some((Kind::Operation, a, b));
                    return out;
                }
            }
        }
        for (a, b) in out.types.clone() {
            match self.types(a, b) {
                Ok(definitions) => out.definitions.extend(definitions),
                Err((kind, old, new)) => {
                    let named = |text: String, long: &LongId| match kind {
                        Kind::Constant => text,
                        _ => format!("{} of {text}", long.generic),
                    };
                    out.mismatch = Some((kind, named(old, left), named(new, right)));
                    break;
                }
            }
        }
        out
    }

    fn operations(&mut self, old: LibfuncId, new: LibfuncId) -> Rc<Operations> {
        if let Some(known) = self.operations.get(&(old, new)) {
            return Rc::clone(known);
        }
        let made = Rc::new(self.compare_operations(old, new));
        self.operations.insert((old, new), Rc::clone(&made));
        made
    }

    /// The bodies of two functions.
    pub(super) fn body(&mut self, old: usize, new: usize) -> Result<Rc<Body>> {
        if let Some(known) = self.bodies.get(&(old, new)) {
            return Ok(Rc::clone(known));
        }
        let made = Rc::new(self.walk(old, new)?);
        self.bodies.insert((old, new), Rc::clone(&made));
        Ok(made)
    }

    fn walk(&mut self, old: usize, new: usize) -> Result<Body> {
        let (left, right) = (self.old.function(old)?, self.new.function(new)?);
        let mut body = Body::default();
        let start = (left.entry, right.entry);
        let types = |f: &hc_sierra::Function| -> Vec<TypeId> {
            f.params.iter().map(|p| p.1).chain(f.ret_types.iter().copied()).collect()
        };
        let signature = |program: &Program, f: &hc_sierra::Function| {
            let list = |types: &[TypeId]| {
                types.iter().map(|id| program.describe_type(*id)).collect::<Vec<_>>().join(", ")
            };
            let params: Vec<TypeId> = f.params.iter().map(|p| p.1).collect();
            format!("({}) -> ({})", list(&params), list(&f.ret_types))
        };
        let pairs: Vec<_> = types(left).into_iter().zip(types(right)).collect();
        let lengths = left.params.len() == right.params.len()
            && left.ret_types.len() == right.ret_types.len();
        let mut bad = !lengths;
        for (a, b) in &pairs {
            match self.types(*a, *b) {
                Ok(definitions) => body.definitions.extend(definitions),
                Err(_) => bad = true,
            }
        }
        if bad {
            let texts = (signature(self.old, left), signature(self.new, right));
            body.difference = Some(Difference { kind: Kind::Signature, statements: start, texts });
            return Ok(body);
        }
        body.types.extend(pairs);
        let env: Env = left.params.iter().zip(&right.params).map(|(a, b)| (a.0, b.0)).collect();
        let mut step = Walk { seen: HashMap::new(), met: HashSet::new(), todo: vec![(start, env)] };
        while let Some((at, env)) = step.todo.pop() {
            if let Err((kind, a, b)) = self.step(&mut step, &mut body, at, env) {
                body.difference = Some(Difference { kind, statements: at, texts: (a, b) });
                break;
            }
        }
        Ok(body)
    }

    /// One statement of each program.
    fn step(
        &mut self,
        walk: &mut Walk,
        body: &mut Body,
        at: (usize, usize),
        env: Env,
    ) -> Result<(), Mismatch> {
        if let Some((new, before)) = walk.seen.get(&at.0) {
            let same = *new == at.1 && before.as_ref().is_none_or(|before| *before == env);
            return if same { Ok(()) } else { Err(flow()) };
        }
        if !walk.met.insert(at.1) {
            return Err(flow());
        }
        let join = self.old.is_join(at.0) || self.new.is_join(at.1);
        walk.seen.insert(at.0, (at.1, join.then(|| env.clone())));
        match (&self.old.sierra.statements[at.0], &self.new.sierra.statements[at.1]) {
            (Statement::Return(a), Statement::Return(b)) => paired(&env, a, b, "return"),
            (Statement::Invoke(a), Statement::Invoke(b)) => {
                self.invoke(walk, body, at, env, (a, b))
            }
            (a, b) => {
                let text = |program: &Program, statement: &Statement| match statement {
                    Statement::Invoke(call) => program.describe(call.libfunc),
                    Statement::Return(_) => "return".into(),
                };
                Err((Kind::Operation, text(self.old, a), text(self.new, b)))
            }
        }
    }

    fn invoke(
        &mut self,
        walk: &mut Walk,
        body: &mut Body,
        at: (usize, usize),
        mut env: Env,
        (a, b): (&Invocation, &Invocation),
    ) -> Result<(), Mismatch> {
        let found = self.operations(a.libfunc, b.libfunc);
        if let Some(mismatch) = &found.mismatch {
            return Err(mismatch.clone());
        }
        body.types.extend(&found.types);
        body.definitions.extend(&found.definitions);
        body.renamed.extend(found.renamed.clone());
        body.calls.extend(found.calls.iter().map(|call| (at, *call)));
        paired(&env, &a.args, &b.args, &self.old.describe(a.libfunc))?;
        for var in &a.args {
            env.remove(var);
        }
        let ways = |program: &Program, call: &Invocation| {
            let results: Vec<String> =
                call.branches.iter().map(|b| b.results.len().to_string()).collect();
            let name = program.describe(call.libfunc);
            match results.as_slice() {
                [one] => format!("{name} with {one} results"),
                all => format!("{name} with {} branches", all.len()),
            }
        };
        let count =
            |call: &Invocation| call.branches.iter().map(|b| b.results.len()).collect::<Vec<_>>();
        if count(a) != count(b) {
            return Err((Kind::Operation, ways(self.old, a), ways(self.new, b)));
        }
        // The first branch comes next, so that the first difference is an early one.
        for (left, right) in a.branches.iter().zip(&b.branches).rev() {
            let mut env = env.clone();
            env.extend(left.results.iter().copied().zip(right.results.iter().copied()));
            let next = (next_statement(at.0, left.target), next_statement(at.1, right.target));
            walk.todo.push((next, env));
        }
        Ok(())
    }

    /// Two functions with all functions that they call. The pairs must be one to one. A function with
    /// a difference is not compared further, but the others are.
    pub(super) fn answer(&mut self, old: usize, new: usize) -> Result<Answer> {
        let mut out = Answer::default();
        let mut partner = HashMap::from([(old, new)]);
        let mut taken = HashMap::from([(new, old)]);
        let mut from: HashMap<usize, Spot> = HashMap::new();
        let mut todo = VecDeque::from([(old, new)]);
        let mut types = BTreeSet::new();
        while let Some(pair) = todo.pop_front() {
            let body = self.body(pair.0, pair.1)?;
            out.definitions
                .extend(body.definitions.iter().map(|(_, new)| self.new.describe_type(*new)));
            let mut difference = body.difference.clone();
            for (statements, (a, b)) in &body.calls {
                let known = (partner.get(a), taken.get(b));
                if known == (None, None) {
                    partner.insert(*a, *b);
                    taken.insert(*b, *a);
                    from.insert(*a, (pair, *statements));
                    todo.push_back((*a, *b));
                } else if known != (Some(b), Some(a)) {
                    // This call comes before the difference that was found, if there is one.
                    let texts = (last(&self.old.name(*a)), last(&self.new.name(*b)));
                    difference =
                        Some(Difference { kind: Kind::Call, statements: *statements, texts });
                    break;
                }
            }
            if let Some(difference) = difference {
                let mut path = vec![(pair, difference.statements)];
                while let Some(call) = path.last().and_then(|(pair, _)| from.get(&pair.0)) {
                    path.push(*call);
                }
                path.reverse();
                out.differences.push(Found { path, difference });
            }
            out.operations.extend(body.renamed.iter().cloned());
            types.extend(body.types.iter().copied());
        }
        match self.renamed_types(types) {
            Ok(names) => out.types = names,
            Err(texts) => {
                let statements = (self.old.function(old)?.entry, self.new.function(new)?.entry);
                let difference = Difference { kind: Kind::Type, statements, texts };
                out.differences.push(Found { path: vec![((old, new), statements)], difference });
            }
        }
        Ok(out)
    }

    /// The structs and enums with another name, if each old name has one new name.
    fn renamed_types(
        &self,
        types: BTreeSet<(TypeId, TypeId)>,
    ) -> Result<BTreeSet<(String, String)>, (String, String)> {
        let mut seen: HashSet<(TypeId, TypeId)> = types.iter().copied().collect();
        let mut todo: Vec<_> = types.into_iter().collect();
        let (mut there, mut back) = (HashMap::new(), HashMap::new());
        let mut out = BTreeSet::new();
        while let Some((a, b)) = todo.pop() {
            // These types are equal, so their arguments fit together.
            let Ok(args) = self.args(&self.old.kind(a).args, &self.new.kind(b).args) else {
                continue;
            };
            for (old, new) in args.names {
                let texts = || (self.old.describe_type(a), self.new.describe_type(b));
                if *there.entry(old).or_insert(new) != new || *back.entry(new).or_insert(old) != old
                {
                    return Err(texts());
                }
                if old != new {
                    let (x, y) = (self.old.type_name(a), self.new.type_name(b));
                    let (x, y) =
                        (x.map_or_else(|| texts().0, plain), y.map_or_else(|| texts().1, plain));
                    // `Option<A>` has another name too if only `A` has one.
                    if x != y {
                        out.insert((x, y));
                    }
                }
            }
            todo.extend(args.types.into_iter().filter(|pair| seen.insert(*pair)));
        }
        Ok(out)
    }
}

struct Walk {
    /// The partner of each statement of the old program. The variables are there if paths can meet.
    seen: HashMap<usize, (usize, Option<Env>)>,
    /// Statements of the new program that have a partner.
    met: HashSet<usize>,
    todo: Vec<((usize, usize), Env)>,
}

fn flow() -> Mismatch {
    let text = "the paths come together in another way";
    (Kind::Flow, text.into(), text.into())
}

/// Whether both operations use the values that belong together.
fn paired(env: &Env, old: &[VarId], new: &[VarId], operation: &str) -> Result<(), Mismatch> {
    if old.len() == new.len() && old.iter().zip(new).all(|(a, b)| env.get(a) == Some(b)) {
        return Ok(());
    }
    Err((Kind::Operands, operation.into(), format!("{operation} on other values")))
}
