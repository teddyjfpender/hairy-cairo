//! Writes the signature of every described operation as a goal in Lean (ADR 0055).
//!
//! A goal says what the `in` and `out` lines say: operands of the declared shapes are admitted, and
//! every permitted outcome has the declared shapes. It is only a statement. The meaning it talks
//! about is hand-written, and nothing holds until a proof passes the kernel, so a mistake here can
//! lose a rule but cannot make a false one pass.
//!
//! The generic arguments stay symbolic. An operation whose signature computes with the range of a
//! type argument, or with another function's signature, has no single statement of this form. It is
//! listed with the reason.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use num_bigint::BigInt;
use num_traits::ToPrimitive;

use super::syntax::{
    Binder, Clause, Descriptions, Expr, GenericKind, Infix, Operation, Output, Param, Word,
};

type Told<T> = Result<T, String>;

/// A symbolic value. Shapes, propositions and numbers are Lean terms.
#[derive(Debug, Clone, PartialEq)]
enum Sym {
    Number(BigInt),
    /// An integer argument, or arithmetic on one.
    Integer(String),
    Bool(bool),
    Prop(String),
    Text(Word),
    Shape(String),
    Known(Vec<Sym>),
    /// One item for each member of a type argument, in terms of `x`.
    Each(String, Box<Sym>),
    /// A position in such a list.
    Position(String),
}

/// How the signature takes a type argument apart.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Parts {
    Members,
    Variants,
}

/// What the variable of a repeated entry stands for, or that the entry is itself a list.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Source {
    Index,
    Item,
    List,
}

struct Writer<'a> {
    descriptions: &'a Descriptions,
    operation: &'a Operation,
    parts: BTreeMap<Word, Parts>,
    found: RefCell<BTreeMap<Word, Parts>>,
    /// Whether nominal types occur.
    names: RefCell<bool>,
    /// The key of each nominal type by its term.
    keys: RefCell<BTreeMap<String, String>>,
}

type Scope = BTreeMap<Word, Sym>;

fn atom(term: &str) -> String {
    let plain = term.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.');
    let closed = term.starts_with('[') && !term.contains(" ++ ");
    if plain || closed || bare(term) != term { term.to_owned() } else { format!("({term})") }
}

/// An item of a list needs no parentheses.
fn bare(term: &str) -> &str {
    let inner = term.strip_prefix('(').and_then(|t| t.strip_suffix(')')).unwrap_or(term);
    let mut depth = 0_i32;
    for c in inner.chars() {
        depth += match c {
            '(' => 1,
            ')' => -1,
            _ => 0,
        };
        if depth < 0 {
            return term;
        }
    }
    inner
}

fn join<S: AsRef<str>>(terms: &[S]) -> String {
    terms.iter().map(|t| bare(t.as_ref())).collect::<Vec<_>>().join(", ")
}

fn number(n: &BigInt) -> String {
    if n.sign() == num_bigint::Sign::Minus { format!("({n})") } else { n.to_string() }
}

/// Lengths of the types whose cells are only counted, unless an argument decides.
fn counted(name: &str) -> Option<usize> {
    Some(match name {
        "Box"
        | "Nullable"
        | "Felt252Dict"
        | "Felt252DictEntry"
        | "StorageBaseAddress"
        | "GasReserve"
        | "qm31"
        | "BoundedIntGuarantee"
        | "U96Guarantee"
        | "CircuitData"
        | "Sha256StateHandle"
        | "Sha512StateHandle"
        | "Secp256k1Point"
        | "Secp256r1Point" => 1,
        "Array" | "EcPoint" | "IntRange" | "SquashedFelt252Dict" | "CircuitInputAccumulator" => 2,
        "EcState" => 3,
        "CircuitModulus" | "CircuitDescriptor" => 4,
        "CircuitOutputs" => 5,
        "CircuitPartialOutputs" => 6,
        "CircuitFailureGuarantee" => 8,
        _ => return None,
    })
}

/// Types without arguments whose values have a known range, or are pointers.
fn scalar(name: &str) -> Option<String> {
    let width = |prefix| name.strip_prefix(prefix).and_then(|w: &str| w.parse::<u32>().ok());
    if let Some(bits) = width('u') {
        return Some(format!("(uint {bits})"));
    }
    if let Some(bits) = width('i') {
        return Some(format!("(int {bits})"));
    }
    Some(
        match name {
            "felt252" => "felt",
            "bytes31" => "(uint 248)",
            "RangeCheck" => "rc",
            "GasBuiltin" => "gas",
            "ContractAddress" => "(address .contract)",
            "ClassHash" => "(address .classHash)",
            "StorageAddress" => "(address .storage)",
            "Bitwise" => "(pointer .bitwise)",
            "Pedersen" => "(pointer .pedersen)",
            "Poseidon" => "(pointer .poseidon)",
            "System" => "(pointer .system)",
            "SegmentArena" => "(pointer .segmentArena)",
            "BuiltinCosts" => "(pointer .builtinCosts)",
            "AddMod" => "(pointer .addMod)",
            "MulMod" => "(pointer .mulMod)",
            "RangeCheck96" => "(pointer .rangeCheck96)",
            "EcOp" => "(pointer .ecOp)",
            "U128MulGuarantee" => "(product (id \"U128MulGuarantee\"))",
            _ => return None,
        }
        .to_owned(),
    )
}

/// The range of a type without arguments: `lo` and `up`.
fn range(shape: &str) -> Option<(BigInt, BigInt)> {
    let bits = |prefix: &str| -> Option<u32> {
        shape.strip_prefix(prefix)?.strip_suffix(')')?.parse().ok()
    };
    let power = |n: u32| BigInt::from(2).pow(n);
    if let Some(n) = bits("(uint ") {
        return Some((BigInt::from(0), power(n)));
    }
    bits("(int ").map(|n| (-power(n - 1), power(n - 1)))
}

fn symbol(op: Infix) -> &'static str {
    match op {
        Infix::Or => "∨",
        Infix::And => "∧",
        Infix::Eq => "=",
        Infix::Ne => "≠",
        Infix::Le => "≤",
        Infix::Ge => "≥",
        Infix::Lt => "<",
        Infix::Gt => ">",
        Infix::Add => "+",
        Infix::Sub => "-",
        Infix::Mul => "*",
        Infix::Div => "/",
        Infix::Rem => "%",
        Infix::Pow => "^",
    }
}

impl Writer<'_> {
    fn list(&self, ty: Word, parts: Parts) -> Sym {
        self.found.borrow_mut().insert(ty, parts);
        Sym::Each(format!("{ty}s"), Box::new(Sym::Shape("x".into())))
    }

    /// The type argument itself, or put together from its parts.
    fn generic(&self, ty: Word) -> Sym {
        Sym::Shape(match self.parts.get(ty) {
            None => ty.to_owned(),
            Some(Parts::Members) => format!("(row {ty}s)"),
            Some(Parts::Variants) => format!("(oneOf {ty}s)"),
        })
    }

    fn shape(&self, scope: &Scope, e: &Expr) -> Told<String> {
        match self.eval(scope, e)? {
            Sym::Shape(s) => Ok(s),
            _ => Err("a type that is not a shape".into()),
        }
    }

    fn eval(&self, scope: &Scope, e: &Expr) -> Told<Sym> {
        Ok(match e {
            Expr::Int(n) => Sym::Number(n.clone()),
            Expr::Text(s) | Expr::Tag(s) => Sym::Text(s),
            Expr::Name(name) => return self.name(scope, name),
            Expr::Call(name, args) => return self.call(scope, name, args),
            Expr::Infix(op, a, b) => {
                return infix(*op, &self.eval(scope, a)?, &self.eval(scope, b)?);
            }
            Expr::Negate(a) => {
                return infix(Infix::Sub, &Sym::Number(0.into()), &self.eval(scope, a)?);
            }
            Expr::Not(a) => match self.eval(scope, a)? {
                Sym::Bool(b) => Sym::Bool(!b),
                _ => return Err("an open condition".into()),
            },
            Expr::Index(list, i) => match (self.eval(scope, list)?, self.eval(scope, i)?) {
                (Sym::Known(vs), Sym::Number(n)) => n
                    .to_usize()
                    .and_then(|n| vs.get(n).cloned())
                    .ok_or("an index outside the list")?,
                (Sym::Each(base, item), Sym::Position(at)) if base == at => *item,
                (Sym::Each(base, item), Sym::Integer(i)) if *item == Sym::Shape("x".into()) => {
                    Sym::Shape(format!("({base}.getD {i}.toNat .none)"))
                }
                _ => return Err("an index into an unknown list".into()),
            },
            Expr::List(items) => Sym::Known(self.items(scope, items)?),
            Expr::Splat(_) => return Err("an unexpected splice".into()),
        })
    }

    fn items(&self, scope: &Scope, items: &[Expr]) -> Told<Vec<Sym>> {
        let mut out = Vec::new();
        for item in items {
            match item {
                Expr::Splat(list) => match self.eval(scope, list)? {
                    Sym::Known(vs) => out.extend(vs),
                    _ => return Err("a splice of a type argument's parts".into()),
                },
                _ => out.push(self.eval(scope, item)?),
            }
        }
        Ok(out)
    }

    fn name(&self, scope: &Scope, name: Word) -> Told<Sym> {
        if let Some(v) = scope.get(name) {
            return Ok(v.clone());
        }
        for (_, clause) in &self.operation.clauses {
            if let Clause::Let(bound, e) = clause
                && *bound == name
            {
                return self.eval(&Scope::new(), e);
            }
        }
        if let Some((kind, _)) = self.operation.generics.iter().find(|(_, g)| *g == name) {
            return match kind {
                GenericKind::Type => Ok(self.generic(name)),
                GenericKind::Integer => Ok(Sym::Integer(name.to_owned())),
                GenericKind::Function | GenericKind::Rest => {
                    Err("the signature of another function".into())
                }
            };
        }
        if let Some((params, body)) = self.descriptions.functions.get(name)
            && params.is_empty()
        {
            return self.eval(&Scope::new(), body);
        }
        Ok(match name {
            "true" => Sym::Bool(true),
            "false" => Sym::Bool(false),
            _ => self.concrete(name, &[])?,
        })
    }

    /// Declared types by name. The contents of a pointer play no part.
    fn concrete(&self, name: &str, args: &[Sym]) -> Told<Sym> {
        if let Some(cells) = counted(name) {
            return Ok(Sym::Shape(format!("(.cells {cells})")));
        }
        if args.is_empty()
            && let Some(s) = scalar(name)
        {
            if s.contains("id ") {
                *self.names.borrow_mut() = true;
            }
            return Ok(Sym::Shape(s));
        }
        Ok(Sym::Shape(match (name, args) {
            ("Snapshot", [Sym::Shape(s)]) => s.clone(),
            ("NonZero", [Sym::Shape(s)]) => format!("(nonzero {})", atom(s)),
            ("Uninitialized", [Sym::Shape(s)]) => format!("(.cells {}.size)", atom(s)),
            ("BoundedInt", [lo, hi]) => match (term(lo), term(hi)) {
                (Some(lo), Some(hi)) => format!("(bounded {lo} {hi})"),
                _ => return Err("a range that is not a number".into()),
            },
            ("U96LimbsLtGuarantee", [Sym::Number(n)]) => format!("(.cells {})", n * 2),
            ("U96LimbsLtGuarantee", [Sym::Integer(n)]) => {
                format!("(.cells (2 * {}.toNat))", atom(n))
            }
            ("Struct" | "Enum", [Sym::Text(tag), parts @ ..]) => {
                let mut list = Vec::new();
                for part in parts {
                    let Sym::Shape(s) = part else {
                        return Err("a member that is not a type".into());
                    };
                    list.push(s.as_str());
                }
                *self.names.borrow_mut() = true;
                // Two layouts under one tag are two types.
                let mut key = (*tag).to_owned();
                if !list.is_empty() {
                    let keys = self.keys.borrow();
                    let short: Vec<_> = list
                        .iter()
                        .map(|s| keys.get(*s).map_or_else(|| bare(s), String::as_str))
                        .collect();
                    key = format!("{tag}<{}>", short.join(", "));
                }
                let build = if name == "Struct" { "record" } else { "choice" };
                let term = format!("({build} (id \"{key}\") [{}])", join(&list));
                self.keys.borrow_mut().insert(term.clone(), key);
                term
            }
            _ => return Err(format!("no shape for the type `{name}`")),
        }))
    }

    fn call(&self, scope: &Scope, name: Word, args: &[Expr]) -> Told<Sym> {
        match (name, args) {
            ("if", [condition, yes, no]) => {
                return match self.eval(scope, condition) {
                    Ok(Sym::Bool(c)) => self.eval(scope, if c { yes } else { no }),
                    other => {
                        let (yes, no) = (self.eval(scope, yes)?, self.eval(scope, no)?);
                        if yes == no {
                            Ok(yes)
                        } else {
                            Err(other.err().unwrap_or("a type chosen by an argument".into()))
                        }
                    }
                };
            }
            // A snapshot has the cells of the value.
            ("snap", [t]) => return self.eval(scope, t),
            ("members", [Expr::Name(t)]) if self.is_type(scope, t) => {
                return Ok(self.list(t, Parts::Members));
            }
            ("variants", [Expr::Name(t)]) if self.is_type(scope, t) => {
                return Ok(self.list(t, Parts::Variants));
            }
            // The statement is about a type argument that is no wrapper itself.
            ("is", [_, Expr::Text(_)]) => return Ok(Sym::Bool(false)),
            ("fields" | "arms", [t]) => {
                let inner = if name == "fields" { "members" } else { "variants" };
                return self.call(scope, inner, std::slice::from_ref(t));
            }
            ("map", [Expr::Name(x), list, body]) => {
                return Ok(match self.eval(scope, list)? {
                    Sym::Known(vs) => Sym::Known(
                        vs.into_iter()
                            .map(|v| self.eval(&bind(scope, x, v), body))
                            .collect::<Told<_>>()?,
                    ),
                    Sym::Each(base, item) => {
                        Sym::Each(base, Box::new(self.eval(&bind(scope, x, *item), body)?))
                    }
                    _ => return Err("a map over no list".into()),
                });
            }
            _ if counted(name).is_some() => return self.concrete(name, &[]),
            _ => {}
        }
        let args = self.items(scope, args)?;
        if let Some((params, body)) = self.descriptions.functions.get(name) {
            return self.eval(&params.iter().copied().zip(args).collect(), body);
        }
        match (name, args.as_slice()) {
            ("lo" | "up", [Sym::Shape(s)]) => {
                let (lo, up) = range(s).ok_or("the range of a type argument")?;
                Ok(Sym::Number(if name == "lo" { lo } else { up }))
            }
            ("count", [Sym::Known(vs)]) => Ok(Sym::Number(vs.len().into())),
            ("count", [Sym::Each(base, _)]) => Ok(Sym::Integer(format!("({base}.length : Int)"))),
            ("inner" | "values", _) => Err("the declaration of a constant".into()),
            ("range", [Sym::Number(n)]) => {
                let n = n.to_u32().ok_or("a long range")?;
                Ok(Sym::Known((0..n).map(|i| Sym::Number(i.into())).collect()))
            }
            ("params" | "rets" | "function", _) => Err("the signature of another function".into()),
            _ => self.concrete(name, &args),
        }
    }

    fn is_type(&self, scope: &Scope, name: Word) -> bool {
        !scope.contains_key(name)
            && self.operation.generics.iter().any(|(k, g)| *k == GenericKind::Type && *g == name)
    }

    /// One Lean list from pieces of known and of unknown length.
    fn row<'e>(&self, items: impl Iterator<Item = (&'e Binder, Source, &'e Expr)>) -> Told<String> {
        let scope = Scope::new();
        let mut pieces: Vec<String> = Vec::new();
        let mut open: Vec<String> = Vec::new();
        let mut each = |list: Sym, open: &mut Vec<String>| -> Told<()> {
            match list {
                Sym::Known(vs) => {
                    for v in vs {
                        let Sym::Shape(s) = v else { return Err("not a type".into()) };
                        open.push(s);
                    }
                }
                Sym::Each(base, item) => {
                    let Sym::Shape(item) = *item else { return Err("not a type".into()) };
                    if !open.is_empty() {
                        pieces.push(format!("[{}]", join(open)));
                        open.clear();
                    }
                    pieces.push(if item == "x" {
                        base
                    } else {
                        format!("{base}.map fun {} => {}", bound(&item), bare(&item))
                    });
                }
                _ => return Err("not a list of types".into()),
            }
            Ok(())
        };
        for (binder, source, ty) in items {
            match binder {
                None if source == Source::List => {
                    each(self.eval(&scope, ty)?, &mut open)?;
                }
                None => open.push(self.shape(&scope, ty)?),
                Some((x, list)) => {
                    let values = match self.eval(&scope, list)? {
                        Sym::Known(vs) => Sym::Known(
                            vs.into_iter()
                                .enumerate()
                                .map(|(i, v)| {
                                    let v = if source == Source::Index {
                                        Sym::Number(i.into())
                                    } else {
                                        v
                                    };
                                    self.eval(&bind(&scope, x, v), ty)
                                })
                                .collect::<Told<_>>()?,
                        ),
                        Sym::Each(base, item) => {
                            let v = if source == Source::Index {
                                Sym::Position(base.clone())
                            } else {
                                *item
                            };
                            let body = self.eval(&bind(&scope, x, v), ty)?;
                            Sym::Each(base, Box::new(body))
                        }
                        _ => return Err("not a list of types".into()),
                    };
                    each(values, &mut open)?;
                }
            }
        }
        if !open.is_empty() || pieces.is_empty() {
            pieces.push(format!("[{}]", join(&open)));
        }
        Ok(pieces.join(" ++ "))
    }

    fn outputs(&self) -> Told<String> {
        let branches = &self.operation.branches;
        if let [branch] = branches.as_slice()
            && let Some((x, list)) = &branch.each
        {
            let Sym::Each(base, _) = self.eval(&Scope::new(), list)? else {
                return Err("branches that no type argument gives".into());
            };
            let scope = bind(&Scope::new(), x, Sym::Position(base.clone()));
            let types = branch
                .outputs
                .iter()
                .map(|o| self.shape(&scope, &o.ty))
                .collect::<Told<Vec<_>>>()?;
            let types = join(&types);
            return Ok(format!("{base}.map fun {} => [{types}]", bound(&types)));
        }
        let mut out = Vec::new();
        for branch in branches {
            if branch.each.is_some() {
                return Err("branches that no type argument gives".into());
            }
            out.push(self.row(
                branch.outputs.iter().map(|Output { each, ty, .. }| (each, Source::Index, ty)),
            )?);
        }
        Ok(format!("[{}]", out.join(", ")))
    }

    fn inputs(&self) -> Told<String> {
        let none = None;
        let params = self.operation.clauses.iter().find_map(|(_, c)| match c {
            Clause::In(ps) => Some(ps.as_slice()),
            _ => None,
        });
        self.row(params.unwrap_or_default().iter().map(|p| match p {
            Param::Named { each, ty, .. } => (each, Source::Item, ty),
            Param::Unnamed(ty) => (&none, Source::List, ty),
        }))
    }

    /// The requirements that only concern integer arguments. The others are left out, which
    /// makes the goal stronger.
    fn needs(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (_, clause) in &self.operation.clauses {
            if let Clause::Need(e, _) = clause
                && let Ok(Sym::Prop(p)) = self.eval(&Scope::new(), e)
            {
                out.push(p);
            }
        }
        out
    }
}

fn bind(scope: &Scope, name: Word, value: Sym) -> Scope {
    let mut scope = scope.clone();
    scope.insert(name, value);
    scope
}

/// The binder of a map whose body is this term.
fn bound(body: &str) -> &'static str {
    if body.split(|c: char| !c.is_alphanumeric()).any(|w| w == "x") { "x" } else { "_" }
}

fn term(value: &Sym) -> Option<String> {
    match value {
        Sym::Number(n) => Some(number(n)),
        Sym::Integer(s) => Some(atom(s)),
        _ => None,
    }
}

fn infix(op: Infix, a: &Sym, b: &Sym) -> Told<Sym> {
    use Infix::{Add, And, Eq, Ge, Gt, Le, Lt, Mul, Ne, Or, Pow, Sub};
    Ok(match (op, a, b) {
        (Add, Sym::Number(a), Sym::Number(b)) => Sym::Number(a + b),
        (Sub, Sym::Number(a), Sym::Number(b)) => Sym::Number(a - b),
        (Mul, Sym::Number(a), Sym::Number(b)) => Sym::Number(a * b),
        (Pow, Sym::Number(a), Sym::Number(b)) => {
            Sym::Number(a.pow(b.to_u32().filter(|e| *e <= 512).ok_or("a large exponent")?))
        }
        (Eq, Sym::Number(a), Sym::Number(b)) => Sym::Bool(a == b),
        (And, Sym::Bool(true), x)
        | (And, x, Sym::Bool(true))
        | (Or, Sym::Bool(false), x)
        | (Or, x, Sym::Bool(false)) => x.clone(),
        (And | Or, Sym::Prop(a), Sym::Prop(b)) => Sym::Prop(format!("({a} {} {b})", symbol(op))),
        (Eq | Ne | Le | Ge | Lt | Gt, a, b) => match (term(a), term(b)) {
            (Some(a), Some(b)) => Sym::Prop(format!("{a} {} {b}", symbol(op))),
            _ => return Err("a condition on a type argument".into()),
        },
        (_, a, b) => match (term(a), term(b)) {
            (Some(a), Some(b)) => Sym::Integer(format!("({a} {} {b})", symbol(op))),
            _ => return Err("arithmetic on a type argument".into()),
        },
    })
}

/// The Lean text of one operation.
fn statement(descriptions: &Descriptions, name: Word, operation: &Operation) -> Told<String> {
    let mut parts = BTreeMap::new();
    let (writer, inputs, outputs) = loop {
        let writer = Writer {
            descriptions,
            operation,
            parts: parts.clone(),
            found: RefCell::default(),
            names: RefCell::new(false),
            keys: RefCell::default(),
        };
        let (inputs, outputs) = (writer.inputs()?, writer.outputs()?);
        let found = writer.found.borrow().clone();
        if found == parts {
            break (writer, inputs, outputs);
        }
        parts.extend(found);
    };
    let needs = writer.needs();
    let mut binders = String::new();
    let mut bound = String::new();
    let mut hypotheses = String::new();
    let (mut sizes, mut values) = (Vec::new(), Vec::new());
    if *writer.names.borrow() {
        binders.push_str(" (id : String → Nat)");
        bound.push_str(" id");
    }
    let used = |x: &str| {
        let text = format!("{inputs} {outputs}");
        text.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == x)
    };
    let mut arguments = Vec::new();
    for (kind, g) in &operation.generics {
        let (variable, ty) = match kind {
            GenericKind::Type if parts.contains_key(g) => {
                let _ = write!(hypotheses, "{g}s.all Shape.uniform → ");
                sizes.push(format!("{g}s.map Shape.size"));
                (format!("{g}s"), "List Shape")
            }
            GenericKind::Type => {
                let _ = write!(hypotheses, "{g}.uniform → ");
                sizes.push(format!("[{g}.size]"));
                ((*g).to_owned(), "Shape")
            }
            GenericKind::Integer => {
                values.push((*g).to_owned());
                ((*g).to_owned(), "Int")
            }
            _ => return Err("the signature of another function".into()),
        };
        if used(&variable) {
            let _ = write!(binders, " ({variable} : {ty})");
            let _ = write!(bound, " {variable}");
        }
        arguments.push(format!(" ({variable} : {ty})"));
    }
    for need in needs {
        let _ = write!(hypotheses, "{need} → ");
    }
    let quantified = if bound.starts_with(" id") {
        format!(" (id : String → Nat){}", arguments.concat())
    } else {
        arguments.concat()
    };
    let clause = |q: &str| {
        if quantified.is_empty() { String::new() } else { format!("{q}{quantified}, ") }
    };
    let forall = format!("{}{hypotheses}", clause("∀"));
    // The names of nominal types play no part in the meaning.
    let some = arguments.concat();
    let some = if some.is_empty() { some } else { format!("∃{some}, ") };
    let exists = format!("{some}{}", hypotheses.replace('→', "∧"));
    let sizes = atom(&if sizes.is_empty() { "[]".into() } else { sizes.join(" ++ ") });
    let signature = if bound.is_empty() { name.to_owned() } else { format!("({name}{bound})") };
    let generics: Vec<_> = operation.generics.iter().map(|(_, g)| *g).collect();
    let shown = if generics.is_empty() {
        name.to_owned()
    } else {
        format!("{name}({})", generics.join(", "))
    };
    let values = values.join(", ");
    Ok(format!(
        "/-- Signature of `{shown}`. -/\n\
         def {name}{binders} : Signature :=\n  ⟨{inputs},\n   {outputs}⟩\n\
         /-- Every meaning of `{shown}` keeps to its signature. -/\n\
         def {name}.Goal (g : Grade) : Prop :=\n  {forall}Meets g \"{name}\" {sizes} [{values}] {signature}\n\
         /-- `{shown}` has a meaning at some arguments, so its goal says something. -/\n\
         def {name}.Applies : Prop :=\n  {exists}Means \"{name}\" {sizes} [{values}]\n"
    ))
}

/// The Lean definitions, and the operations without a statement with the reasons.
pub fn goals(descriptions: &Descriptions) -> (String, BTreeMap<&'static str, String>) {
    let mut out = String::new();
    let mut missing = BTreeMap::new();
    let mut stated = BTreeSet::new();
    for (name, operation) in &descriptions.operations {
        match statement(descriptions, name, operation) {
            Ok(text) => {
                out.push_str(&text);
                out.push('\n');
                stated.insert(*name);
            }
            Err(why) => {
                missing.insert(*name, why);
            }
        }
    }
    let entry = |(name, why): (&&str, &String)| format!("  (\"{name}\", \"{why}\")");
    let list: Vec<_> = missing.iter().map(entry).collect();
    let _ = write!(
        out,
        "/-- Operations without a statement of this form, with what their signature depends on. -/\n\
         def unstated : List (String × String) := [\n{}]\n",
        list.join(",\n")
    );
    (out, missing)
}

#[cfg(test)]
mod tests {
    use super::goals;
    use crate::describe::Descriptions;

    fn of(text: &str) -> String {
        goals(&Descriptions::read(text).unwrap()).0
    }

    #[test]
    fn a_signature_follows_its_description() {
        let text = of("op f(T)\n  in a: Array(T), b: T\n  out c: u8 gen, d: NonZero(u8) gen\n");
        assert!(text.contains("def f (T : Shape) : Signature :=\n  ⟨[.cells 2, T],"));
        assert!(text.contains("[[uint 8, nonzero (uint 8)]]⟩"));
        assert!(text.contains("T.uniform → Meets g \"f\" [T.size] [] (f T)"));
    }

    #[test]
    fn every_change_of_a_signature_shows() {
        let base = "op f()\n  in a: u8, b: felt252\n  out c: u8 gen\n  out @X ; cost 1\n";
        for (from, to) in [
            ("a: u8", "a: u16"),
            (", b: felt252", ""),
            ("c: u8", "c: i8"),
            ("  out @X ; cost 1\n", ""),
        ] {
            let mutant = base.replace(from, to);
            assert_ne!(mutant, base);
            assert_ne!(of(&mutant), of(base), "{from} -> {to}");
        }
    }

    #[test]
    fn a_range_of_a_type_argument_is_not_stated() {
        let text = of("op f(T)\n  in a: T\n  out a: BoundedInt(lo(T), 5) gen\n");
        assert!(text.contains("(\"f\", \"the range of a type argument\")"));
        assert!(!text.contains("def f"));
    }
}
