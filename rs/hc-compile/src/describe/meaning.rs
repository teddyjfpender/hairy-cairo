//! What an engineer says an operation computes, for the workbench `hc op`.
//!
//! A `meaning` block is a reference function over exact integers. It is compared with runs and
//! becomes the relation of a Lean goal. No compilation reads it. The format is in
//! `docs/operation-workbench.md`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use num_bigint::{BigInt, BigUint};
use num_traits::{Euclid, One, Signed, ToPrimitive, Zero};

use super::Descriptions;
use super::syntax::{Cursor, Expr, Infix, Parsed, Word};
use crate::registry::prime;

/// A type or another generic argument, written out.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Argument {
    /// A type with its generic id and arguments.
    Type(String, Vec<Argument>),
    /// An integer.
    Value(BigInt),
    /// A user type.
    User(BigUint),
}

/// `try name(arguments)`: a specialisation to test.
#[derive(Debug, Clone)]
pub struct Instance {
    /// Its line.
    pub line: usize,
    /// The operation.
    pub operation: &'static str,
    /// Its generic arguments.
    pub arguments: Vec<Argument>,
}

#[derive(Debug, Clone)]
enum Rule {
    Given(Expr),
    Let(Word, Expr),
    /// Label, condition and output cells.
    Take(Word, Option<Expr>, Vec<Expr>),
}

/// The reference function of one operation.
#[derive(Debug, Clone)]
pub struct Meaning {
    /// Its line.
    pub line: usize,
    /// A shipped operation with the same meaning to compare with, and the line that names it.
    pub like: Option<(usize, &'static str)>,
    rules: Vec<(usize, Rule)>,
}

/// A value of the reference function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Number {
    /// An exact integer.
    Int(BigInt),
    /// A condition.
    Bool(bool),
    /// The cells of a parameter.
    List(Vec<BigInt>),
}

/// The values of names.
pub type Names = BTreeMap<String, Number>;

/// What the reference function says about one input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expected {
    /// The line of the `take` that applies.
    pub line: usize,
    /// The label of the branch, empty for the fallthrough.
    pub label: &'static str,
    /// The output cells without builtins. `None` where the description says `_`.
    pub cells: Vec<Option<BigInt>>,
    /// The cells written `owed(e)`: the operation does not check them, a later one has to.
    pub owed: Vec<usize>,
}

/// `replaces NAME`: operations of a program that this one could stand for.
#[derive(Debug, Clone)]
pub struct Replaced {
    /// Its line.
    pub line: usize,
    /// The lines below, each with its number. They have the form of a rewrite rule.
    pub lines: Vec<(usize, String)>,
}

/// The extra blocks of a workbench file.
#[derive(Debug, Clone, Default)]
pub struct Workbench {
    /// Reference functions by operation.
    pub meanings: BTreeMap<&'static str, Meaning>,
    /// Specialisations to test.
    pub instances: Vec<Instance>,
    /// What operations stand for, by operation.
    pub replaced: BTreeMap<String, Replaced>,
}

/// Splits a workbench file into descriptions for the backends and the text of the extra blocks.
/// Both keep their line numbers. A block goes on until a line that starts without a space. A
/// `for` block belongs to the kind of its first declaration.
pub fn split(text: &str) -> (String, String) {
    let ours = |line: &str| ["meaning ", "try ", "replaces "].iter().any(|k| line.starts_with(k));
    let starts = |line: &str| line.starts_with(|c: char| !c.is_whitespace() && c != '#');
    let lines: Vec<&str> = text.lines().collect();
    let (mut plain, mut extra) = (String::new(), String::new());
    let (mut inside, mut rows) = (false, false);
    for (i, line) in lines.iter().enumerate() {
        if line.starts_with("for ") {
            let first = lines[i + 1..].iter().find(|l| starts(l));
            inside = first.is_some_and(|l| ours(l));
            rows = true;
        } else if starts(line) && !rows {
            inside = ours(line);
        }
        let (kept, blank) =
            if inside { (&mut extra, &mut plain) } else { (&mut plain, &mut extra) };
        kept.push_str(line);
        kept.push('\n');
        blank.push('\n');
        rows &= *line != "done";
    }
    (plain, extra)
}

/// Takes the `replaces` blocks out of the text. The rest keeps its line numbers.
fn replaced(text: &str) -> Parsed<(String, BTreeMap<String, Replaced>)> {
    let (mut rest, mut out) = (String::new(), BTreeMap::new());
    let mut open: Option<(String, Replaced)> = None;
    let mut close = |block: Option<(String, Replaced)>| match block {
        Some((name, block)) => {
            let line = block.line;
            let second = out.insert(name.clone(), block).is_some();
            if second { Err(at(line, format!("a second `replaces` for {name}"))) } else { Ok(()) }
        }
        None => Ok(()),
    };
    for (line, text) in (1..).zip(text.lines()) {
        let plain = text.split('#').next().unwrap_or_default().trim_end();
        if let Some(name) = plain.strip_prefix("replaces ") {
            let block = Replaced { line, lines: vec![] };
            close(open.replace((name.trim().to_owned(), block)))?;
        } else if !plain.is_empty() && !plain.starts_with(char::is_whitespace) {
            close(open.take())?;
            rest.push_str(text);
        } else if let Some((_, block)) = &mut open {
            if !plain.is_empty() {
                block.lines.push((line, plain.trim_start().to_owned()));
            }
        } else {
            rest.push_str(text);
        }
        rest.push('\n');
    }
    close(open)?;
    Ok((rest, out))
}

/// Reads the extra blocks.
pub fn read(text: &str, ds: &Descriptions) -> Parsed<Workbench> {
    let (text, replaced) = replaced(text)?;
    let mut c = Cursor::new(&text)?;
    let mut out = Workbench { replaced, ..Workbench::default() };
    while c.next_line() {
        let line = c.line();
        if c.keyword("try") {
            let Expr::Call(operation, args) = c.expr()? else {
                return c.fail("an operation with its generic arguments");
            };
            let arguments = args.iter().map(|e| argument(ds, line, e)).collect::<Parsed<_>>()?;
            out.instances.push(Instance { line, operation, arguments });
        } else if c.keyword("meaning") {
            let name = c.word()?;
            let (mut rules, mut official) = (Vec::new(), None);
            while c.next_line() {
                let line = c.line();
                let rule = if official.is_none() && c.keyword("like") {
                    official = Some((line, c.word()?));
                    continue;
                } else if c.keyword("given") {
                    Rule::Given(c.expr()?)
                } else if c.keyword("let") {
                    let name = c.word()?;
                    if is_output(name) {
                        return Err(at(line, format!("{name} is the name of an output cell")));
                    }
                    c.expect("=")?;
                    Rule::Let(name, c.expr()?)
                } else if c.keyword("take") {
                    take(&mut c)?
                } else {
                    break;
                };
                rules.push((line, rule));
            }
            if out.meanings.insert(name, Meaning { line, like: official, rules }).is_some() {
                return Err(at(line, format!("a second meaning of {name}")));
            }
        } else {
            return c.fail("like, given, let, take, meaning, try or replaces");
        }
    }
    Ok(out)
}

/// Whether a name is `out0` and so on, which `owed(..)` and the Lean goal give to the output cells.
pub fn is_output(name: &str) -> bool {
    let number = name.strip_prefix("out");
    number.is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

fn take(c: &mut Cursor) -> Parsed<Rule> {
    let label = c.label();
    let condition = if c.keyword("if") { Some(c.expr()?) } else { None };
    let cells = if c.skip("=>") {
        if c.at_section_end() { vec![] } else { c.commas(Cursor::expr)? }
    } else {
        vec![]
    };
    Ok(Rule::Take(label, condition, cells))
}

fn at(line: usize, why: impl std::fmt::Display) -> String {
    format!("operations.sierra-ops:{line}: {why}")
}

/// The arguments of a type such as `NonZero(BoundedInt(0, 5))` or `u256`.
fn argument(ds: &Descriptions, line: usize, e: &Expr) -> Parsed<Argument> {
    let several = |es: &[Expr]| es.iter().map(|e| argument(ds, line, e)).collect::<Parsed<_>>();
    Ok(match e {
        Expr::Tag(name) => match ds.tag(name) {
            Some(id) => Argument::User(id.clone()),
            None => return Err(at(line, format!("unknown tag {name}"))),
        },
        Expr::Name(name) => match ds.functions.get(name) {
            Some((params, body)) if params.is_empty() => argument(ds, line, body)?,
            _ => Argument::Type((*name).to_owned(), vec![]),
        },
        Expr::Call(name, args) if !ds.functions.contains_key(name) => {
            Argument::Type((*name).to_owned(), several(args)?)
        }
        _ => {
            let scope = Scope { ds, names: &Names::new(), ranges: &BTreeMap::new() };
            match scope.eval(e) {
                Ok(Number::Int(n)) => Argument::Value(n),
                Ok(_) => return Err(at(line, "expected a type or an integer")),
                Err(why) => return Err(at(line, why)),
            }
        }
    })
}

/// What an expression can refer to: values by name, and the ranges of type arguments.
struct Scope<'a> {
    ds: &'a Descriptions,
    names: &'a Names,
    ranges: &'a BTreeMap<String, (BigInt, BigInt)>,
}

type Evaluated<T> = Result<T, String>;

fn modulo(n: &BigInt, m: &BigInt) -> BigInt {
    n.rem_euclid(m)
}

impl Scope<'_> {
    fn int(&self, e: &Expr) -> Evaluated<BigInt> {
        match self.eval(e)? {
            Number::Int(n) => Ok(n),
            _ => Err("expected an integer".into()),
        }
    }

    fn truth(&self, e: &Expr) -> Evaluated<bool> {
        match self.eval(e)? {
            Number::Bool(b) => Ok(b),
            _ => Err("expected a condition".into()),
        }
    }

    fn eval(&self, e: &Expr) -> Evaluated<Number> {
        Ok(match e {
            Expr::Int(n) => Number::Int(n.clone()),
            Expr::Negate(e) => Number::Int(-self.int(e)?),
            Expr::Not(e) => Number::Bool(!self.truth(e)?),
            Expr::Infix(Infix::And, a, b) => Number::Bool(self.truth(a)? && self.truth(b)?),
            Expr::Infix(Infix::Or, a, b) => Number::Bool(self.truth(a)? || self.truth(b)?),
            Expr::Infix(op, a, b) => infix(*op, &self.int(a)?, &self.int(b)?)?,
            Expr::Index(list, index) => {
                let Number::List(cells) = self.eval(list)? else {
                    return Err("expected the cells of a parameter".into());
                };
                let index = self.int(index)?.to_usize();
                Number::Int(index.and_then(|i| cells.get(i).cloned()).ok_or("no such cell")?)
            }
            Expr::Name("true") => Number::Bool(true),
            Expr::Name("false") => Number::Bool(false),
            Expr::Name(name) => match (self.names.get(*name), self.ds.functions.get(name)) {
                (Some(v), _) => v.clone(),
                (None, Some((params, body))) if params.is_empty() => {
                    self.bind(&[], &[])?.eval(body)?
                }
                _ => return Err(format!("unknown name {name}")),
            },
            Expr::Call("if", args) if args.len() == 3 => {
                return self.eval(&args[if self.truth(&args[0])? { 1 } else { 2 }]);
            }
            Expr::Call(name @ ("lo" | "up"), args) => {
                let [Expr::Name(of)] = args.as_slice() else {
                    return Err(format!("{name} needs a type argument"));
                };
                let (lo, up) = self.ranges.get(*of).ok_or(format!("{of} is not a numeric type"))?;
                Number::Int(if *name == "lo" { lo.clone() } else { up.clone() })
            }
            Expr::Call(name, args) => {
                let args = args.iter().map(|e| self.int(e)).collect::<Evaluated<Vec<_>>>()?;
                if let Some((params, body)) = self.ds.functions.get(name) {
                    return self.bind(params, &args)?.eval(body);
                }
                Number::Int(function(name, &args)?)
            }
            Expr::Text(_) | Expr::Tag(_) | Expr::List(_) | Expr::Splat(_) => {
                return Err("not a number".into());
            }
        })
    }

    /// A scope with nothing but the parameters of a compile-time function.
    fn bind(&self, params: &[Word], args: &[BigInt]) -> Evaluated<Owned<'_>> {
        if params.len() != args.len() {
            return Err("wrong number of arguments".into());
        }
        let values = args.iter().cloned().map(Number::Int);
        Ok(Owned {
            ds: self.ds,
            names: params.iter().map(|p| (*p).to_owned()).zip(values).collect(),
        })
    }
}

struct Owned<'a> {
    ds: &'a Descriptions,
    names: Names,
}

impl Owned<'_> {
    fn eval(&self, e: &Expr) -> Evaluated<Number> {
        Scope { ds: self.ds, names: &self.names, ranges: &BTreeMap::new() }.eval(e)
    }
}

/// The values of `owed(..)`, where `out0` and so on are the other cells.
fn owed_cells(
    scope: &Scope<'_>,
    cells: &[Expr],
    outputs: &[Option<BigInt>],
) -> Evaluated<Vec<(usize, BigInt)>> {
    let mut names = scope.names.clone();
    for (i, value) in outputs.iter().enumerate() {
        if let Some(value) = value {
            names.insert(format!("out{i}"), Number::Int(value.clone()));
        }
    }
    let scope = Scope { ds: scope.ds, names: &names, ranges: scope.ranges };
    let owed = cells.iter().enumerate().filter_map(|(i, e)| match e {
        Expr::Call("owed", args) => Some((i, args.first()?)),
        _ => None,
    });
    owed.map(|(i, e)| Ok((i, scope.int(e)?))).collect()
}

fn infix(op: Infix, a: &BigInt, b: &BigInt) -> Evaluated<Number> {
    if matches!(op, Infix::Div | Infix::Rem) && b.is_zero() {
        return Err("division by zero".into());
    }
    Ok(match op {
        Infix::Add => Number::Int(a + b),
        Infix::Sub => Number::Int(a - b),
        Infix::Mul => Number::Int(a * b),
        // Division rounds down.
        Infix::Div => {
            let q = a / b;
            let exact = (a % b).is_zero() || a.is_negative() == b.is_negative();
            Number::Int(if exact { q } else { q - 1 })
        }
        Infix::Rem => {
            let r = a % b;
            let same = r.is_zero() || r.is_negative() == b.is_negative();
            Number::Int(if same { r } else { r + b })
        }
        Infix::Pow => {
            let n = b.to_u32().filter(|n| *n <= 512).ok_or("an exponent must be 0 to 512")?;
            Number::Int(a.pow(n))
        }
        Infix::Eq => Number::Bool(a == b),
        Infix::Ne => Number::Bool(a != b),
        Infix::Lt => Number::Bool(a < b),
        Infix::Gt => Number::Bool(a > b),
        Infix::Le => Number::Bool(a <= b),
        Infix::Ge => Number::Bool(a >= b),
        Infix::And | Infix::Or => return Err("expected an integer".into()),
    })
}

fn function(name: &str, args: &[BigInt]) -> Evaluated<BigInt> {
    let natural = |n: &BigInt| {
        n.to_biguint().ok_or_else(|| format!("{name} needs numbers that are not negative"))
    };
    Ok(match (name, args) {
        ("min", [a, b]) => a.min(b).clone(),
        ("max", [a, b]) => a.max(b).clone(),
        ("abs", [a]) => a.abs(),
        ("sqrt", [a]) => natural(a)?.sqrt().into(),
        ("bitand", [a, b]) => (natural(a)? & natural(b)?).into(),
        ("bitor", [a, b]) => (natural(a)? | natural(b)?).into(),
        ("bitxor", [a, b]) => (natural(a)? ^ natural(b)?).into(),
        ("felt", [a]) => modulo(a, &prime()),
        ("inverse", [a]) => {
            let a = modulo(a, &prime());
            if a.is_zero() {
                return Err("zero has no inverse".into());
            }
            a.modpow(&(prime() - BigInt::one() - BigInt::one()), &prime())
        }
        _ => return Err(format!("unknown function {name} of {} numbers", args.len())),
    })
}

impl Meaning {
    /// The labels that the function can take, with their lines.
    pub fn labels(&self) -> Vec<(usize, &'static str)> {
        let take = |(line, rule): &(usize, Rule)| match rule {
            Rule::Take(label, ..) => Some((*line, *label)),
            _ => None,
        };
        self.rules.iter().filter_map(take).collect()
    }

    /// The lines of the conditions on inputs.
    pub fn conditions(&self) -> Vec<usize> {
        let given = self.rules.iter().filter(|(_, rule)| matches!(rule, Rule::Given(_)));
        given.map(|(line, _)| *line).collect()
    }

    /// The branch and the outputs for an input. `None` if a `given` condition does not hold.
    /// An error has the line that it comes from.
    pub fn evaluate(
        &self,
        ds: &Descriptions,
        input: &Names,
        ranges: &BTreeMap<String, (BigInt, BigInt)>,
    ) -> Result<Option<Expected>, (usize, String)> {
        let mut names = input.clone();
        for (line, rule) in &self.rules {
            let error = |why| (*line, why);
            let scope = Scope { ds, names: &names, ranges };
            match rule {
                Rule::Given(condition) => {
                    if !scope.truth(condition).map_err(error)? {
                        return Ok(None);
                    }
                }
                Rule::Let(name, e) => {
                    let value = scope.eval(e).map_err(error)?;
                    names.insert((*name).to_owned(), value);
                }
                Rule::Take(label, condition, cells) => {
                    let applies = condition.as_ref().map_or(Ok(true), |c| scope.truth(c));
                    if !applies.map_err(error)? {
                        continue;
                    }
                    let (mut out, mut owed) = (Vec::new(), Vec::new());
                    for (i, cell) in cells.iter().enumerate() {
                        out.push(match cell {
                            Expr::Name("_") => None,
                            Expr::Call("owed", args) if args.len() == 1 => {
                                owed.push(i);
                                None
                            }
                            _ => Some(scope.int(cell).map_err(error)?),
                        });
                    }
                    if !owed.is_empty() {
                        let values = owed_cells(&scope, cells, &out).map_err(error)?;
                        for (i, value) in values {
                            out[i] = Some(value);
                        }
                    }
                    return Ok(Some(Expected { line: *line, label, cells: out, owed }));
                }
            }
        }
        Err((self.line, "no `take` applies to this input".into()))
    }

    /// The owed cells of the `take` on a line, for results that a prover chose.
    pub fn owed(
        &self,
        ds: &Descriptions,
        input: &Names,
        ranges: &BTreeMap<String, (BigInt, BigInt)>,
        line: usize,
        outputs: &[Option<BigInt>],
    ) -> Result<Vec<(usize, BigInt)>, String> {
        let mut names = input.clone();
        for (at, rule) in &self.rules {
            let scope = Scope { ds, names: &names, ranges };
            match rule {
                Rule::Let(name, e) => {
                    let value = scope.eval(e)?;
                    names.insert((*name).to_owned(), value);
                }
                Rule::Take(_, _, cells) if *at == line => {
                    return owed_cells(&scope, cells, outputs);
                }
                _ => {}
            }
        }
        Ok(vec![])
    }

    /// The output cells that no result fixes: the label of the branch, the position, and whether it is
    /// `owed` to a later operation. Cells that are `_` can have any value.
    pub fn open(&self) -> BTreeSet<(&'static str, usize, bool)> {
        let mut out = BTreeSet::new();
        for (_, rule) in &self.rules {
            let Rule::Take(label, _, cells) = rule else { continue };
            for (i, cell) in cells.iter().enumerate() {
                if let Some(owed) = left(cell) {
                    out.insert((*label, i, owed));
                }
            }
        }
        out
    }

    /// The function as propositions in Lean. A cell of a list parameter `p` is `p_0`, an output
    /// cell `out0`. `known` has the generic integers, `inputs` the names of the parameters and of their
    /// cells, `labels` the branches in order.
    pub fn lean(
        &self,
        ds: &Descriptions,
        known: &Names,
        inputs: &BTreeSet<String>,
        ranges: &BTreeMap<String, (BigInt, BigInt)>,
        labels: &[&str],
    ) -> Result<LeanMeaning, (usize, String)> {
        let mut out = LeanMeaning { given: vec![], branches: vec![vec![]; labels.len()] };
        let mut scope = Lean {
            ds,
            known: known.clone(),
            values: inputs.clone(),
            conditions: BTreeSet::new(),
            ranges,
            lets: String::new(),
        };
        let mut before: Vec<String> = Vec::new();
        for (line, rule) in &self.rules {
            let error = |why| (*line, why);
            match rule {
                Rule::Given(e) => out.given.push(scope.closed(&scope.expr(e).map_err(error)?)),
                Rule::Let(name, e) => {
                    let value = scope.expr(e).map_err(error)?;
                    let condition = scope.is_condition(e);
                    // The name now hides an input, a generic integer or a function.
                    scope.values.insert((*name).to_owned());
                    if condition {
                        scope.conditions.insert((*name).to_owned());
                    } else {
                        scope.conditions.remove(*name);
                    }
                    let kind = if condition { "Prop" } else { "Int" };
                    let _ = write!(scope.lets, "let «{name}» : {kind} := {value}; ");
                }
                Rule::Take(label, condition, cells) => {
                    let branch = labels.iter().position(|l| l == label);
                    let branch = branch.ok_or_else(|| (*line, format!("no branch @{label}")))?;
                    let mut all = before.clone();
                    if let Some(c) = condition {
                        let c = scope.expr(c).map_err(error)?;
                        before.push(format!("¬{c}"));
                        all.push(c);
                    }
                    for (i, cell) in cells.iter().enumerate() {
                        all.extend(scope.cell(i, cell).map_err(error)?);
                    }
                    let all = if all.is_empty() { "True".into() } else { all.join(" ∧ ") };
                    let owed = (0..cells.len()).filter(|i| left(&cells[*i]) == Some(true));
                    out.branches[branch].push(Row {
                        cells: cells.len(),
                        owed: owed.collect(),
                        holds: scope.closed(&all),
                    });
                    if condition.is_none() {
                        break;
                    }
                }
            }
        }
        Ok(out)
    }
}

/// The pieces of a Lean relation.
#[derive(Debug, Clone, Default)]
pub struct LeanMeaning {
    /// The preconditions.
    pub given: Vec<String>,
    /// For every branch, its `take` rules. One of them has to hold.
    pub branches: Vec<Vec<Row>>,
}

/// A `take` rule in Lean.
#[derive(Debug, Clone)]
pub struct Row {
    /// The number of output cells.
    pub cells: usize,
    /// The cells that a later operation has to check.
    pub owed: Vec<usize>,
    /// What holds for the cells.
    pub holds: String,
}

/// Whether the operation leaves an output cell open, and then whether it is owed.
fn left(cell: &Expr) -> Option<bool> {
    match cell {
        Expr::Name("_") => Some(false),
        Expr::Call("owed", _) => Some(true),
        _ => None,
    }
}

/// Writes expressions as Lean text.
struct Lean<'a> {
    ds: &'a Descriptions,
    known: Names,
    /// Names of inputs and of `let`. As in a run, they come before generic integers and functions.
    values: BTreeSet<String>,
    /// Those that stand for a condition.
    conditions: BTreeSet<String>,
    ranges: &'a BTreeMap<String, (BigInt, BigInt)>,
    lets: String,
}

impl Lean<'_> {
    fn closed(&self, text: &str) -> String {
        format!("({}{text})", self.lets)
    }

    /// The value of an expression that uses no input and no `let`.
    fn fixed(&self, e: &Expr) -> Option<Number> {
        if self.uses_a_value(e) {
            return None;
        }
        Scope { ds: self.ds, names: &self.known, ranges: self.ranges }.eval(e).ok()
    }

    fn uses_a_value(&self, e: &Expr) -> bool {
        match e {
            Expr::Name(name) => self.values.contains(*name),
            // `lo` and `up` take the name of a type.
            Expr::Call("lo" | "up", _) | Expr::Int(_) | Expr::Text(_) | Expr::Tag(_) => false,
            Expr::Call(_, es) | Expr::List(es) => es.iter().any(|e| self.uses_a_value(e)),
            Expr::Infix(_, a, b) | Expr::Index(a, b) => {
                self.uses_a_value(a) || self.uses_a_value(b)
            }
            Expr::Negate(e) | Expr::Not(e) | Expr::Splat(e) => self.uses_a_value(e),
        }
    }

    fn constant(&self, e: &Expr) -> Option<BigInt> {
        match self.fixed(e) {
            Some(Number::Int(n)) => Some(n),
            _ => None,
        }
    }

    /// Whether an expression is a condition and not a number.
    fn is_condition(&self, e: &Expr) -> bool {
        if let Some(value) = self.fixed(e) {
            return matches!(value, Number::Bool(_));
        }
        match e {
            Expr::Not(_) => true,
            Expr::Infix(op, ..) => !matches!(
                op,
                Infix::Add | Infix::Sub | Infix::Mul | Infix::Div | Infix::Rem | Infix::Pow
            ),
            Expr::Name(name) => self.conditions.contains(*name),
            Expr::Call("if", args) => args.get(1).is_some_and(|e| self.is_condition(e)),
            _ => false,
        }
    }

    /// What holds for output cell `i`.
    fn cell(&self, i: usize, cell: &Expr) -> Evaluated<Option<String>> {
        Ok(match cell {
            Expr::Name("_") | Expr::Call("owed", _) => None,
            // The root is the only number with this property.
            Expr::Call("sqrt", args) if args.len() == 1 => {
                let (e, x) = (self.expr(&args[0])?, format!("(out{i}.val : Int)"));
                Some(format!("{x} * {x} ≤ {e} ∧ {e} < ({x} + 1) * ({x} + 1)"))
            }
            _ => Some(format!("out{i} = Felt.ofInt {}", self.expr(cell)?)),
        })
    }

    fn expr(&self, e: &Expr) -> Evaluated<String> {
        match self.fixed(e) {
            Some(Number::Int(n)) if n.is_negative() => return Ok(format!("({n})")),
            Some(Number::Int(n)) => return Ok(n.to_string()),
            Some(Number::Bool(b)) => return Ok(if b { "True".into() } else { "False".into() }),
            Some(Number::List(_)) | None => {}
        }
        let go = |e: &Expr| self.expr(e);
        Ok(match e {
            Expr::Negate(e) => format!("(-{})", go(e)?),
            Expr::Not(e) => format!("(¬{})", go(e)?),
            Expr::Infix(op, a, b) => {
                let positive = self.constant(b).is_some_and(|n| n.is_positive());
                let (a, b) = (go(a)?, go(b)?);
                let symbol = match op {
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
                    // For a positive divisor, Lean's operators also round down.
                    Infix::Div if positive => "/",
                    Infix::Rem if positive => "%",
                    Infix::Div => return Ok(format!("(Int.fdiv {a} {b})")),
                    Infix::Rem => return Ok(format!("(Int.fmod {a} {b})")),
                    Infix::Pow => return Ok(format!("({a} ^ ({b} : Int).toNat)")),
                };
                format!("({a} {symbol} {b})")
            }
            Expr::Index(list, index) => {
                let (Expr::Name(list), Expr::Int(index)) = (&**list, &**index) else {
                    return Err("only a parameter's cell with a fixed index has a Lean form".into());
                };
                format!("«{list}_{index}»")
            }
            Expr::Name(name) if self.values.contains(*name) => format!("«{name}»"),
            Expr::Name(name) => return Err(format!("unknown name {name}")),
            Expr::Call("if", args) if args.len() == 3 => {
                format!("(if {} then {} else {})", go(&args[0])?, go(&args[1])?, go(&args[2])?)
            }
            Expr::Call(name @ ("min" | "max"), args) if args.len() == 2 => {
                format!("({name} {} {})", go(&args[0])?, go(&args[1])?)
            }
            Expr::Call("abs", args) if args.len() == 1 => {
                format!("(({}).natAbs : Int)", go(&args[0])?)
            }
            Expr::Call("felt", args) if args.len() == 1 => {
                format!("({} % {})", go(&args[0])?, prime())
            }
            Expr::Call(name, _) => return Err(format!("{name} has no Lean form here")),
            _ => return Err("not a number".into()),
        })
    }
}
