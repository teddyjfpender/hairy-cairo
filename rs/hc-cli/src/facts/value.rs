//! What is known about a value on all runs that come to a statement.
//!
//! A [`Val`] stands for a set of values, and the real one is always in it. [`Val::Mix`] is every
//! value. So a rule that says too little is right, and a rule that says too much is a fault.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use num_bigint::BigUint;

/// Where a value comes from. An unknown value keeps this for the reader of the report.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Sources(u8);

impl Sources {
    pub(super) const NONE: Self = Self(0);
    pub(super) const ARGUMENTS: Self = Self(1);
    pub(super) const CALLER: Self = Self(2);
    pub(super) const ACCOUNT: Self = Self(4);
    pub(super) const STORAGE: Self = Self(8);
    pub(super) const ANSWERS: Self = Self(16);
    pub(super) const NETWORK: Self = Self(32);

    pub(super) const fn with(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub(super) const fn meets(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    /// Words for a reader.
    pub(super) fn words(self) -> Vec<&'static str> {
        [
            (Self::ARGUMENTS, "arguments"),
            (Self::CALLER, "caller"),
            (Self::ACCOUNT, "account"),
            (Self::STORAGE, "storage"),
            (Self::ANSWERS, "answers of calls"),
            (Self::NETWORK, "block or transaction"),
        ]
        .into_iter()
        .filter_map(|(source, word)| self.meets(source).then_some(word))
        .collect()
    }
}

/// Members, elements or alternatives. They share memory.
pub(super) type Vals = Rc<[Val]>;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Val {
    /// Any value.
    Mix(Sources),
    /// The system pointer. Only an operation that takes it can make a system call.
    System,
    /// This number, as a field element.
    Num(Rc<BigUint>),
    /// One cell with a value that has a name.
    Term(Rc<Term>),
    /// One of these cells.
    OneOf(Vals),
    /// A struct, a tuple or a fixed-size array.
    Struct(Vals),
    /// An enum value with one of these variants.
    Enum(Rc<BTreeMap<usize, Case>>),
    /// An array or a span of it.
    Array(Rc<Array>),
}

/// A variant that is possible.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Case {
    pub(super) value: Val,
    /// What holds if the value has this variant.
    pub(super) facts: Facts,
}

/// Elements in their order. With `rest`, any number of others follow.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Array {
    pub(super) items: Vec<Val>,
    pub(super) rest: Option<Val>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Term {
    /// The felt of the call data at this position.
    Argument(usize),
    /// All of the call data from this position on. Stands in for an array.
    ArgumentsFrom(usize),
    /// The data of a panic that a called function made. The report has it at that function.
    Raised,
    /// A field of the execution info.
    Field(&'static str),
    /// Some value that storage had at this address during the run.
    Stored(Val),
    /// The error data of this system call.
    Failure(Rc<str>),
    /// A Pedersen hash.
    Hash(Val, Val),
    /// A result of the Poseidon permutation, by its position.
    Sponge(usize, [Val; 3]),
    /// A storage address and a distance from it.
    Offset(Val, Val),
    /// A difference in the field.
    Minus(Val, Val),
    /// Some value that was computed from this cell and from constants.
    From(Val),
}

/// Terms that are nested deeper than this become unknown values.
const DEPTH: usize = 7;
/// Most alternatives for a cell, before it becomes an unknown value.
const CHOICES: usize = 6;
/// Most elements of an array that are kept apart.
pub(super) const ELEMENTS: usize = 64;

impl Val {
    pub(super) fn number(n: impl Into<BigUint>) -> Self {
        Self::Num(Rc::new(n.into()))
    }

    pub(super) fn structure(parts: Vec<Self>) -> Self {
        Self::Struct(parts.into())
    }

    /// An enum value of which nothing but the variant is new.
    pub(super) fn variant(index: usize, value: Self) -> Self {
        Self::Enum(Rc::new(BTreeMap::from([(index, Case { value, facts: Facts::default() })])))
    }

    pub(super) fn array(items: Vec<Self>, rest: Option<Self>) -> Self {
        Self::Array(Rc::new(Array { items, rest }))
    }

    pub(super) fn field(name: &'static str) -> Self {
        Self::Term(Rc::new(Term::Field(name)))
    }

    /// A value with a name, or an unknown one if the name gets too long.
    pub(super) fn term(term: Term) -> Self {
        let value = Self::Term(Rc::new(term));
        if value.depth(DEPTH + 1) > DEPTH { Self::Mix(value.sources()) } else { value }
    }

    fn depth(&self, limit: usize) -> usize {
        if limit == 0 {
            return 1;
        }
        let deep = |v: &Self| v.depth(limit - 1);
        1 + match self {
            Self::Term(term) => match &**term {
                Term::Stored(v) | Term::From(v) => deep(v),
                Term::Hash(a, b) | Term::Offset(a, b) | Term::Minus(a, b) => deep(a).max(deep(b)),
                Term::Sponge(_, vs) => vs.iter().map(deep).max().unwrap_or(0),
                _ => 0,
            },
            Self::OneOf(vs) | Self::Struct(vs) => vs.iter().map(deep).max().unwrap_or(0),
            Self::Enum(cases) => cases.values().map(|case| deep(&case.value)).max().unwrap_or(0),
            Self::Array(list) => list.items.iter().chain(&list.rest).map(deep).max().unwrap_or(0),
            Self::Mix(_) | Self::System | Self::Num(_) => 0,
        }
    }

    pub(super) fn sources(&self) -> Sources {
        let all = |vs: &mut dyn Iterator<Item = &Self>| {
            vs.fold(Sources::NONE, |known, v| known.with(v.sources()))
        };
        match self {
            Self::Mix(sources) => *sources,
            Self::System | Self::Num(_) => Sources::NONE,
            Self::Term(term) => match &**term {
                Term::Argument(_) | Term::ArgumentsFrom(_) => Sources::ARGUMENTS,
                Term::Field("caller") => Sources::CALLER,
                Term::Field("account") => Sources::ACCOUNT,
                Term::Field(_) => Sources::NETWORK,
                Term::Stored(at) => Sources::STORAGE.with(at.sources()),
                Term::Failure(_) | Term::Raised => Sources::ANSWERS,
                Term::From(v) => v.sources(),
                Term::Hash(a, b) | Term::Offset(a, b) | Term::Minus(a, b) => {
                    a.sources().with(b.sources())
                }
                Term::Sponge(_, vs) => all(&mut vs.iter()),
            },
            Self::OneOf(vs) | Self::Struct(vs) => all(&mut vs.iter()),
            Self::Enum(cases) => all(&mut cases.values().map(|case| &case.value)),
            Self::Array(list) => all(&mut list.items.iter().chain(&list.rest)),
        }
    }

    /// Whether a value that storage had at one of these addresses is in a cell.
    pub(super) fn is_from(&self, addresses: &BTreeSet<Self>) -> bool {
        match self {
            Self::Term(term) => match &**term {
                Term::Stored(at) => addresses.contains(at) || at.is_from(addresses),
                Term::From(v) => v.is_from(addresses),
                Term::Hash(a, b) | Term::Offset(a, b) | Term::Minus(a, b) => {
                    a.is_from(addresses) || b.is_from(addresses)
                }
                Term::Sponge(_, vs) => vs.iter().any(|v| v.is_from(addresses)),
                _ => false,
            },
            Self::OneOf(vs) => vs.iter().any(|v| v.is_from(addresses)),
            _ => false,
        }
    }

    /// Whether the system pointer is in it.
    pub(super) fn has_system(&self) -> bool {
        match self {
            Self::System => true,
            Self::Struct(vs) | Self::OneOf(vs) => vs.iter().any(Self::has_system),
            Self::Enum(cases) => cases.values().any(|case| case.value.has_system()),
            Self::Array(list) => list.items.iter().chain(&list.rest).any(Self::has_system),
            Self::Mix(_) | Self::Num(_) | Self::Term(_) => false,
        }
    }

    /// Forget everything but the sources and the system pointer.
    pub(super) fn blurred(&self) -> Self {
        self.blurred_with(self)
    }

    /// One of the two, without anything that is known. The system pointer never gets lost.
    fn blurred_with(&self, other: &Self) -> Self {
        if self.has_system() || other.has_system() {
            Self::System
        } else {
            Self::Mix(self.sources().with(other.sources()))
        }
    }

    /// Whether it is one cell with something known about it.
    fn is_cell(&self) -> bool {
        match self {
            Self::Term(term) => !matches!(**term, Term::ArgumentsFrom(_) | Term::Raised),
            Self::Num(_) | Self::OneOf(_) => true,
            _ => false,
        }
    }

    /// The alternatives of a cell.
    pub(super) fn choices(&self) -> &[Self] {
        match self {
            Self::OneOf(vs) => vs,
            one => std::slice::from_ref(one),
        }
    }

    /// Whether `other` is one of the values that this stands for, as far as the forms show it.
    pub(super) fn covers(&self, other: &Self) -> bool {
        if self == other {
            return true;
        }
        match (self, other) {
            (Self::Mix(all), _) => all.with(other.sources()) == *all,
            (_, Self::OneOf(vs)) => vs.iter().all(|v| self.covers(v)),
            (Self::OneOf(vs), _) => vs.iter().any(|v| v.covers(other)),
            (Self::Term(a), Self::Term(b)) => match (&**a, &**b) {
                (Term::Hash(a, b), Term::Hash(c, d))
                | (Term::Offset(a, b), Term::Offset(c, d))
                | (Term::Minus(a, b), Term::Minus(c, d)) => a.covers(c) && b.covers(d),
                (Term::Stored(a), Term::Stored(b)) | (Term::From(a), Term::From(b)) => a.covers(b),
                (Term::Sponge(i, a), Term::Sponge(j, b)) => {
                    i == j && a.iter().zip(b).all(|(a, b)| a.covers(b))
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// The elements, if this is an array of which something is known.
    pub(super) fn elements(&self) -> Option<Rc<Array>> {
        match self {
            Self::Array(list) => Some(Rc::clone(list)),
            Self::Term(term) => match **term {
                Term::ArgumentsFrom(_) => Some(Rc::new(Array {
                    items: vec![],
                    rest: Some(Self::Mix(Sources::ARGUMENTS)),
                })),
                _ => None,
            },
            _ => None,
        }
    }

    /// Both values are possible.
    pub(super) fn or(&self, other: &Self) -> Self {
        if self == other {
            return self.clone();
        }
        if self.is_cell() && other.is_cell() {
            let all: BTreeSet<Self> =
                self.choices().iter().chain(other.choices()).cloned().collect();
            if all.len() <= CHOICES {
                return Self::OneOf(all.into_iter().collect());
            }
            return self.merged(other);
        }
        match (self, other) {
            (Self::Struct(a), Self::Struct(b)) if a.len() == b.len() => {
                Self::Struct(a.iter().zip(b.iter()).map(|(a, b)| a.or(b)).collect())
            }
            (Self::Enum(a), Self::Enum(b)) => {
                let mut out = BTreeMap::clone(a);
                for (index, case) in b.iter() {
                    out.entry(*index).and_modify(|old| *old = old.or(case)).or_insert(case.clone());
                }
                Self::Enum(Rc::new(out))
            }
            _ => match (self.elements(), other.elements()) {
                (Some(a), Some(b)) => Self::Array(Rc::new(a.or(&b))),
                _ => self.blurred_with(other),
            },
        }
    }

    /// Like [`Self::or`], and a cell that differs becomes an unknown value at once. A chain of these
    /// ends soon.
    pub(super) fn widened(&self, other: &Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a.clone(),
            (Self::Struct(a), Self::Struct(b)) if a.len() == b.len() => {
                Self::Struct(a.iter().zip(b.iter()).map(|(a, b)| a.widened(b)).collect())
            }
            (a, b) if a.is_cell() && b.is_cell() => a.merged(b),
            _ => match (self.elements(), other.elements()) {
                (Some(a), Some(b)) => {
                    let all = a.items.iter().chain(&a.rest).chain(&b.items).chain(&b.rest);
                    Self::array(vec![], all.cloned().reduce(|a, b| a.widened(&b)))
                }
                _ => self.blurred_with(other),
            },
        }
    }

    /// One cell for all alternatives of both. Values that were computed in the same way keep that.
    fn merged(&self, other: &Self) -> Self {
        let two = |a: Self, b: Self| match (&a, &b) {
            _ if a == b => a,
            (Self::Term(one), Self::Term(two)) => {
                one.merged(two).map_or_else(|| a.blurred_with(&b), Self::term)
            }
            _ => a.blurred_with(&b),
        };
        let all = self.choices().iter().chain(other.choices()).cloned();
        all.reduce(two).unwrap_or(Self::Mix(Sources::NONE))
    }

    /// A value that an operation computes from these operands in a way that the analysis does not follow.
    pub(super) fn computed(operands: &[Self]) -> Self {
        let mut cells = BTreeSet::new();
        let all = operands.iter().fold(Sources::NONE, |known, v| known.with(v.sources()));
        if !operands.iter().all(|v| v.cells(&mut cells)) {
            return Self::Mix(all);
        }
        let mut cells = cells.into_iter();
        match (cells.next(), cells.next()) {
            (Some(one), None) => Self::term(Term::From(one)),
            _ => Self::Mix(all),
        }
    }

    /// Collect the cells that are no numbers. False if something else is in the value.
    fn cells(&self, out: &mut BTreeSet<Self>) -> bool {
        match self {
            Self::Num(_) => true,
            Self::Mix(sources) => *sources == Sources::NONE,
            Self::Struct(vs) | Self::OneOf(vs) => vs.iter().all(|v| v.cells(out)),
            Self::Term(term) => {
                if let Term::From(v) = &**term {
                    return v.cells(out);
                }
                out.insert(self.clone());
                self.is_cell()
            }
            _ => false,
        }
    }

    /// Note in all enum values what was known when they were made. It gets lost where two paths come
    /// together, but whoever sees such a variant later knows it again.
    pub(super) fn remember(&self, facts: &Facts) -> Self {
        match self {
            _ if facts.is_empty() => self.clone(),
            Self::Enum(cases) => Self::Enum(Rc::new(
                cases
                    .iter()
                    .map(|(index, case)| {
                        let value = case.value.remember(facts);
                        (*index, Case { value, facts: case.facts.and(facts) })
                    })
                    .collect(),
            )),
            Self::Struct(vs) => Self::Struct(vs.iter().map(|v| v.remember(facts)).collect()),
            _ => self.clone(),
        }
    }
}

impl Term {
    /// A term that stands for both, if they have the same form.
    fn merged(&self, other: &Self) -> Option<Self> {
        Some(match (self, other) {
            (Self::Stored(a), Self::Stored(b)) => Self::Stored(a.widened(b)),
            (Self::From(a), Self::From(b)) => Self::From(a.widened(b)),
            (Self::Hash(a, b), Self::Hash(c, d)) => Self::Hash(a.widened(c), b.widened(d)),
            (Self::Offset(a, b), Self::Offset(c, d)) => Self::Offset(a.widened(c), b.widened(d)),
            (Self::Minus(a, b), Self::Minus(c, d)) => Self::Minus(a.widened(c), b.widened(d)),
            (Self::Sponge(i, a), Self::Sponge(j, b)) if i == j => {
                Self::Sponge(*i, std::array::from_fn(|k| a[k].widened(&b[k])))
            }
            _ => return None,
        })
    }
}

impl Case {
    fn or(&self, other: &Self) -> Self {
        Self { value: self.value.or(&other.value), facts: self.facts.or(&other.facts) }
    }
}

impl Array {
    /// The number of elements, if it is known.
    pub(super) fn len(&self) -> Option<usize> {
        self.rest.is_none().then_some(self.items.len())
    }

    /// What all elements have in common.
    pub(super) fn any(&self) -> Option<Val> {
        self.items.iter().chain(&self.rest).cloned().reduce(|a, b| a.or(&b))
    }

    /// Elements that both have in front stay apart.
    fn or(&self, other: &Self) -> Self {
        let common = self.items.len().min(other.items.len());
        let items: Vec<Val> = self.items.iter().zip(&other.items).map(|(a, b)| a.or(b)).collect();
        let left = self.items[common..].iter().chain(&self.rest);
        let all = left.chain(&other.items[common..]).chain(&other.rest);
        Self { items, rest: all.cloned().reduce(|a, b| a.or(&b)) }
    }

    /// The array with one more element.
    pub(super) fn and(&self, last: &Val) -> Self {
        match &self.rest {
            None if self.items.len() < ELEMENTS => {
                let items = self.items.iter().chain([last]).cloned().collect();
                Self { items, rest: None }
            }
            None => Self { items: self.items.clone(), rest: Some(last.clone()) },
            Some(rest) => Self { items: self.items.clone(), rest: Some(rest.or(last)) },
        }
    }
}

/// A comparison of two cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Relation {
    Equal,
    Differ,
    Below,
    AtLeast,
}

/// A comparison that the run made, with this answer.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Test {
    pub(super) left: Val,
    pub(super) relation: Relation,
    pub(super) right: Val,
}

impl Test {
    pub(super) fn sources(&self) -> Sources {
        self.left.sources().with(self.right.sources())
    }

    /// Whether it checks who calls: the caller or the account is some value, or a flag of it is set. A
    /// comparison of amounts, such as a balance of the caller, is no such check.
    pub(super) fn checks_caller(&self) -> bool {
        let zero = |v: &Val| matches!(v, Val::Num(n) if n.bits() == 0);
        let flag = zero(&self.left) || zero(&self.right);
        self.sources().meets(Sources::CALLER.with(Sources::ACCOUNT))
            && match self.relation {
                Relation::Equal => true,
                Relation::Differ => flag,
                Relation::Below | Relation::AtLeast => false,
            }
    }

    /// The same for the first felt of the call data. For a message from L1 this is the sender.
    pub(super) fn checks_sender(&self) -> bool {
        let sender = |v: &Val| matches!(v, Val::Term(t) if **t == Term::Argument(0));
        self.relation == Relation::Equal && (sender(&self.left) || sender(&self.right))
    }
}

/// One of these tests had this answer.
pub(super) type Fact = Rc<BTreeSet<Test>>;

/// What holds on every path. An empty set says nothing.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct Facts(Rc<BTreeSet<Fact>>);

/// Facts are left out beyond this number. That says less, which is always right.
const FACTS: usize = 48;
/// Whose tests are kept when each of two paths has one of its own.
const CALLERS: Sources = Sources::CALLER.with(Sources::ACCOUNT);
/// Tests in one fact.
const TESTS: usize = 4;

impl Facts {
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &Fact> {
        self.0.iter()
    }

    /// Both hold.
    pub(super) fn and(&self, other: &Self) -> Self {
        if other.is_empty() || self == other {
            return self.clone();
        }
        if self.is_empty() {
            return other.clone();
        }
        let mut all = BTreeSet::clone(&self.0);
        for fact in other.0.iter() {
            if all.len() < FACTS {
                all.insert(Rc::clone(fact));
            }
        }
        Self(Rc::new(all))
    }

    pub(super) fn with(&self, test: Test) -> Self {
        self.and(&Self(Rc::new(BTreeSet::from([Rc::new(BTreeSet::from([test]))]))))
    }

    /// One of the two holds. Both keep what they have in common. If each side tested the caller in a
    /// way of its own, one of these tests had its answer.
    pub(super) fn or(&self, other: &Self) -> Self {
        if self == other {
            return self.clone();
        }
        let mut all: BTreeSet<Fact> = self.0.intersection(&other.0).cloned().collect();
        let who = |test: &Test| {
            test.checks_caller() || test.checks_sender() || test.sources().meets(CALLERS)
        };
        let caller = |fact: &&Fact| fact.iter().all(who);
        for a in self.0.difference(&other.0).filter(caller) {
            for b in other.0.difference(&self.0).filter(caller) {
                let both: BTreeSet<Test> = a.union(b).cloned().collect();
                let known = all.iter().any(|fact| fact.is_subset(&both));
                if both.len() <= TESTS && all.len() < FACTS && !known && !always(&both) {
                    all.insert(Rc::new(both));
                }
            }
        }
        Self(Rc::new(all))
    }

    /// What this has and `other` has not.
    pub(super) fn without(&self, other: &Self) -> Self {
        if other.is_empty() {
            return self.clone();
        }
        Self(Rc::new(self.0.difference(&other.0).cloned().collect()))
    }
}

/// Whether two of the tests are opposites, so that one of them always holds.
fn always(tests: &BTreeSet<Test>) -> bool {
    let opposite = |relation| match relation {
        Relation::Equal => Relation::Differ,
        Relation::Differ => Relation::Equal,
        Relation::Below => Relation::AtLeast,
        Relation::AtLeast => Relation::Below,
    };
    tests
        .iter()
        .any(|test| tests.contains(&Test { relation: opposite(test.relation), ..test.clone() }))
}
