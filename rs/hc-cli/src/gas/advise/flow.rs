//! Values that a function computes again although nothing can have changed them.
//!
//! The walk follows the order of evaluation of one function. It keeps each storage read, address,
//! hash and call without effects until something can change the result: a write to a place with
//! the same name, a call of another contract, or a new value for a variable that it depends on.
//! A repetition after such a point is not reported as a saving. It is listed with the reason.
//!
//! Some values are computed on every way through an `if` or a `match`, or inside of a block. The
//! walk then looks for a line before that part where the value is the same. If there is none, a
//! repetition after the part is listed with the reason.

use std::collections::{BTreeMap, BTreeSet};

use super::effects::{Cell, Effect, Function, GETTERS, Library, simple_let};
use super::suggest::list;
use super::tree::{Node, Tree, View};
use super::types::Types;

/// What a value is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Class {
    /// The content of a storage place.
    Storage,
    /// The address of an entry of a map.
    Address,
    /// The caller, the block or another fact about the transaction.
    Info,
    /// The result of a function that only reads.
    Call,
}

/// How the source spells an address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Form {
    /// `map.entry(key)`, or any value that is not an address.
    Whole,
    /// `map.read(key)`
    Read,
    /// `map.write(key, value)`
    Write,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Use {
    pub(super) node: Node,
    pub(super) form: Form,
}

/// A value and the places that compute it again.
#[derive(Clone, Debug)]
pub(super) struct Origin {
    pub(super) class: Class,
    pub(super) key: String,
    /// A name for a new variable, and the names of the storage members.
    pub(super) names: Vec<String>,
    /// The storage that the value depends on. Only for calls: `None` means all storage.
    reads: Option<BTreeSet<String>>,
    uses: BTreeSet<String>,
    pub(super) first: Use,
    /// The value that was written, if the first place is a write.
    pub(super) written: Option<Node>,
    /// The variable that holds the value.
    pub(super) bound: Option<String>,
    /// A new variable can be declared before this statement. Otherwise the reason why not.
    pub(super) statement: Result<Node, &'static str>,
    pub(super) again: Vec<Use>,
    /// The other ways to the later lines compute the value here, each one time.
    pub(super) also: Vec<Use>,
    /// The origins on the ways through a part, if this is the value before that part.
    parts: Vec<usize>,
}

const MAY_NOT_RUN: &str = "it may not run";
const NOT_BEFORE: &str = "its statement changes something first";

impl Origin {
    fn new(
        class: Class,
        key: &str,
        names: Vec<String>,
        uses: BTreeSet<String>,
        first: Use,
    ) -> Self {
        let (reads, written, bound, statement) = (None, None, None, Err(MAY_NOT_RUN));
        let (key, again, also, parts) = (key.to_owned(), Vec::new(), Vec::new(), Vec::new());
        Self {
            class,
            key,
            names,
            reads,
            uses,
            first,
            written,
            bound,
            statement,
            again,
            also,
            parts,
        }
    }

    /// No variable can hold the value at the first place.
    fn is_out_of_reach(&self) -> bool {
        self.bound.is_none() && self.statement.is_err()
    }
}

/// A read in a loop whose place does not change in the loop.
#[derive(Clone, Debug)]
pub(super) struct Hoist {
    pub(super) key: String,
    pub(super) class: Class,
    pub(super) names: Vec<String>,
    /// The statement of the loop.
    pub(super) statement: Node,
    pub(super) uses: Vec<Use>,
}

/// A repetition that is not safe to remove.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Refusal {
    pub(super) node: Node,
    pub(super) key: String,
    pub(super) reason: String,
}

/// A write of a struct that is made of an earlier read.
#[derive(Clone, Debug)]
pub(super) struct Rewrite {
    pub(super) write: Node,
    pub(super) value: Node,
    /// The read, if its members still have these values at the write. Otherwise the reason why not.
    pub(super) read: Result<Node, String>,
}

#[derive(Debug, Default)]
pub(super) struct Found {
    pub(super) rewrites: Vec<Rewrite>,
    pub(super) origins: Vec<Origin>,
    pub(super) hoists: Vec<Hoist>,
    pub(super) refusals: BTreeSet<Refusal>,
}

type Id = (Class, String);

/// Something that can give a value another content.
#[derive(Clone, Debug)]
enum Change {
    /// A variable has a new value, or a new variable has this name.
    Name(String),
    Storage(Effect),
}

impl Change {
    fn touches(&self, origin: &Origin) -> bool {
        match self {
            Self::Name(name) => origin.uses.contains(name),
            Self::Storage(effect) => {
                matches!(origin.class, Class::Storage | Class::Call)
                    && (effect.calls_out.is_some()
                        || effect.writes_any.is_some()
                        || match (&origin.reads, origin.class) {
                            (Some(reads), _) => {
                                reads.iter().any(|name| effect.writes.contains(name))
                            }
                            // The function can read all storage.
                            (None, Class::Call) => true,
                            (None, _) => meets(effect, &origin.names),
                        })
            }
        }
    }
}

/// A value that lines in an inner part have. No variable of this block holds it.
#[derive(Clone, Debug)]
struct Inner {
    origins: BTreeSet<usize>,
    /// Every way to the current line goes through one of them.
    always: bool,
    /// Another way ends before the current line. It would pay for a value before the part.
    ends: bool,
}

#[derive(Clone, Debug, Default)]
struct State {
    known: BTreeMap<Id, usize>,
    inner: BTreeMap<Id, Inner>,
    /// Why a value is no longer known.
    lost: BTreeMap<String, String>,
    /// All changes on the ways to this point.
    log: Vec<Change>,
    /// Nothing runs after this point.
    ended: bool,
}

impl State {
    fn origins(&self, id: &Id) -> Option<Inner> {
        let known =
            self.known.get(id).map(|&at| Inner { origins: [at].into(), always: true, ends: false });
        known.or_else(|| self.inner.get(id).cloned())
    }
}

/// What a loop changes.
#[derive(Debug)]
struct Loop {
    effect: Effect,
    changed: BTreeSet<String>,
    statement: Option<Node>,
}

#[derive(Debug)]
struct Walk<'a> {
    library: &'a Library,
    types: &'a Types,
    tree: &'a Tree,
    function: &'a Function,
    state: State,
    /// The statement that is certain to compute what comes next, and the number of changes before
    /// it.
    place: Option<(Node, usize)>,
    loops: Vec<Loop>,
    found: Found,
}

pub(super) fn walk(library: &Library, types: &Types, tree: &Tree, function: &Function) -> Found {
    let state = State::default();
    let (loops, found) = (Vec::new(), Found::default());
    let mut walk = Walk { library, types, tree, function, state, place: None, loops, found };
    if !library.has_silent_effects() {
        walk.block(function.body);
    }
    walk.found.gather();
    walk.found
}

impl Found {
    /// A value before a part takes over the repetitions inside of the part.
    fn gather(&mut self) {
        for at in (0..self.origins.len()).rev() {
            let mut parts = std::mem::take(&mut self.origins[at].parts);
            if self.origins[at].again.is_empty() || parts.is_empty() {
                continue;
            }
            let (mut first, mut again) = (Vec::new(), Vec::new());
            while let Some(part) = parts.pop() {
                let part = &mut self.origins[part];
                again.append(&mut part.again);
                if part.parts.is_empty() {
                    first.push(part.first);
                }
                parts.append(&mut part.parts);
            }
            first.sort_by_key(|one| one.node);
            let origin = &mut self.origins[at];
            origin.again.append(&mut again);
            origin.again.sort_by_key(|one| one.node);
            origin.first = first.remove(0);
            origin.also = first;
        }
    }
}

fn meets(effect: &Effect, names: &[String]) -> bool {
    if names.is_empty() {
        return !effect.writes.is_empty();
    }
    names.iter().any(|name| effect.writes.contains(name))
}

impl Walk<'_> {
    // --- Changes ---

    fn change(&mut self, name: &str) {
        let change = Change::Name(name.to_owned());
        let origins = &self.found.origins;
        self.state.known.retain(|_, &mut at| {
            !change.touches(&origins[at]) && origins[at].bound.as_deref() != Some(name)
        });
        self.state
            .inner
            .retain(|_, inner| !inner.origins.iter().any(|&at| change.touches(&origins[at])));
        self.state.log.push(change);
        // The key means another place now, so a repetition is no longer one.
        let word = |c: char| c.is_alphanumeric() || c == '_';
        self.state.lost.retain(|key, _| !key.split(|c| !word(c)).any(|part| part == name));
    }

    fn apply(&mut self, effect: &Effect, node: Node) {
        if effect.keeps_storage() {
            return;
        }
        let origins = &self.found.origins;
        let all = effect.calls_out.as_ref().or(effect.writes_any.as_ref());
        let reason = format!(
            "{} on line {}",
            all.map_or("a write to the same variable", String::as_str),
            self.tree.line_of(node)
        );
        let change = Change::Storage(effect.clone());
        let lost = &mut self.state.lost;
        let touched = |at: &usize| change.touches(&origins[*at]);
        let mut stays = |(class, key): &Id, touched: bool| {
            if touched && *class == Class::Storage {
                lost.insert(key.clone(), reason.clone());
            }
            !touched
        };
        self.state.known.retain(|id, at| stays(id, touched(at)));
        self.state.inner.retain(|id, inner| stays(id, inner.origins.iter().any(touched)));
        self.state.log.push(change);
    }

    // --- Control flow ---

    /// Run a part that may not run, or that runs with other variables.
    fn aside(&mut self, part: impl FnOnce(&mut Self)) -> State {
        let (state, place) = (self.state.clone(), self.place.take());
        part(self);
        self.place = place;
        std::mem::replace(&mut self.state, state)
    }

    /// Go on after a part that has several ways through it. The current state is the one before
    /// the part, and each way started with it.
    fn join(&mut self, ways: Vec<State>) {
        if ways.is_empty() {
            return;
        }
        let all = ways.iter().all(|way| !way.ended);
        let ways: Vec<State> = ways.into_iter().filter(|way| !way.ended).collect();
        let Some(one) = ways.first() else {
            self.state.ended = true;
            return;
        };
        let start = self.state.log.len();
        let mut next = State { log: self.state.log.clone(), ..State::default() };
        let same = |(id, at): &(&Id, &usize)| {
            self.state.known.get(id) == Some(at)
                && ways.iter().all(|way| way.known.get(id) == Some(at))
        };
        next.known = one.known.iter().filter(same).map(|(id, &at)| (id.clone(), at)).collect();
        for way in &ways {
            next.log.extend(way.log.iter().skip(start).cloned());
            next.lost.extend(way.lost.clone());
        }
        let ids: BTreeSet<Id> =
            ways.iter().flat_map(|way| way.known.keys().chain(way.inner.keys())).cloned().collect();
        for id in ids {
            let lost = id.0 == Class::Storage && next.lost.contains_key(&id.1);
            if !lost && !next.known.contains_key(&id) {
                self.settle(id, &ways, all, &mut next);
            }
        }
        self.state = next;
    }

    /// Find out what is left of a value that some ways through a part have.
    fn settle(&mut self, id: Id, ways: &[State], all: bool, next: &mut State) {
        let mut inner = Inner { origins: BTreeSet::new(), always: true, ends: !all };
        for way in ways {
            match way.origins(&id) {
                Some(more) => {
                    inner.origins.extend(more.origins);
                    inner.always &= more.always;
                    inner.ends |= more.ends;
                }
                None => inner.always = false,
            }
        }
        // A line before the part had it already, so no line of the part is the first.
        let old = self.state.origins(&id);
        let is_new = old.is_none_or(|old| old.origins.is_disjoint(&inner.origins));
        let origins = &mut self.found.origins;
        let same = |from: usize| {
            let log = || ways.iter().flat_map(|way| way.log.iter().skip(from));
            inner.origins.iter().all(|&at| !log().any(|change| change.touches(&origins[at])))
        };
        let place =
            self.place.filter(|&(_, from)| inner.always && !inner.ends && is_new && same(from));
        let first = inner.origins.first().map(|&at| origins[at].clone());
        if let (Some((statement, _)), Some(first)) = (place, first) {
            next.known.insert(id, origins.len());
            origins.push(Origin {
                written: None,
                bound: None,
                statement: Ok(statement),
                again: Vec::new(),
                also: Vec::new(),
                parts: inner.origins.into_iter().collect(),
                ..first
            });
        } else {
            next.inner.insert(id, inner);
        }
    }

    fn block(&mut self, block: Node) {
        let Some(list) = self.tree.child(block, "StatementList") else { return };
        let place = self.place.take();
        let before = self.state.clone();
        for &statement in self.tree.children(list) {
            self.place = Some((statement, self.state.log.len()));
            self.statement(statement);
        }
        self.place = place;
        // A variable of the block is gone after it.
        let after = std::mem::replace(&mut self.state, before);
        if after.ended {
            // What comes next does not run. The branch around this block has to know.
            self.state = State { known: std::mem::take(&mut self.state.known), ..after };
        } else {
            self.join(vec![after]);
        }
    }

    fn statement(&mut self, statement: Node) {
        let tree = self.tree;
        match tree.kind(statement) {
            "StatementLet" => self.declare(statement),
            "StatementItem" => {}
            kind => {
                for &child in tree.children(statement) {
                    self.expression(child);
                }
                if matches!(kind, "StatementReturn" | "StatementBreak" | "StatementContinue") {
                    self.state.ended = true;
                }
            }
        }
    }

    fn declare(&mut self, statement: Node) {
        let tree = self.tree;
        let children = tree.children(statement);
        let Some(at) = children.iter().position(|&c| tree.is(c, "TerminalLet")) else { return };
        let pattern = children[at + 1];
        for &child in &children[at + 2..] {
            if tree.is(child, "LetElseClause") {
                // It always leaves the block.
                self.aside(|walk| walk.inside(child));
            } else if !tree.is(child, "TypeClause") {
                self.expression(child);
            }
        }
        for name in tree.bound(pattern) {
            self.change(name);
        }
        let Some((name, value)) = simple_let(tree, statement) else { return };
        for &at in self.state.known.values() {
            let origin = &mut self.found.origins[at];
            if origin.first.node == value && origin.first.form != Form::Write {
                // `let x = map.read(key)` holds the value and not the address.
                if origin.class != Class::Address || origin.first.form == Form::Whole {
                    origin.bound = Some(name.to_owned());
                }
            }
        }
    }

    fn inside(&mut self, node: Node) {
        for &child in self.tree.children(node) {
            self.expression(child);
        }
    }

    fn expression(&mut self, node: Node) {
        let tree = self.tree;
        match tree.kind(node) {
            "ExprPath" => {}
            "ExprBlock" => self.block(node),
            "ExprIf" => self.choice(node),
            "ExprMatch" => self.arms(node),
            "ExprLoop" | "ExprWhile" | "ExprFor" | "ExprClosure" => self.repeat(node),
            "ExprInlineMacro" => {
                let effect = self.library.expanded(tree, node);
                self.apply(&effect, node);
                if tree.text(node).starts_with("panic!") {
                    self.state.ended = true;
                }
            }
            "ExprBinary" => self.binary(node),
            "ExprFunctionCall" => self.call(None, node, node),
            _ => self.inside(node),
        }
    }

    fn binary(&mut self, node: Node) {
        let tree = self.tree;
        let &[left, operator, right] = tree.children(node) else { return self.inside(node) };
        match (tree.kind(operator), tree.view(node)) {
            (_, View::Method { object, call }) => self.call(Some(object), call, node),
            (_, View::Field { object, .. }) => self.expression(object),
            ("TerminalAndAnd" | "TerminalOrOr", _) => {
                self.expression(left);
                let branch = self.aside(|walk| walk.expression(right));
                self.join(vec![branch, self.state.clone()]);
            }
            (
                "TerminalEq" | "TerminalPlusEq" | "TerminalMinusEq" | "TerminalMulEq"
                | "TerminalDivEq" | "TerminalModEq",
                _,
            ) => {
                self.expression(right);
                self.expression(left);
                match tree.root(left) {
                    Some(name) => self.change(name),
                    None => tree.identifiers(left).for_each(|name| self.change(name)),
                }
            }
            _ => {
                self.expression(left);
                self.expression(right);
            }
        }
    }

    /// Only the first of several conditions is certain to run. The answer is the state after it.
    fn conditions(&mut self, list: Node) -> State {
        let (tree, mut first) = (self.tree, None);
        for (i, &condition) in tree.children(list).iter().enumerate() {
            if i > 0 {
                self.place = None;
                first.get_or_insert_with(|| self.state.clone());
            }
            if let (true, Some(&value)) =
                (tree.is(condition, "ConditionLet"), tree.children(condition).last())
            {
                self.expression(value);
                for name in tree
                    .child(condition, "PatternListOr")
                    .map(|p| tree.bound(p))
                    .unwrap_or_default()
                {
                    self.change(name);
                }
            } else {
                self.inside(condition);
            }
        }
        first.unwrap_or_else(|| self.state.clone())
    }

    fn choice(&mut self, node: Node) {
        let tree = self.tree;
        let place = self.place;
        // The first condition always runs. What the others compute is known only in the block.
        let first = match tree.child(node, "ConditionListAnd") {
            Some(list) => self.conditions(list),
            None => self.state.clone(),
        };
        self.place = place;
        let mut ways = Vec::new();
        if let Some(block) = tree.child(node, "ExprBlock") {
            ways.push(self.aside(|walk| walk.block(block)));
        }
        // The other way starts after any of the conditions.
        let last = std::mem::replace(&mut self.state, first.clone());
        let other = tree.child(node, "ElseClause");
        ways.push(self.aside(|walk| {
            walk.join(vec![first, last]);
            if let Some(other) = other {
                walk.inside(other);
            }
        }));
        self.join(ways);
    }

    fn arms(&mut self, node: Node) {
        let tree = self.tree;
        if let Some(&value) = tree.children(node).get(1) {
            self.expression(value);
        }
        let arms: Vec<Node> = tree
            .child(node, "MatchArms")
            .map(|arms| {
                tree.children(arms).iter().copied().filter(|&n| tree.is(n, "MatchArm")).collect()
            })
            .unwrap_or_default();
        let ways = arms
            .into_iter()
            .map(|arm| {
                self.aside(|walk| {
                    for name in
                        tree.child(arm, "PatternListOr").map(|p| tree.bound(p)).unwrap_or_default()
                    {
                        walk.change(name);
                    }
                    if let Some(&value) = tree.children(arm).last() {
                        walk.expression(value);
                    }
                })
            })
            .collect();
        self.join(ways);
    }

    /// Variables that a part of the program can give another value.
    fn changed(&self, node: Node) -> BTreeSet<String> {
        let (tree, mutable) = (self.tree, &self.function.scope.mutable);
        // A changed variable must be `mut` or `ref`. One that appears can be changed.
        let appear = tree.identifiers(node).filter(|&name| mutable.contains(name));
        tree.declared(node).into_iter().chain(appear).map(str::to_owned).collect()
    }

    fn repeat(&mut self, node: Node) {
        let tree = self.tree;
        // The head of a `for` runs once, before the loop.
        let mut parts: Vec<Node> = tree.children(node).to_vec();
        let body = parts.iter().position(|&n| tree.is(n, "ExprBlock"));
        if let (true, Some(at)) = (tree.is(node, "ExprFor"), body) {
            self.expression(parts[at - 1]);
            parts = vec![parts[at]];
        }
        let effect = self.library.effect(tree, &self.function.scope, node);
        let changed = self.changed(node);
        let certain = self.place.filter(|&(_, from)| from == self.state.log.len());
        let closure = tree.is(node, "ExprClosure");
        let statement = certain.map(|(at, _)| at).filter(|_| !closure);
        for name in &changed {
            self.change(name);
        }
        self.apply(&effect, node);
        self.loops.push(Loop { effect, changed, statement });
        let after = self.aside(|walk| {
            for part in parts {
                if tree.is(part, "ConditionListAnd") {
                    walk.conditions(part);
                } else {
                    walk.expression(part);
                }
            }
        });
        self.loops.pop();
        // A loop can run zero times, so each of its values is on one way only.
        let before = self.state.clone();
        self.join(vec![before, State { ended: false, ..after }]);
    }

    // --- Values ---

    fn call(&mut self, object: Option<Node>, call: Node, whole: Node) {
        let tree = self.tree;
        let scope = &self.function.scope;
        if let Some(object) = object {
            self.expression(object);
        }
        let args = tree.args(call);
        for &(_, value) in &args {
            self.expression(value);
        }
        let path = tree.callee(call);
        let name = path.last().copied().unwrap_or_default();
        let effect = self.library.call(tree, scope, call);
        let place = object
            .and_then(|object| scope.cell(tree, object))
            .filter(|place| !place.names.is_empty());
        match (name, place, args.as_slice()) {
            ("read", Some(place), []) => self.read(&place, whole, Form::Whole),
            ("read", Some(mut place), &[(false, key)]) => {
                scope.enter(tree, &mut place, key, whole);
                self.read(&place, whole, Form::Read);
            }
            ("write", Some(place), &[(false, value)]) => {
                self.write(&place, whole, value, Form::Whole, &effect);
            }
            ("write", Some(mut place), &[(false, key), (false, value)]) => {
                scope.enter(tree, &mut place, key, whole);
                self.write(&place, whole, value, Form::Write, &effect);
            }
            _ => {
                self.other(object, call, whole, &effect);
                self.apply(&effect, call);
            }
        }
        for (by_ref, value) in args {
            if let (true, Some(root)) = (by_ref, tree.root(value)) {
                self.change(root);
            }
        }
        let root = object.and_then(|object| tree.root(object));
        if let Some(root) = root.filter(|&root| scope.mutable.contains(root)) {
            self.change(root);
        }
        if name.starts_with("panic_with") {
            self.state.ended = true;
        }
    }

    /// Calls whose result is known: facts about the transaction, and functions that only read.
    fn other(&mut self, object: Option<Node>, call: Node, whole: Node, effect: &Effect) {
        let tree = self.tree;
        let args = tree.args(call);
        let name = tree.callee(call).last().copied().unwrap_or_default();
        let one = Use { node: whole, form: Form::Whole };
        if object.is_none() && args.is_empty() && GETTERS.contains(&name) {
            self.value(Origin::new(Class::Info, "info", vec![name.into()], BTreeSet::new(), one));
            return;
        }
        // A step on a storage path costs only what its hash costs, and `address` counts that.
        let path = object.and_then(|object| self.function.scope.cell(tree, object));
        if path.is_some_and(|path| !path.names.is_empty()) {
            return;
        }
        let known = self.library.named(name).next().is_some();
        let hash = object.is_none() && ["pedersen", "poseidon_hash_span"].contains(&name);
        if !(known || hash) || !effect.only_reads() || args.iter().any(|&(by_ref, _)| by_ref) {
            return;
        }
        let scope = &self.function.scope;
        let mut uses = BTreeSet::new();
        let mut parts = args.iter().map(|&(_, value)| value).chain(object);
        if !parts.all(|part| scope.stable(tree, part, &mut uses)) {
            return;
        }
        uses.retain(|name| !scope.is_state(name));
        let key = tree.tokens(whole);
        let mut origin = Origin::new(Class::Call, &key, vec![name.to_owned()], uses, one);
        origin.reads = (!effect.reads_any).then(|| effect.reads.clone());
        self.value(origin);
    }

    fn address(&mut self, cell: &Cell, form: Form) {
        let Some((key, node)) = cell.entry.clone().filter(|_| cell.stable) else { return };
        let names = cell.names.clone();
        // A path that starts at a variable has the address already.
        let one = Use { node, form };
        self.value(Origin::new(Class::Address, &key, names, cell.uses.clone(), one));
    }

    fn read(&mut self, cell: &Cell, node: Node, form: Form) {
        self.address(cell, form);
        if cell.stable {
            let one = Use { node, form: Form::Whole };
            let (names, uses) = (cell.names.clone(), cell.uses.clone());
            self.value(Origin::new(Class::Storage, &cell.key, names, uses, one));
        }
    }

    fn write(&mut self, cell: &Cell, node: Node, value: Node, form: Form, effect: &Effect) {
        self.address(cell, form);
        self.rewrite(cell, node, value);
        let certain = self.certain(None);
        self.apply(effect, node);
        if !cell.stable {
            return;
        }
        let tree = self.tree;
        if let Some(ty) = self.types.stored(&cell.names).filter(|ty| !self.types.is_exact(ty)) {
            let id = (Class::Storage, cell.key.clone());
            self.state.known.remove(&id);
            self.state.inner.remove(&id);
            let line = tree.line_of(node);
            let reason = format!(
                "the type {ty} has its own form in storage, so a read can give another value than \
                 line {line} wrote"
            );
            self.state.lost.insert(id.1, reason);
            return;
        }
        let mut uses = cell.uses.clone();
        let plain = matches!(tree.view(value), View::Name);
        if plain {
            uses.insert(tree.text(value).to_owned());
        }
        let first = Use { node, form: Form::Write };
        let mut origin = Origin::new(Class::Storage, &cell.key, cell.names.clone(), uses, first);
        origin.written = Some(value);
        origin.bound = plain.then(|| tree.text(value).to_owned());
        origin.statement = certain;
        self.remember(origin);
    }

    /// Remember what the storage is known to hold when a line writes to it.
    fn rewrite(&mut self, cell: &Cell, write: Node, value: Node) {
        let id = (Class::Storage, cell.key.clone());
        let origins = &self.found.origins;
        let known = self.state.known.get(&id).map(|&at| &origins[at]);
        let read = match known.filter(|_| cell.stable) {
            Some(origin) if origin.written.is_none() && origin.parts.is_empty() => {
                Ok(origin.first.node)
            }
            Some(_) => return,
            None => match self.state.lost.get(&id.1).filter(|_| cell.stable) {
                Some(why) => Err(why.clone()),
                None => return,
            },
        };
        self.found.rewrites.push(Rewrite { write, value, read });
    }

    /// The statement that a new variable for a value can go before. Without an origin, nothing at
    /// all may change between the start of the statement and this point.
    fn certain(&self, origin: Option<&Origin>) -> Result<Node, &'static str> {
        let (statement, from) = self.place.ok_or(MAY_NOT_RUN)?;
        let mut changes = self.state.log.iter().skip(from);
        let differs = match origin {
            Some(origin) => changes.any(|change| change.touches(origin)),
            None => changes.next().is_some(),
        };
        if differs { Err(NOT_BEFORE) } else { Ok(statement) }
    }

    fn remember(&mut self, origin: Origin) {
        let id = (origin.class, origin.key.clone());
        if origin.class == Class::Storage {
            self.state.lost.remove(&origin.key);
        }
        self.state.inner.remove(&id);
        self.state.known.insert(id, self.found.origins.len());
        self.found.origins.push(origin);
    }

    fn value(&mut self, mut origin: Origin) {
        let id = (origin.class, origin.key.clone());
        let known = self.state.known.get(&id).copied();
        if let Some(at) = known.filter(|&at| !self.found.origins[at].is_out_of_reach()) {
            self.found.origins[at].again.push(origin.first);
            return;
        }
        let lost = self.state.lost.get(&origin.key).filter(|_| origin.class == Class::Storage);
        let reason = lost.cloned().or_else(|| self.elsewhere(&id));
        let hoisted = matches!(origin.class, Class::Storage | Class::Info) && self.hoist(&origin);
        // The address of an entry is a part of the read or write that is listed.
        if let Some(reason) = reason.filter(|_| !hoisted && origin.class != Class::Address) {
            let (node, key) = (origin.first.node, origin.key.clone());
            self.found.refusals.insert(Refusal { node, key, reason });
        }
        if hoisted {
            let origins = [self.found.origins.len()].into();
            let inner = Inner { origins, always: false, ends: false };
            self.found.origins.push(origin);
            self.state.inner.insert(id, inner);
        } else {
            origin.statement = self.certain(Some(&origin));
            self.remember(origin);
        }
    }

    /// Lines that have a value which no variable can bring here, and why.
    fn elsewhere(&self, id: &Id) -> Option<String> {
        let inner = self.state.origins(id)?;
        let origins = || inner.origins.iter().map(|&at| &self.found.origins[at]);
        let lines = self.lines(&inner.origins);
        let several = inner.origins.len() > 1;
        let why = match origins().next()?.statement {
            Err(why) if self.state.known.contains_key(id) => why,
            _ if !inner.always && several => "they may not run",
            _ if !inner.always => MAY_NOT_RUN,
            _ => "inside of a block. A read before the block can give another value or cost more",
        };
        let has = if several { "have" } else { "has" };
        Some(format!("{lines} {has} the value, but {why}"))
    }

    /// The lines of the first uses, also of those in inner parts.
    fn lines(&self, origins: &BTreeSet<usize>) -> String {
        let mut open: Vec<usize> = origins.iter().copied().collect();
        let mut lines = BTreeSet::new();
        while let Some(at) = open.pop() {
            let origin = &self.found.origins[at];
            if origin.parts.is_empty() {
                lines.insert(self.tree.line_of(origin.first.node));
            }
            open.extend(&origin.parts);
        }
        list(&lines.into_iter().collect::<Vec<_>>())
    }

    /// Move a read to the outermost loop that cannot change it.
    fn hoist(&mut self, origin: &Origin) -> bool {
        let quiet = |inner: &Loop| {
            let storage = origin.class != Class::Storage
                || (inner.effect.calls_out.is_none()
                    && inner.effect.writes_any.is_none()
                    && !meets(&inner.effect, &origin.names));
            storage && origin.uses.is_disjoint(&inner.changed)
        };
        let outer = self.loops.iter().find(|&inner| quiet(inner) && inner.statement.is_some());
        let Some(statement) = outer.and_then(|outer| outer.statement) else { return false };
        let known = self.found.hoists.iter_mut().find(|hoist| {
            hoist.statement == statement && hoist.key == origin.key && hoist.class == origin.class
        });
        if let Some(hoist) = known {
            hoist.uses.push(origin.first);
        } else {
            let (key, names) = (origin.key.clone(), origin.names.clone());
            let (class, uses) = (origin.class, vec![origin.first]);
            self.found.hoists.push(Hoist { key, class, names, statement, uses });
        }
        true
    }
}
