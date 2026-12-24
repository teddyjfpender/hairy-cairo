//! Values that a function computes again although nothing can have changed them.
//!
//! The walk follows the order of evaluation of one function. It keeps each storage read, address,
//! hash and call without effects until something can change the result: a write to a place with
//! the same name, a call of another contract, or a new value for a variable that it depends on.
//! A repetition after such a point is not reported as a saving. It is listed with the reason.

use std::collections::{BTreeMap, BTreeSet};

use super::effects::{Cell, Effect, Function, GETTERS, Library, simple_let};
use super::tree::{Node, Tree, View};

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
    /// A new variable can be declared before this statement.
    pub(super) statement: Option<Node>,
    pub(super) again: Vec<Use>,
}

impl Origin {
    fn new(
        class: Class,
        key: &str,
        names: Vec<String>,
        uses: BTreeSet<String>,
        first: Use,
    ) -> Self {
        let (reads, written, bound, statement) = (None, None, None, None);
        let (key, again) = (key.to_owned(), Vec::new());
        Self { class, key, names, reads, uses, first, written, bound, statement, again }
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
    pub(super) line: usize,
}

#[derive(Debug, Default)]
pub(super) struct Found {
    pub(super) origins: Vec<Origin>,
    pub(super) hoists: Vec<Hoist>,
    pub(super) refusals: BTreeSet<Refusal>,
}

type Id = (Class, String);

#[derive(Clone, Debug, Default)]
struct State {
    known: BTreeMap<Id, usize>,
    /// Why a value is no longer known, with the line.
    lost: BTreeMap<String, (String, usize)>,
    /// Nothing runs after this point.
    ended: bool,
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
    tree: &'a Tree,
    function: &'a Function,
    state: State,
    /// The statement that is certain to compute what comes next, and the changes before it.
    place: Option<(Node, usize)>,
    changes: usize,
    loops: Vec<Loop>,
    found: Found,
}

pub(super) fn walk(library: &Library, tree: &Tree, function: &Function) -> Found {
    let state = State::default();
    let (loops, found) = (Vec::new(), Found::default());
    let mut walk = Walk { library, tree, function, state, place: None, changes: 0, loops, found };
    if !library.has_silent_effects() {
        walk.block(function.body);
    }
    walk.found
}

fn meets(effect: &Effect, names: &[String], reads: Option<&BTreeSet<String>>) -> bool {
    match reads {
        Some(reads) => reads.iter().any(|name| effect.writes.contains(name)),
        None if names.is_empty() => !effect.writes.is_empty(),
        None => names.iter().any(|name| effect.writes.contains(name)),
    }
}

impl Walk<'_> {
    // --- Changes ---

    fn change(&mut self, name: &str) {
        self.changes += 1;
        let origins = &mut self.found.origins;
        self.state.known.retain(|_, &mut at| {
            let origin = &origins[at];
            !origin.uses.contains(name) && origin.bound.as_deref() != Some(name)
        });
        // The key means another place now, so a repetition is no longer one.
        let word = |c: char| c.is_alphanumeric() || c == '_';
        self.state.lost.retain(|key, _| !key.split(|c| !word(c)).any(|part| part == name));
    }

    fn apply(&mut self, effect: &Effect, node: Node) {
        if effect.only_reads() {
            return;
        }
        self.changes += 1;
        let line = self.tree.line_of(node);
        let origins = &self.found.origins;
        let all = effect.calls_out.as_ref().or(effect.writes_any.as_ref());
        let lost = &mut self.state.lost;
        self.state.known.retain(|(class, key), &mut at| {
            let origin = &origins[at];
            if !matches!(class, Class::Storage | Class::Call) {
                return true;
            }
            let written = meets(effect, &origin.names, origin.reads.as_ref());
            if *class == Class::Storage {
                let reason = match all {
                    Some(why) => why.clone(),
                    None => "a write to the same variable".into(),
                };
                if all.is_some() || written {
                    lost.insert(key.clone(), (reason, line));
                }
            }
            all.is_none() && !written
        });
    }

    // --- Control flow ---

    /// Run a part that may not run, or that runs with other variables.
    fn aside(&mut self, part: impl FnOnce(&mut Self)) -> State {
        let (state, place) = (self.state.clone(), self.place.take());
        part(self);
        self.place = place;
        std::mem::replace(&mut self.state, state)
    }

    /// Keep what is known before the branches and after each of them.
    fn join(&mut self, branches: Vec<State>) {
        let ended = !branches.is_empty() && branches.iter().all(|branch| branch.ended);
        for branch in branches {
            if !branch.ended {
                self.state.known.retain(|id, at| branch.known.get(id) == Some(at));
            }
            self.state.lost.extend(branch.lost);
        }
        self.state.ended |= ended;
    }

    fn block(&mut self, block: Node) {
        let Some(list) = self.tree.child(block, "StatementList") else { return };
        let place = self.place.take();
        let before = self.state.known.clone();
        for &statement in self.tree.children(list) {
            self.place = Some((statement, self.changes));
            self.statement(statement);
        }
        self.place = place;
        // A variable of the block is gone after it.
        self.state.known.retain(|id, at| before.get(id) == Some(at));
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
                let branch = self.aside(|walk| walk.inside(child));
                self.state.lost.extend(branch.lost);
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

    /// Only the first of several conditions is certain to run.
    fn conditions(&mut self, list: Node) {
        let tree = self.tree;
        for (i, &condition) in tree.children(list).iter().enumerate() {
            if i > 0 {
                self.place = None;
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
    }

    fn choice(&mut self, node: Node) {
        let tree = self.tree;
        let place = self.place;
        // The first condition always runs. What the others compute is known only in the block.
        let before = self.state.known.clone();
        let several =
            tree.child(node, "ConditionListAnd").is_some_and(|list| tree.children(list).len() > 1);
        if let Some(list) = tree.child(node, "ConditionListAnd") {
            self.conditions(list);
        }
        self.place = place;
        let mut branches = Vec::new();
        if let Some(block) = tree.child(node, "ExprBlock") {
            branches.push(self.aside(|walk| walk.block(block)));
        }
        if several {
            self.state.known.retain(|id, at| before.get(id) == Some(at));
        }
        if let Some(other) = tree.child(node, "ElseClause") {
            branches.push(self.aside(|walk| walk.inside(other)));
        } else {
            branches.push(self.state.clone());
        }
        self.join(branches);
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
        let branches = arms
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
        self.join(branches);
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
        let certain = self.place.filter(|&(_, changes)| changes == self.changes);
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
        self.state.lost.extend(after.lost);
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
        let certain = self.certain();
        self.apply(effect, node);
        if !cell.stable {
            return;
        }
        let tree = self.tree;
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

    fn certain(&self) -> Option<Node> {
        self.place.filter(|&(_, changes)| changes == self.changes).map(|(at, _)| at)
    }

    fn remember(&mut self, origin: Origin) {
        let id = (origin.class, origin.key.clone());
        self.state.lost.remove(&origin.key);
        self.state.known.insert(id, self.found.origins.len());
        self.found.origins.push(origin);
    }

    fn value(&mut self, mut origin: Origin) {
        let (class, node) = (origin.class, origin.first.node);
        if let Some(&at) = self.state.known.get(&(class, origin.key.clone())) {
            self.found.origins[at].again.push(origin.first);
            return;
        }
        let lost = self.state.lost.get(&origin.key).filter(|_| class == Class::Storage);
        if let Some((reason, line)) = lost.cloned() {
            self.found.refusals.insert(Refusal { node, key: origin.key.clone(), reason, line });
        }
        if !matches!(class, Class::Storage | Class::Info) || !self.hoist(&origin) {
            origin.statement = self.certain();
            self.remember(origin);
        }
    }

    /// Move a read to the outermost loop that cannot change it.
    fn hoist(&mut self, origin: &Origin) -> bool {
        let quiet = |inner: &Loop| {
            let storage = origin.class != Class::Storage
                || (inner.effect.calls_out.is_none()
                    && inner.effect.writes_any.is_none()
                    && !meets(&inner.effect, &origin.names, None));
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
