//! Reads and writes of a whole stored struct in a function that needs only some of its members.
//!
//! Each member has slots of its own, so the function can read only the members that it uses, and write
//! only those that it changes. A new read takes the place of the old one, or comes later if nothing before
//! can change the storage. A write is replaced only if the walk of `flow` found that the members still
//! have the values that were read.

use super::cost::{Range, Rule, Share};
use super::effects::{Cell, Effect};
use super::flow::{Form, Rewrite};
use super::rules::{is_store, size};
use super::suggest::{Edit, Here, Safety, Skipped, Suggestion, fresh, list};
use super::tree::{Node, Tree, View};

/// The read or the write of a stored struct: `path.read()`, `map.write(key, value)`.
struct Whole<'a> {
    node: Node,
    cell: Cell,
    /// The path to the struct in storage.
    path: String,
    /// The path hashes a key, so it should have a name if several members are used.
    hashed: bool,
    /// The path has another form than in the source, which can need a trait.
    entered: bool,
    members: &'a [(String, String)],
}

/// Terminals with text, in the order of the source. The parser gives them inside of a macro too.
fn leaves(tree: &Tree, node: Node) -> Vec<Node> {
    tree.inside(node).filter(|&n| tree.children(n).is_empty()).collect()
}

/// `name` is `read` or `write`. A write has one argument more, its value.
fn whole<'a>(here: &Here<'a>, node: Node, name: &str) -> Option<Whole<'a>> {
    let tree = here.tree;
    let View::Method { object, call } = tree.view(node) else { return None };
    if tree.callee(call) != [name] {
        return None;
    }
    let cell = here.function.scope.cell(tree, object)?;
    let mut args = tree.args(call);
    if name == "write" {
        args.pop()?;
    }
    let path = match args.as_slice() {
        [] => tree.text(object).to_owned(),
        &[(false, key)] => format!("{}.entry({})", tree.text(object), tree.text(key)),
        _ => return None,
    };
    let ty = here.types.stored(&cell.names)?;
    let found = here.types.structs.get(ty.rsplit("::").next()?)?.as_ref()?;
    // A type with its own `StorePacking` has no slots for its members.
    let derived = !found.generic && found.derives.iter().any(|name| is_store(name));
    derived.then(|| Whole {
        node,
        path,
        hashed: !args.is_empty() || cell.entry.is_some(),
        entered: !args.is_empty(),
        cell,
        members: &found.members,
    })
}

impl Whole<'_> {
    fn what(&self) -> String {
        self.cell.names.join(".")
    }

    fn slots(&self, here: &Here, name: &str) -> Option<i64> {
        size(here.types, &self.members.iter().find(|(member, _)| member == name)?.1, 0)
    }

    fn sum<'n>(&self, here: &Here, names: impl IntoIterator<Item = &'n str>) -> Option<i64> {
        names.into_iter().try_fold(0, |sum, name| Some(sum + self.slots(here, name)?))
    }

    fn all(&self, here: &Here) -> Option<i64> {
        self.sum(here, self.members.iter().map(|(name, _)| name.as_str()))
    }
}

fn and(names: &[String]) -> String {
    match names {
        [first @ .., last] if !first.is_empty() => format!("{} and {last}", first.join(", ")),
        names => names.concat(),
    }
}

fn quoted(names: &[&str]) -> String {
    and(&names.iter().map(|name| format!("`{name}`")).collect::<Vec<_>>())
}

/// `let x = value;` or `let mut x = value;`
struct Variable<'a> {
    statement: Node,
    name: &'a str,
    value: Node,
    mutable: bool,
}

fn variable(tree: &Tree, statement: Node) -> Option<Variable<'_>> {
    let children = tree.children(statement);
    let at = |kind| children.iter().position(|&child| tree.is(child, kind));
    if at("LetElseClause").is_some() {
        return None;
    }
    let pattern = children[at("TerminalLet")? + 1];
    let modifier = tree.child(pattern, "ModifierList").map(|list| tree.text(list));
    let name = match tree.kind(pattern) {
        "PatternIdentifier" => tree.text(tree.child(pattern, "TerminalIdentifier")?),
        "ExprPath" => tree.text(pattern),
        _ => return None,
    };
    let plain = name.chars().all(|c| c.is_alphanumeric() || c == '_');
    (plain && matches!(modifier, None | Some("mut"))).then_some(Variable {
        statement,
        name,
        value: children[at("TerminalEq")? + 1],
        mutable: modifier.is_some(),
    })
}

/// `x.member` in the source.
struct Use<'a> {
    range: Range,
    member: &'a str,
    /// The code can give the member another value.
    assigned: bool,
    /// The statement `x.member = value;` around it.
    set: Option<Node>,
}

/// All uses of a variable: of single members, and of the whole in one of the writes.
struct Uses<'a> {
    single: Vec<Use<'a>>,
    /// Positions in the list of rewrites.
    whole: Vec<usize>,
}

/// The struct expression `Name { member: value, ..base }`: its members, and the base.
type Update<'a> = (Vec<(&'a str, Option<Node>)>, Node);

fn update(tree: &Tree, value: Node) -> Option<Update<'_>> {
    let list = tree.child(tree.child(value, "StructArgListBraced")?, "StructArgList")?;
    let (mut members, mut base) = (Vec::new(), None);
    for &item in tree.children(list) {
        match tree.kind(item) {
            "StructArgSingle" => {
                let name = tree.text(tree.child(item, "TerminalIdentifier")?);
                let value = tree.child(item, "StructArgExpr");
                members.push((name, value.and_then(|value| tree.children(value).last().copied())));
            }
            "StructArgTail" => base = tree.children(item).last().copied(),
            _ => {}
        }
    }
    Some((members, base?))
}

const ASSIGN: [&str; 6] = ["=", "+=", "-=", "*=", "/=", "%="];

/// The statements after a declaration in its block. The variable has its name only there.
fn later(tree: &Tree, statement: Node) -> &[Node] {
    let all = tree.parent(statement).map_or(&[][..], |list| tree.children(list));
    all.iter().position(|&one| one == statement).map_or(&[], |at| &all[at + 1..])
}

/// Nothing if there is a use of another kind.
fn uses<'a>(
    here: &Here<'a>,
    var: &Variable,
    members: &[(String, String)],
    rewrites: &[Rewrite],
) -> Option<Uses<'a>> {
    let tree = here.tree;
    let after = later(tree, var.statement);
    // A second declaration of the name is another variable.
    if after.iter().any(|&one| tree.declared(one).contains(&var.name)) {
        return None;
    }
    let mut found = Uses { single: Vec::new(), whole: Vec::new() };
    for leaves in after.iter().map(|&one| leaves(tree, one)) {
        let text = |at: usize| leaves.get(at).map_or("", |&leaf| tree.text(leaf));
        for (at, &leaf) in leaves.iter().enumerate() {
            // A text for `format!` can name a variable.
            if tree.is(leaf, "TerminalString")
                && tree.text(leaf).contains(&format!("{{{}", var.name))
            {
                return None;
            }
            // Something else has the same name: a member, or the last part of a path.
            if text(at) != var.name || (at > 0 && matches!(text(at - 1), "." | "::")) {
                continue;
            }
            let start = tree.range(leaf).0;
            let member = members.iter().find(|(member, _)| member == text(at + 2));
            if text(at + 1) == "." && member.is_some() && text(at + 3) != "(" {
                let last = leaves[at + 2];
                let range = (start, tree.range(last).1);
                let next = text(at + 3);
                let by_ref = at > 0 && text(at - 1) == "ref";
                let set = tree.around(leaf).find(|&n| tree.is(n, "StatementExpr"));
                found.single.push(Use {
                    range,
                    member: tree.text(last),
                    assigned: var.mutable && (by_ref || next == "." || ASSIGN.contains(&next)),
                    set: set.filter(|&n| next == "=" && tree.range(n).0 == start),
                });
                continue;
            }
            let range = tree.range(leaf);
            let is_value = |one: &Rewrite| {
                let base = update(tree, one.value).map_or(one.value, |(_, base)| base);
                one.read == Ok(var.value) && tree.range(base) == range
            };
            found.whole.push(rewrites.iter().position(is_value)?);
        }
    }
    Some(found)
}

/// Whether code can change a place in storage.
fn quiet(effect: &Effect, cell: &Cell) -> bool {
    let named = cell.names.iter().any(|name| effect.writes.contains(name));
    effect.calls_out.is_none() && effect.writes_any.is_none() && !named
}

/// The code can leave the function or the loop without a panic.
fn leaves_early(tree: &Tree, node: Node) -> bool {
    tree.inside(node).any(|n| {
        matches!(
            tree.kind(n),
            "StatementReturn" | "StatementBreak" | "StatementContinue" | "ExprErrorPropagate"
        )
    })
}

/// A change of one variable, or of one line without a variable.
struct Plan<'h, 'a> {
    here: &'h Here<'a>,
    /// The path of the struct, or a new name for it.
    path: String,
    edits: Vec<Edit>,
    places: Vec<Share>,
    imports: Vec<Form>,
    all: i64,
    read: Vec<&'a str>,
    written: Vec<&'a str>,
    /// Lines of the reads and writes.
    lines: Vec<usize>,
}

impl<'a> Plan<'_, 'a> {
    /// Replace a write by writes of single members. Each has the text of its value.
    fn write(&mut self, write: &Whole, members: &[(&'a str, String)]) -> Option<()> {
        let tree = self.here.tree;
        let statement = tree.parent(write.node).filter(|&n| tree.is(n, "StatementExpr"))?;
        let less = self.all - write.sum(self.here, members.iter().map(|&(name, _)| name))?;
        let end = format!("\n{}", tree.indent(statement));
        let lines: Vec<String> = members
            .iter()
            .map(|(name, value)| format!("{}.{name}.write({value});", self.path))
            .collect();
        self.edits.push(self.here.edit(tree.range(statement), lines.join(&end)));
        self.places.push(Share { place: tree.range(write.node), less, later: Vec::new() });
        self.lines.push(tree.line_of(write.node));
        self.imports.push(Form::Write);
        for &(name, _) in members {
            if !self.written.contains(&name) {
                self.written.push(name);
            }
        }
        Some(())
    }

    /// The writes of a variable: the members that they name, and those that the function assigned.
    fn writes(
        &mut self,
        cell: &Cell,
        writes: &[&Rewrite],
        uses: &[Use<'a>],
        assigned: &[&'a str],
        new: impl Fn(&str) -> String + Copy,
    ) -> Option<()> {
        let (here, tree) = (self.here, self.here.tree);
        for one in writes {
            let write = whole(here, one.write, "write")?;
            let mut members: Vec<(&str, String)> = Vec::new();
            if let Some((explicit, _)) = update(tree, one.value) {
                for (name, value) in explicit {
                    let text = match value {
                        Some(value) if !is_free(here, value, cell) => return None,
                        Some(value) => renamed(tree, value, uses, new),
                        None => name.to_owned(),
                    };
                    members.push((name, text));
                }
            }
            for &name in assigned {
                if !members.iter().any(|&(other, _)| other == name) {
                    members.push((name, new(name)));
                }
            }
            if members.is_empty() {
                return None;
            }
            self.write(&write, &members)?;
        }
        Some(())
    }

    fn finish(self, whole: &Whole, line: usize) -> Option<Suggestion> {
        let Self { here, mut edits, places, imports, all, read, written, mut lines, .. } = self;
        if places.iter().all(|one| one.less <= 0) {
            return None;
        }
        if whole.entered || !written.is_empty() {
            edits.extend(here.imports(&imports));
        }
        let what = whole.what();
        lines.sort_unstable();
        lines.dedup();
        let lines = list(&lines);
        let verb = if lines.starts_with("lines") { "" } else { "s" };
        let some = |names: &[&str]| whole.sum(here, names.iter().copied());
        let slots = "The slots of the other members hold values of their types, as the code of this \
                     contract writes them. If one does not, the old code panics and the new code does not.";
        let (kind, title, reason, assumes) = if written.is_empty() {
            let title = format!("read only {} of `{what}`", quoted(&read));
            let reason = format!(
                "{lines} read{verb} all {all} storage slots of the struct, and the function uses {} of them",
                some(&read)?
            );
            ("unused-members", title, reason, slots.to_owned())
        } else {
            let title = format!("write only {} of `{what}`", quoted(&written));
            let reason = format!(
                "{lines} read{verb} or write{verb} all {all} storage slots of the struct. The function changes {} \
                 of them, and uses {}",
                some(&written)?,
                some(&read)?
            );
            let assumes = format!(
                "Nothing between the read and the write writes this variable or calls another contract. A rule on \
                 the source text checked that by names. {slots}"
            );
            ("unchanged-members", title, reason, assumes)
        };
        Some(Suggestion {
            kind,
            file: here.function.file,
            line,
            function: here.function.name.clone(),
            title,
            reason,
            assumes,
            safety: Safety::SameValue,
            rule: Rule::Part { places, all },
            edits,
        })
    }
}

fn plan<'h, 'a>(here: &'h Here<'a>, whole: &Whole) -> Option<Plan<'h, 'a>> {
    Some(Plan {
        here,
        path: whole.path.clone(),
        edits: Vec::new(),
        places: Vec::new(),
        imports: vec![Form::Read],
        all: whole.all(here)?,
        read: Vec::new(),
        written: Vec::new(),
        lines: vec![here.tree.line_of(whole.node)],
    })
}

/// The value of a member runs before all writes now, and after some of them later. So it must not read
/// the struct or change anything.
fn is_free(here: &Here, value: Node, cell: &Cell) -> bool {
    let effect = here.library.effect(here.tree, &here.function.scope, value);
    effect.only_reads()
        && !effect.reads_any
        && !leaves_early(here.tree, value)
        && !cell.names.iter().any(|name| effect.reads.contains(name))
}

/// The uses of one member.
fn of<'u, 'a>(uses: &'u [Use<'a>], member: &'u str) -> impl Iterator<Item = &'u Use<'a>> {
    uses.iter().filter(move |one| one.member == member)
}

/// The text of a node with other names for some parts of it.
fn renamed(tree: &Tree, node: Node, uses: &[Use], name: impl Fn(&str) -> String) -> String {
    let (from, end) = tree.range(node);
    let (mut at, mut out) = (from, String::new());
    for one in uses.iter().filter(|one| from <= one.range.0 && one.range.1 <= end) {
        out.push_str(&tree.text[at..one.range.0]);
        out.push_str(&name(one.member));
        at = one.range.1;
    }
    out + &tree.text[at..end]
}

/// `let x = path.read();`, where the function uses only members of `x`, and gives the whole at most back
/// to the same place.
fn named(here: &Here, statement: Node, rewrites: &[Rewrite]) -> Option<Suggestion> {
    let (tree, function) = (here.tree, here.function);
    let var = variable(tree, statement)?;
    let whole = whole(here, var.value, "read")?;
    let uses = uses(here, &var, whole.members, rewrites)?;
    // Without a write, a member of a variable that changes is only a name for a value.
    if uses.single.is_empty() && uses.whole.is_empty() {
        return None;
    }
    let mut plan = plan(here, &whole)?;
    let after = later(tree, statement);
    let new = |member: &str| fresh(tree, function, &format!("{}_{member}", var.name));
    let mut members: Vec<&str> = Vec::new();
    for one in &uses.single {
        if !members.contains(&one.member) {
            members.push(one.member);
        }
    }
    let assigned: Vec<&str> = members
        .iter()
        .copied()
        .filter(|&member| of(&uses.single, member).any(|one| one.assigned))
        .collect();
    // `x.member = value;` as the only use, next to the write, declares the new value.
    let writes: Vec<&Rewrite> = uses.whole.iter().map(|&at| &rewrites[at]).collect();
    let is_set = |member: &str| {
        let mut all = of(&uses.single, member);
        let set = all.next().and_then(|one| one.set).filter(|_| all.next().is_none());
        let before = |set: Node, one: &Rewrite| {
            tree.parent(one.write).and_then(|n| tree.parent(n)) == tree.parent(set)
                && tree.range(set).1 <= tree.range(one.write).0
        };
        set.is_some_and(|set| !writes.is_empty() && writes.iter().all(|one| before(set, one)))
    };
    plan.read = members.iter().copied().filter(|&member| !is_set(member)).collect();

    // Where each member is read: at the old place, or before the first statement that uses it.
    let first = |member: &str| {
        let start = of(&uses.single, member).next().map_or(0, |one| one.range.0);
        after.iter().position(|&one| tree.range(one).0 <= start && start < tree.range(one).1)
    };
    let place = |member: &str| {
        let before = &after[..first(member)?];
        let effect = |&one: &Node| here.library.effect(tree, &function.scope, one);
        let moves = before.iter().any(|&one| leaves_early(tree, one))
            && before.iter().all(|one| quiet(&effect(one), &whole.cell));
        moves.then(|| after[before.len()])
    };
    let places: Vec<Option<Node>> = plan.read.iter().map(|&member| place(member)).collect();

    let mut lines = Vec::new();
    let several = plan.read.len() > 1 || !writes.is_empty() || places.iter().any(Option::is_some);
    if whole.hashed && several {
        plan.path = fresh(tree, function, &format!("{}_entry", var.name));
        lines.push(format!("let {} = {};", plan.path, whole.path));
    }
    let mut share = Share { place: tree.range(whole.node), less: plan.all, later: Vec::new() };
    let mut moved = Vec::new();
    for (&member, place) in plan.read.iter().zip(&places) {
        let word = if assigned.contains(&member) { "let mut" } else { "let" };
        let line = format!("{word} {} = {}.{member}.read();", new(member), plan.path);
        let slots = whole.slots(here, member)?;
        share.less -= slots;
        if let Some(place) = *place {
            moved.push(here.before(place, &line));
            share.later.push((tree.range(place), slots));
        } else {
            lines.push(line);
        }
    }
    plan.places.push(share);
    // Each edit declares one name, so that a common patch can give it another one.
    let last = lines.pop();
    plan.edits.extend(lines.iter().map(|line| here.before(statement, line)));
    plan.edits.push(here.edit(tree.range(statement), last.unwrap_or_default()));
    plan.edits.append(&mut moved);
    plan.writes(&whole.cell, &writes, &uses.single, &assigned, new)?;
    // The text of a write has its uses already.
    let written: Vec<Range> = writes.iter().map(|one| tree.range(one.write)).collect();
    for one in &uses.single {
        if !written.iter().any(|&(from, to)| from <= one.range.0 && one.range.1 <= to) {
            let word = if is_set(one.member) { "let " } else { "" };
            plan.edits.push(here.edit(one.range, format!("{word}{}", new(one.member))));
        }
    }
    let line = tree.line_of(whole.node);
    plan.finish(&whole, line)
}

/// `path.write(Name { member: value, ..path.read() });`
fn direct_write(here: &Here, one: &Rewrite) -> Option<Suggestion> {
    let tree = here.tree;
    let (explicit, base) = update(tree, one.value)?;
    let (read, write) = (whole(here, base, "read")?, whole(here, one.write, "write")?);
    if one.read != Ok(base) || explicit.is_empty() {
        return None;
    }
    let free = |(_, value): &(&str, Option<Node>)| {
        value.is_none_or(|value| is_free(here, value, &write.cell))
    };
    if !explicit.iter().all(free) {
        return None;
    }
    let mut plan = plan(here, &read)?;
    plan.imports.clear();
    plan.places.push(Share { place: tree.range(base), less: plan.all, later: Vec::new() });
    plan.path.clone_from(&write.path);
    if write.hashed && explicit.len() > 1 {
        let name = write.cell.names.last().cloned().unwrap_or_default();
        plan.path = fresh(tree, here.function, &format!("{name}_entry"));
        let statement = tree.parent(write.node)?;
        plan.edits.push(here.before(statement, &format!("let {} = {};", plan.path, write.path)));
    }
    let text = |&(name, value): &(&'_ str, Option<Node>)| {
        value.map_or(name, |value| tree.text(value)).to_owned()
    };
    let members: Vec<(&str, String)> = explicit.iter().map(|one| (one.0, text(one))).collect();
    plan.write(&write, &members)?;
    plan.finish(&write, tree.line_of(write.node))
}

/// `path.read().member`.
fn direct_read(here: &Here, node: Node) -> Option<Suggestion> {
    let tree = here.tree;
    let View::Field { object, name } = tree.view(node) else { return None };
    let whole = whole(here, object, "read")?;
    let member = tree.text(name);
    let mut plan = plan(here, &whole)?;
    let less = plan.all - whole.slots(here, member)?;
    plan.read.push(member);
    plan.places.push(Share { place: tree.range(whole.node), less, later: Vec::new() });
    let text = format!("{}.{member}.read()", whole.path);
    plan.edits.push(here.edit(tree.range(node), text));
    let line = tree.line_of(whole.node);
    plan.finish(&whole, line)
}

/// A write of a whole struct whose members can have changed since the read.
fn refused(here: &Here, one: &Rewrite) -> Option<Skipped> {
    let tree = here.tree;
    let reason = one.read.as_ref().err()?;
    let write = whole(here, one.write, "write")?;
    Some(Skipped {
        file: here.function.file,
        line: tree.line_of(one.write),
        ranges: vec![tree.range(one.write)],
        what: format!("the unchanged members of `{}`", write.what()),
        reason: format!(
            "the write gives all members the values of an earlier read, and {reason}. If the other members cannot \
             change there, write only the ones that this function changes"
        ),
    })
}

pub(super) fn unused(here: &Here, rewrites: &[Rewrite]) -> (Vec<Suggestion>, Vec<Skipped>) {
    let tree = here.tree;
    let good = tree.inside(here.function.body).filter_map(|node| match tree.kind(node) {
        "StatementLet" => named(here, node, rewrites),
        _ => direct_read(here, node),
    });
    let writes = rewrites.iter().filter_map(|one| direct_write(here, one));
    (good.chain(writes).collect(), rewrites.iter().filter_map(|one| refused(here, one)).collect())
}
