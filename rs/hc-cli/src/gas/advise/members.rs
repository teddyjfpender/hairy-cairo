//! Reads of a whole stored struct in a function that uses only some of its members.
//!
//! Each member has slots of its own, so the function can read only the members that it uses. The new
//! reads take the place of the old one, so nothing can change the storage between them.

use super::cost::Rule;
use super::effects::simple_let;
use super::flow::Form;
use super::rules::{is_store, size};
use super::suggest::{Edit, Here, Safety, Suggestion, fresh, list};
use super::tree::{Node, Tree, View};

/// The read of a stored struct, as `path.read()` or `map.read(key)`.
struct Whole<'a> {
    node: Node,
    /// The path to the struct in storage.
    path: String,
    /// The path hashes a key, so it should have a name if several members are read.
    hashed: bool,
    /// The path has another form than in the source, which can need a trait.
    entered: bool,
    what: String,
    members: &'a [(String, String)],
}

/// Terminals with text, in the order of the source. The parser gives them inside of a macro too.
fn leaves(tree: &Tree, node: Node) -> Vec<Node> {
    tree.inside(node).filter(|&n| tree.children(n).is_empty()).collect()
}

fn whole<'a>(here: &Here<'a>, node: Node) -> Option<Whole<'a>> {
    let tree = here.tree;
    let View::Method { object, call } = tree.view(node) else { return None };
    if tree.callee(call) != ["read"] {
        return None;
    }
    let cell = here.function.scope.cell(tree, object)?;
    let args = tree.args(call);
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
        what: cell.names.join("."),
        members: &found.members,
    })
}

impl Whole<'_> {
    /// The storage slots of all members and of the used ones.
    fn slots(&self, here: &Here, used: &[&str]) -> Option<(i64, i64)> {
        let (mut all, mut some) = (0, 0);
        for (name, ty) in self.members {
            let size = size(here.types, ty, 0)?;
            all += size;
            some += if used.contains(&name.as_str()) { size } else { 0 };
        }
        Some((all, some))
    }

    fn suggest(&self, here: &Here, used: &[&str], mut edits: Vec<Edit>) -> Option<Suggestion> {
        let (all, some) = self.slots(here, used)?;
        if some >= all {
            return None;
        }
        if self.entered {
            edits.extend(here.imports(&[Form::Read]));
        }
        let line = here.tree.line_of(self.node);
        let names: Vec<String> = used.iter().map(|name| format!("`{name}`")).collect();
        Some(Suggestion {
            kind: "unused-members",
            file: here.function.file,
            line,
            function: here.function.name.clone(),
            title: format!("read only {} of `{}`", and(&names), self.what),
            reason: format!(
                "{} reads all {all} storage slots of the struct, and the function uses {some} of them",
                list(&[line])
            ),
            assumes: "The slots of the other members hold values of their types, as the code of this \
                      contract writes them. If one does not, the old code panics and the new code does not."
                .into(),
            safety: Safety::SameValue,
            rule: Rule::Part {
                places: vec![here.tree.range(self.node)],
                less: all - some,
                all,
            },
            edits,
        })
    }
}

fn and(names: &[String]) -> String {
    match names {
        [first @ .., last] if !first.is_empty() => format!("{} and {last}", first.join(", ")),
        names => names.concat(),
    }
}

/// The uses of a variable as `name.member`, as ranges with the member. Nothing if there is another use.
fn uses<'a>(
    here: &Here<'a>,
    name: &str,
    whole: &Whole,
    statement: Node,
) -> Option<Vec<((usize, usize), &'a str)>> {
    let tree = here.tree;
    let leaves = leaves(tree, here.function.body);
    let text = |at: usize| leaves.get(at).map_or("", |&leaf| tree.text(leaf));
    let (from, until) = tree.range(statement);
    let mut found = Vec::new();
    for (at, &leaf) in leaves.iter().enumerate() {
        let (start, end) = tree.range(leaf);
        // A text for `format!` can name a variable.
        if tree.is(leaf, "TerminalString") && tree.text(leaf).contains(&format!("{{{name}")) {
            return None;
        }
        if tree.text(leaf) != name || (from <= start && end <= until) {
            continue;
        }
        // Something else has the same name: a member, or the last part of a path.
        if at > 0 && matches!(text(at - 1), "." | "::") {
            continue;
        }
        let member = whole.members.iter().find(|(member, _)| member == text(at + 2));
        if text(at + 1) != "." || member.is_none() || text(at + 3) == "(" {
            return None;
        }
        let last = leaves[at + 2];
        found.push(((start, tree.range(last).1), tree.text(last)));
    }
    Some(found)
}

/// `let x = path.read();`, where the function uses `x` only as `x.member`.
fn named(here: &Here, statement: Node) -> Option<Suggestion> {
    let (tree, function) = (here.tree, here.function);
    let (name, value) = simple_let(tree, statement)?;
    let whole = whole(here, value)?;
    // With one declaration the name means the same in the whole function.
    let declared = tree.declared(function.body).into_iter().filter(|&other| other == name).count();
    if declared != 1 || function.params.iter().any(|param| param.name == name) {
        return None;
    }
    let places = uses(here, name, &whole, statement)?;
    let mut used: Vec<&str> = Vec::new();
    for (_, member) in &places {
        if !used.contains(member) {
            used.push(member);
        }
    }
    if used.is_empty() {
        return None;
    }
    let (mut lines, mut path) = (Vec::new(), whole.path.clone());
    if whole.hashed && used.len() > 1 {
        let entry = fresh(tree, function, &format!("{name}_entry"));
        lines.push(format!("let {entry} = {path};"));
        path = entry;
    }
    let new = |member: &str| fresh(tree, function, &format!("{name}_{member}"));
    lines
        .extend(used.iter().map(|member| format!("let {} = {path}.{member}.read();", new(member))));
    // Each edit declares one name, so that a common patch can give it another one.
    let last = lines.pop()?;
    let mut edits: Vec<Edit> = lines.iter().map(|line| here.before(statement, line)).collect();
    edits.push(here.edit(tree.range(statement), last));
    edits.extend(places.iter().map(|&(range, member)| here.edit(range, new(member))));
    whole.suggest(here, &used, edits)
}

/// `path.read().member`.
fn direct(here: &Here, node: Node) -> Option<Suggestion> {
    let tree = here.tree;
    let View::Field { object, name } = tree.view(node) else { return None };
    let whole = whole(here, object)?;
    let member = tree.text(name);
    whole.members.iter().find(|(other, _)| other == member)?;
    let text = format!("{}.{member}.read()", whole.path);
    whole.suggest(here, &[member], vec![here.edit(tree.range(node), text)])
}

pub(super) fn unused(here: &Here) -> Vec<Suggestion> {
    let tree = here.tree;
    let found = tree.inside(here.function.body).filter_map(|node| match tree.kind(node) {
        "StatementLet" => named(here, node),
        _ => direct(here, node),
    });
    found.collect()
}
