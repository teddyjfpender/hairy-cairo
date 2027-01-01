//! Suggestions with their edits, from the values that a function computes again.

use std::collections::{BTreeSet, HashSet};
use std::fmt::Write;

use super::cost::{Range, Rule};
use super::effects::{Function, GETTERS, Library, can_panic};
use super::flow::{Class, Form, Found, Hoist, Origin, Use};
use super::tree::{Node, Tree};
use super::types::{Types, bits};

/// Replace a range of a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Edit {
    pub(super) file: usize,
    pub(super) range: Range,
    pub(super) text: String,
}

/// What must hold for a suggestion to keep the behaviour.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Safety {
    /// The rules on the source text found nothing that can change the value.
    SameValue,
    /// Nothing about values changes. Only the place where a call runs out of gas can.
    GasOnly,
    /// A specialized arithmetic kernel requires a review of source assumptions.
    Review,
    /// Data that a deployed contract has stored cannot be read any more.
    Layout,
}

#[derive(Clone, Debug)]
pub(super) struct Suggestion {
    pub(super) kind: &'static str,
    pub(super) file: usize,
    pub(super) line: usize,
    pub(super) function: String,
    pub(super) title: String,
    pub(super) reason: String,
    pub(super) assumes: String,
    pub(super) safety: Safety,
    pub(super) rule: Rule,
    pub(super) edits: Vec<Edit>,
}

/// One function of one file.
#[derive(Clone, Copy, Debug)]
pub(super) struct Here<'a> {
    pub(super) library: &'a Library,
    pub(super) types: &'a Types,
    pub(super) tree: &'a Tree,
    pub(super) function: &'a Function,
}

/// A place that repeats a value and cannot be changed, with the reason.
#[derive(Clone, Debug)]
pub(super) struct Skipped {
    pub(super) file: usize,
    pub(super) line: usize,
    pub(super) ranges: Vec<Range>,
    pub(super) what: String,
    pub(super) reason: String,
}

pub(super) fn list(lines: &[usize]) -> String {
    let lines: Vec<String> = lines.iter().map(ToString::to_string).collect();
    match lines.as_slice() {
        [one] => format!("line {one}"),
        [first @ .., last] => format!("lines {} and {last}", first.join(", ")),
        [] => String::new(),
    }
}

/// A name in the style of Cairo variables that the function does not use.
pub(super) fn fresh(tree: &Tree, function: &Function, wish: &str) -> String {
    let used: HashSet<&str> = tree.identifiers(function.node).collect();
    let mut name = wish.to_lowercase();
    if used.contains(name.as_str()) || crate::gas::advise::KEYWORDS.contains(&name.as_str()) {
        name.push_str("_value");
    }
    let (base, mut count) = (name.clone(), 1);
    while used.contains(name.as_str()) {
        count += 1;
        name = format!("{base}{count}");
    }
    name
}

impl Here<'_> {
    pub(super) fn edit(&self, range: Range, text: impl Into<String>) -> Edit {
        Edit { file: self.function.file, range, text: text.into() }
    }

    /// Declare a variable before a statement.
    pub(super) fn before(&self, statement: Node, text: &str) -> Edit {
        let (start, _) = self.tree.range(statement);
        self.edit((start, start), format!("{text}\n{}", self.tree.indent(statement)))
    }

    fn lines(&self, uses: &[Use]) -> String {
        let lines: BTreeSet<usize> = uses.iter().map(|one| self.tree.line_of(one.node)).collect();
        list(&lines.into_iter().collect::<Vec<_>>())
    }

    fn ranges(&self, uses: &[Use]) -> Vec<Range> {
        uses.iter().map(|one| self.tree.range(one.node)).collect()
    }

    fn suggest(&self, kind: &'static str, node: Node, rule: Rule, edits: Vec<Edit>) -> Suggestion {
        Suggestion {
            kind,
            file: self.function.file,
            line: self.tree.line_of(node),
            function: self.function.name.clone(),
            title: String::new(),
            reason: String::new(),
            assumes: String::new(),
            safety: Safety::SameValue,
            rule,
            edits,
        }
    }

    pub(super) fn all(&self, found: &Found) -> (Vec<Suggestion>, Vec<Skipped>) {
        let (mut good, mut skipped) = (Vec::new(), Vec::new());
        for refusal in &found.refusals {
            skipped.push(self.skip(refusal.node, &refusal.key, refusal.reason.clone()));
        }
        for origin in found.origins.iter().filter(|origin| !origin.again.is_empty()) {
            let made = match origin.class {
                Class::Storage => self.storage(origin),
                Class::Address => self.address(origin),
                Class::Info => self.info(origin),
                Class::Call => self.call(origin),
            };
            match made {
                Ok(suggestion) => good.push(suggestion),
                Err(reason) => {
                    for one in &origin.again {
                        skipped.push(self.skip(one.node, &origin.key, reason.clone()));
                    }
                }
            }
        }
        for hoist in &found.hoists {
            match self.hoist(hoist) {
                Ok(suggestion) => good.push(suggestion),
                Err(reason) => skipped.push(self.skip(hoist.uses[0].node, &hoist.key, reason)),
            }
        }
        (good, skipped)
    }

    fn skip(&self, node: Node, what: &str, reason: String) -> Skipped {
        let (file, line) = (self.function.file, self.tree.line_of(node));
        Skipped { file, line, ranges: vec![self.tree.range(node)], what: what.to_owned(), reason }
    }

    fn copied(&self, names: &[String]) -> Result<String, String> {
        let ty = self.types.stored(names).ok_or("the type of the variable is not known")?;
        if self.types.is_copy(&ty) {
            return Ok(ty);
        }
        Err(format!("a value of type {ty} cannot be used twice"))
    }

    /// Give the first value a name, unless it has one.
    fn hold(&self, origin: &Origin, wish: &str) -> Result<(String, Vec<Edit>), String> {
        if let Some(name) = &origin.bound {
            return Ok((name.clone(), Vec::new()));
        }
        let statement = self.statement(origin)?;
        let name = fresh(self.tree, self.function, wish);
        let value = origin.written.unwrap_or(origin.first.node);
        let declare = format!("let {name} = {};", self.tree.text(value));
        let mut edits =
            vec![self.before(statement, &declare), self.edit(self.tree.range(value), &name)];
        edits.extend(origin.also.iter().map(|one| self.edit(self.tree.range(one.node), &name)));
        Ok((name, edits))
    }

    fn statement(&self, origin: &Origin) -> Result<Node, String> {
        let line = self.tree.line_of(origin.first.node);
        origin.statement.map_err(|why| format!("line {line} has the value first, but {why}"))
    }

    /// The first lines with a value. Of several ones, each call runs one.
    fn first(&self, origin: &Origin) -> String {
        let uses: Vec<Use> = origin.also.iter().copied().chain([origin.first]).collect();
        self.lines(&uses)
    }

    fn storage(&self, origin: &Origin) -> Result<Suggestion, String> {
        let ty = self.copied(&origin.names)?;
        let field = origin.names.last().cloned().unwrap_or_default();
        let (name, mut edits) = self.hold(origin, &field)?;
        // A number needs its type, because nothing else gives one.
        if let (Some(first), Some(_), Some(_)) = (edits.first_mut(), origin.written, bits(&ty)) {
            first.text =
                first.text.replacen(&format!("let {name} ="), &format!("let {name}: {ty} ="), 1);
        }
        edits.extend(origin.again.iter().map(|one| self.edit(self.tree.range(one.node), &name)));
        let rule = Rule::All(self.ranges(&origin.again));
        let mut out = self.suggest("repeated-read", origin.again[0].node, rule, edits);
        let verb = if origin.written.is_some() { "written" } else { "read" };
        out.title = format!("use the value of `{}` again", origin.key);
        out.reason = format!(
            "the value was {verb} on {} and is read again on {}",
            self.first(origin),
            self.lines(&origin.again)
        );
        out.assumes =
            "Nothing between these lines writes this variable or calls another contract. \
                       A rule on the source text checked that by names."
                .into();
        Ok(out)
    }

    fn address(&self, origin: &Origin) -> Result<Suggestion, String> {
        let field = origin.names.last().cloned().unwrap_or_default();
        let mut edits = Vec::new();
        let name = if let Some(name) = &origin.bound {
            name.clone()
        } else {
            let statement = self.statement(origin)?;
            let name = fresh(self.tree, self.function, &format!("{field}_entry"));
            let path = self.path(origin.first).ok_or("the form of the path is not known")?;
            edits.push(self.before(statement, &format!("let {name} = {path};")));
            edits.push(self.point(origin.first, &name));
            edits.extend(origin.also.iter().map(|&one| self.point(one, &name)));
            name
        };
        edits.extend(origin.again.iter().map(|&one| self.point(one, &name)));
        let forms: Vec<Form> = origin
            .again
            .iter()
            .chain(&origin.also)
            .chain([&origin.first])
            .map(|one| one.form)
            .collect();
        edits.extend(self.imports(&forms));
        let (mut inside, mut exact) = (Vec::new(), Vec::new());
        for one in &origin.again {
            let (start, end) = self.tree.range(one.node);
            // The part before the value holds the path.
            let path = self.value(*one).unwrap_or(end);
            inside.push((start, path));
            exact.extend((path < end).then_some((start, end)));
        }
        let rule = Rule::Hashes { inside, exact };
        let mut out = self.suggest("repeated-address", origin.again[0].node, rule, edits);
        out.title = format!("compute the address of `{}` once", origin.key);
        out.reason = format!(
            "the key is hashed on {} and again on {}",
            self.first(origin),
            self.lines(&origin.again)
        );
        out.assumes = "The key does not change between these lines. A rule on the source text \
                       checked that. The storage is read and written as before."
            .into();
        Ok(out)
    }

    /// The path of an entry as `map.entry(key)`.
    fn path(&self, one: Use) -> Option<String> {
        if one.form == Form::Whole {
            return Some(self.tree.text(one.node).to_owned());
        }
        let &[object, _, call] = self.tree.children(one.node) else { return None };
        let (_, key) = *self.tree.args(call).first()?;
        Some(format!("{}.entry({})", self.tree.text(object), self.tree.text(key)))
    }

    /// Where the value of `map.write(key, value)` starts.
    fn value(&self, one: Use) -> Option<usize> {
        let &call = self.tree.children(one.node).get(2).filter(|_| one.form == Form::Write)?;
        self.tree.args(call).get(1).map(|&(_, value)| self.tree.range(value).0)
    }

    /// Use the variable `name` in place of the path.
    fn point(&self, one: Use, name: &str) -> Edit {
        let (start, end) = self.tree.range(one.node);
        match (one.form, self.value(one)) {
            (Form::Whole, _) | (Form::Write, None) => self.edit((start, end), name),
            (Form::Read, _) => self.edit((start, end), format!("{name}.read()")),
            (Form::Write, Some(value)) => self.edit((start, value), format!("{name}.write(")),
        }
    }

    /// The new form needs other traits in scope.
    pub(super) fn imports(&self, forms: &[Form]) -> Option<Edit> {
        let mut needed = BTreeSet::new();
        for form in forms {
            match form {
                Form::Whole => {}
                Form::Read => {
                    needed.extend(["StoragePathEntry", "StoragePointerReadAccess"]);
                }
                Form::Write => {
                    needed.extend(["StoragePathEntry", "StoragePointerWriteAccess"]);
                }
            }
        }
        let tree = self.tree;
        let module = tree.around(self.function.node).find(|&n| tree.is(n, "ModuleBody"));
        let items = tree.child(module.unwrap_or(0), "ModuleItemList")?;
        for &item in tree.children(items).iter().filter(|&&n| tree.is(n, "ItemUse")) {
            let names: HashSet<&str> = tree.identifiers(item).collect();
            if tree.tokens(item).contains("starknet::storage::*") {
                return None;
            }
            needed.retain(|name| !names.contains(name));
        }
        if needed.is_empty() {
            return None;
        }
        let first = *tree.children(items).first()?;
        let names: Vec<&str> = needed.into_iter().collect();
        let line = if let [one] = names.as_slice() {
            format!("use starknet::storage::{one};")
        } else {
            format!("use starknet::storage::{{{}}};", names.join(", "))
        };
        Some(self.before(first, &line))
    }

    fn getter(&self, one: &Use) -> String {
        let tokens = self.tree.tokens(one.node);
        let name = tokens.trim_end_matches("()");
        name.rsplit("::").next().unwrap_or(name).to_owned()
    }

    fn info(&self, origin: &Origin) -> Result<Suggestion, String> {
        let uses: Vec<Use> =
            [&[origin.first], origin.also.as_slice(), origin.again.as_slice()].concat();
        let names: BTreeSet<String> = uses.iter().map(|one| self.getter(one)).collect();
        let (mut edits, title) = if names.len() == 1 {
            let name = self.getter(&origin.first);
            let (held, mut edits) = self.hold(origin, name.trim_start_matches("get_"))?;
            edits
                .extend(origin.again.iter().map(|one| self.edit(self.tree.range(one.node), &held)));
            (edits, format!("call `{name}` once"))
        } else {
            let statement = self.statement(origin)?;
            let held = fresh(self.tree, self.function, "execution_info");
            let declare = format!("let {held} = starknet::get_execution_info().unbox();");
            let mut edits = vec![self.before(statement, &declare)];
            for one in &uses {
                let text = member(&held, &self.getter(one)).ok_or("the whole info is used")?;
                edits.push(self.edit(self.tree.range(one.node), text));
            }
            (edits, "ask for the execution info once".to_owned())
        };
        edits.dedup();
        let rule = Rule::All(self.ranges(&origin.again));
        let mut out = self.suggest("repeated-info", origin.again[0].node, rule, edits);
        out.title = title;
        out.reason = format!(
            "this makes the system call get_execution_info on {} and again on {}",
            self.first(origin),
            self.lines(&origin.again)
        );
        out.assumes = "The answer is the same during one call of an entry point.".into();
        Ok(out)
    }

    fn call(&self, origin: &Origin) -> Result<Suggestion, String> {
        let tree = self.tree;
        let name = &origin.names[0];
        let mut returns: Vec<Option<&String>> =
            self.library.named(name).map(|function| function.returns.as_ref()).collect();
        returns.dedup();
        let ty = match returns.as_slice() {
            [ty] => ty.map(String::as_str),
            // Hash functions of the core library.
            [] => Some("felt252"),
            _ => return Err("functions with this name have different types".into()),
        };
        let rule = Rule::All(self.ranges(&origin.again));
        let edits = if let Some(ty) = ty {
            if !self.types.is_copy(ty) {
                return Err(format!("a value of type {ty} cannot be used twice"));
            }
            let (held, mut edits) = self.hold(origin, name.trim_start_matches("get_"))?;
            edits.extend(origin.again.iter().map(|one| self.edit(tree.range(one.node), &held)));
            edits
        } else {
            let statements = origin.again.iter().map(|one| {
                let statement = tree.parent(one.node).filter(|&n| tree.is(n, "StatementExpr"))?;
                Some(self.edit(tree.range(statement), ""))
            });
            statements.collect::<Option<Vec<_>>>().ok_or("the call is not a statement")?
        };
        let mut out = self.suggest("repeated-call", origin.again[0].node, rule, edits);
        out.title = format!("call `{}` once", origin.key);
        out.reason = format!(
            "the call on {} has the same result on {}",
            self.first(origin),
            self.lines(&origin.again)
        );
        out.assumes = "The function only reads, and nothing between these lines writes what it \
                       reads or calls another contract. A rule on the source text checked that by \
                       names."
            .into();
        Ok(out)
    }

    fn hoist(&self, hoist: &Hoist) -> Result<Suggestion, String> {
        let first = hoist.uses[0];
        let mut strict = None;
        let wish = if hoist.class == Class::Info {
            let names: BTreeSet<String> = hoist.uses.iter().map(|one| self.getter(one)).collect();
            if names.len() > 1 {
                return Err("several facts about the transaction are used in the loop".into());
            }
            self.getter(&first).trim_start_matches("get_").to_owned()
        } else {
            let ty = self.copied(&hoist.names)?;
            // The read can be in a branch, and the loop can run zero times.
            if hoist.uses.iter().any(|one| can_panic(self.tree, one.node)) {
                return Err(
                    "nothing in the loop changes it, but its key can panic, and before the \
                            loop that would also happen in a call that never gets to this line"
                        .into(),
                );
            }
            strict = self.types.can_refuse(&ty).then_some(ty);
            hoist.names.last().cloned().unwrap_or_default()
        };
        let name = fresh(self.tree, self.function, &wish);
        let text = self.tree.text(first.node);
        let mut edits = vec![self.before(hoist.statement, &format!("let {name} = {text};"))];
        edits.extend(hoist.uses.iter().map(|one| self.edit(self.tree.range(one.node), &name)));
        let rule = Rule::Once(self.ranges(&hoist.uses));
        let mut out = self.suggest("read-in-loop", first.node, rule, edits);
        out.title = format!("read `{text}` before the loop");
        out.reason = format!(
            "the loop on line {} reads it each time, and nothing in the loop changes it",
            self.tree.line_of(hoist.statement)
        );
        out.assumes = "The loop writes no variable with this name and calls no other contract. A \
                       rule on the source text checked that. A call that never gets to this line, for \
                       example because the loop runs zero times, gets dearer by one read."
            .into();
        if let Some(ty) = strict {
            let _ = write!(
                out.assumes,
                " It panics if the slot holds no valid {ty}, for example because nothing was \
                 written yet."
            );
        }
        Ok(out)
    }
}

/// The member of the execution info that a function of the core library returns.
fn member(info: &str, getter: &str) -> Option<String> {
    let member = match getter {
        "get_caller_address" => "caller_address",
        "get_contract_address" => "contract_address",
        "get_block_timestamp" => "block_info.unbox().block_timestamp",
        "get_block_number" => "block_info.unbox().block_number",
        "get_tx_info" => "tx_info",
        "get_block_info" => "block_info",
        _ => return None,
    };
    debug_assert!(GETTERS.contains(&getter));
    Some(format!("{info}.{member}"))
}
