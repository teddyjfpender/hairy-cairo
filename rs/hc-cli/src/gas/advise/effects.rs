//! What a call can do to storage, from the source text alone.
//!
//! Functions are found by name only, so the effect of a call is the union of all functions with
//! that name in all files that were read. A name that no file declares and that is neither in
//! [`PLAIN`] nor in [`CORE`] can do anything. The rules of this file decide what `hc advise` calls safe, so every
//! doubt goes to the side of "can write" and "can call out".

use std::collections::{BTreeSet, HashMap, HashSet};

use super::tree::{Node, Tree, View};

/// Functions of the core library without generic parameters that neither touch storage nor run other
/// code. `tools/gen_core_pure.py` finds them in the source of the core library.
const CORE: &str = include_str!("core_pure.txt");

/// More functions of the core library, checked by hand. Most are generic: what they call from the
/// project has a name that is known, or is a closure whose lines count for the caller.
const PLAIN: &str = " into try_into unwrap expect unwrap_or unwrap_or_default unwrap_or_else is_some \
    is_none is_ok is_err ok_or ok err unwrap_err expect_err is_some_and is_none_or and_then map \
    map_err take replace is_zero is_non_zero zero one is_one len append append_span span at get \
    pop_front pop_back pop_front_n multi_pop_front multi_pop_back is_empty slice serialize \
    deserialize clone new default min max pow sqrt assert panic panic_with_felt252 panic_with_const_felt252 \
    div_rem safe_div_rem wide_mul wide_square overflowing_add overflowing_sub overflowing_mul \
    wrapping_add wrapping_sub wrapping_mul checked_add checked_sub checked_mul saturating_add \
    saturating_sub saturating_mul poseidon_hash_span hades_permutation pedersen update \
    update_with finalize emit snapshot iter into_iter next collect filter fold any all enumerate \
    zip rev count unbox deref insert entry squash contract_address_const as_path as_ptr \
    keccak_u256s_be_inputs keccak_u256s_le_inputs keccak_u256s_be keccak_u256s_le cairo_keccak \
    compute_sha256_byte_array compute_sha256_u32_array compute_keccak_byte_array append_word \
    append_byte format concat withdraw_gas withdraw_gas_all get_builtin_costs \
    get_caller_address get_contract_address get_block_timestamp get_block_number get_tx_info \
    get_block_info get_execution_info get_sequencer_address check_ecdsa_signature \
    recover_public_key is_valid_signature_span verify_eth_signature is_eth_signature_valid \
    storage_base_address_from_felt252 storage_address_from_base \
    storage_address_from_base_and_offset selector ";

/// System calls that run code of another contract, or that can lead back to this one.
const CALLS_OUT: [&str; 5] = [
    "call_contract_syscall",
    "library_call_syscall",
    "deploy_syscall",
    "meta_tx_v0_syscall",
    "replace_class_syscall",
];

/// System calls that leave something in the receipt of the transaction: an event, or a message to L1.
const SHOWN: [&str; 2] = ["emit_event_syscall", "send_message_to_l1_syscall"];

/// System calls that only compute, or that ask for a fact which nothing in the transaction changes.
const QUIET: &str = " get_block_hash_syscall get_execution_info_syscall get_execution_info_v2_syscall \
    get_execution_info_v3_syscall keccak_syscall secp256k1_add_syscall \
    secp256k1_get_point_from_x_syscall secp256k1_get_xy_syscall secp256k1_mul_syscall \
    secp256k1_new_syscall secp256r1_add_syscall secp256r1_get_point_from_x_syscall \
    secp256r1_get_xy_syscall secp256r1_mul_syscall secp256r1_new_syscall \
    sha256_process_block_syscall sha512_process_block_syscall ";

/// Methods that take a value out of its wrapper. On a dispatcher they do not call the contract.
const UNWRAP: [&str; 9] =
    ["read", "unwrap", "expect", "unbox", "clone", "deref", "is_some", "is_none", "unwrap_syscall"];

/// Traits whose functions run without a call in the source: operators and dropped values.
const SILENT: &str = " Add Sub Mul Div Rem DivRem Neg Not BitNot BitAnd BitOr BitXor PartialEq \
    PartialOrd Index IndexView AddAssign SubAssign MulAssign DivAssign RemAssign Destruct \
    PanicDestruct Deref DerefMut AddEq SubEq MulEq DivEq RemEq ";

fn listed(list: &str, name: &str) -> bool {
    list.split(' ').any(|word| word == name)
}

/// What a piece of code can do. Names are the members of storage paths.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Effect {
    /// It can run another contract. The text says why.
    pub(super) calls_out: Option<String>,
    /// It can write to a place that is not known. The text says why.
    pub(super) writes_any: Option<String>,
    pub(super) writes: BTreeSet<String>,
    pub(super) reads: BTreeSet<String>,
    /// It reads storage without a name.
    pub(super) reads_any: bool,
    /// It emits an event or sends a message to L1. Storage stays as it is, but each run counts.
    shown: bool,
}

impl Effect {
    pub(super) fn join(&mut self, other: &Self) {
        if self.calls_out.is_none() {
            self.calls_out.clone_from(&other.calls_out);
        }
        if self.writes_any.is_none() {
            self.writes_any.clone_from(&other.writes_any);
        }
        self.writes.extend(other.writes.iter().cloned());
        self.reads.extend(other.reads.iter().cloned());
        self.reads_any |= other.reads_any;
        self.shown |= other.shown;
    }

    /// Nobody can see if the code runs one more time.
    pub(super) fn only_reads(&self) -> bool {
        self.keeps_storage() && !self.shown
    }

    /// What is known about storage before the code is true after it.
    pub(super) fn keeps_storage(&self) -> bool {
        self.calls_out.is_none() && self.writes_any.is_none() && self.writes.is_empty()
    }

    fn anything(why: String) -> Self {
        Self { writes_any: Some(why), ..Self::default() }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Param {
    pub(super) name: String,
    pub(super) ty: String,
    pub(super) by_ref: bool,
    pub(super) mutable: bool,
}

/// A function with a body.
#[derive(Debug)]
pub(super) struct Function {
    pub(super) file: usize,
    pub(super) node: Node,
    pub(super) name: String,
    pub(super) params: Vec<Param>,
    pub(super) returns: Option<String>,
    pub(super) body: Node,
    pub(super) scope: Scope,
    /// It implements an operator.
    silent: bool,
}

/// Names that mean something else than a plain value in one function.
#[derive(Debug, Default)]
pub(super) struct Scope {
    /// Variables that hold the state of a contract or a component.
    state: HashSet<String>,
    /// Variables that hold a storage path, with the expression.
    paths: HashMap<String, Node>,
    /// Variables that can change.
    pub(super) mutable: HashSet<String>,
    /// Generic parameters. A call through one runs code that the user of a component supplies.
    generic: HashSet<String>,
    /// Variables that can hold a closure. A call of one is no call of a function with its name.
    closures: HashSet<String>,
}

/// A place in storage, as the source text names it.
#[derive(Clone, Debug, Default)]
pub(super) struct Cell {
    /// Two equal keys are the same place, as long as no name in `uses` changed.
    pub(super) key: String,
    /// Members on the path. A write to a path with none of these names is another place.
    pub(super) names: Vec<String>,
    /// Variables in the path.
    pub(super) uses: BTreeSet<String>,
    /// All keys are values without effects, so `key` means the same each time.
    pub(super) stable: bool,
    /// The part up to the last key of a map: its text and how the source spells it.
    pub(super) entry: Option<(String, Node)>,
}

impl Function {
    fn read(tree: &Tree, file: usize, node: Node) -> Option<Self> {
        let declaration = tree.child(node, "FunctionDeclaration")?;
        let name = tree.text(tree.child(declaration, "TerminalIdentifier")?).to_owned();
        let body = tree.child(node, "ExprBlock")?;
        let signature = tree.child(declaration, "FunctionSignature")?;
        let list = tree.child(signature, "ParamList");
        let params: Vec<Param> = list
            .map(|list| tree.children(list))
            .unwrap_or_default()
            .iter()
            .filter(|&&param| tree.is(param, "Param"))
            .filter_map(|&param| {
                let modifiers = tree.child(param, "ModifierList").map_or("", |m| tree.text(m));
                let clause = tree.child(param, "TypeClause");
                Some(Param {
                    name: tree.text(tree.child(param, "TerminalIdentifier")?).to_owned(),
                    ty: clause
                        .and_then(|c| tree.children(c).last())
                        .map_or(String::new(), |&ty| tree.tokens(ty)),
                    by_ref: modifiers.contains("ref"),
                    mutable: modifiers.contains("mut"),
                })
            })
            .collect();
        let returns = tree
            .child(signature, "ReturnTypeClause")
            .and_then(|clause| tree.children(clause).last())
            .map(|&ty| tree.tokens(ty));
        let scope = Scope::read(tree, node, &params, body);
        let owner = tree.around(node).find(|&n| tree.is(n, "ItemImpl"));
        let silent = owner.and_then(|owner| tree.child(owner, "ExprPath")).is_some_and(|path| {
            tree.segments(path).last().is_some_and(|name| listed(SILENT, name))
        });
        Some(Self { file, node, name, params, returns, body, scope, silent })
    }
}

fn holds_state(ty: &str) -> bool {
    ["ContractState", "ComponentState"].iter().any(|state| ty.contains(state))
}

impl Scope {
    fn read(tree: &Tree, node: Node, params: &[Param], body: Node) -> Self {
        let mut scope = Self::default();
        for param in params {
            if holds_state(&param.ty) {
                scope.state.insert(param.name.clone());
            } else if param.by_ref || param.mutable {
                scope.mutable.insert(param.name.clone());
            }
        }
        for outer in std::iter::once(node).chain(tree.around(node)) {
            let declaration = tree.child(outer, "FunctionDeclaration").unwrap_or(outer);
            for list in tree
                .children(declaration)
                .iter()
                .filter(|&&n| tree.is(n, "WrappedGenericParamList"))
            {
                scope.generic.extend(tree.identifiers(*list).map(str::to_owned));
            }
        }
        let mut seen: HashMap<&str, usize> = HashMap::new();
        for name in tree.declared(body) {
            *seen.entry(name).or_default() += 1;
        }
        // Another variable with this name need not hold the state.
        scope.state.retain(|name| !seen.contains_key(name.as_str()));
        scope.closures.extend(params.iter().map(|param| param.name.clone()));
        for pattern in tree.inside(body).filter(|&n| tree.child(n, "ModifierList").is_some()) {
            // `mut x` in a pattern. The other modifier is `ref` of an argument.
            if let Some(name) = tree.child(pattern, "TerminalIdentifier") {
                scope.mutable.insert(tree.text(name).to_owned());
            }
        }
        for statement in tree.inside(body).filter(|&n| tree.is(n, "StatementLet")) {
            let Some((name, value)) = simple_let(tree, statement) else { continue };
            if tree.is(value, "ExprClosure") {
                scope.closures.insert(name.to_owned());
            }
            // With one declaration the name means the same in the whole function.
            if seen.get(name) != Some(&1) || params.iter().any(|param| param.name == name) {
                continue;
            }
            if tree.tokens(value).starts_with("get_dep_component!") {
                scope.state.insert(name.to_owned());
            } else if scope.cell(tree, value).is_some_and(|cell| !cell.names.is_empty()) {
                scope.paths.insert(name.to_owned(), value);
            }
        }
        scope
    }

    pub(super) fn is_state(&self, name: &str) -> bool {
        self.state.contains(name)
    }

    /// The storage path that a variable holds.
    pub(super) fn path(&self, name: &str) -> Option<Node> {
        self.paths.get(name).copied()
    }

    /// The storage place that an expression names, without `read` and `write`.
    pub(super) fn cell(&self, tree: &Tree, node: Node) -> Option<Cell> {
        match tree.view(node) {
            View::Name => {
                let name = tree.text(node);
                if self.state.contains(name) {
                    return Some(Cell { key: name.into(), stable: true, ..Cell::default() });
                }
                // The keys of the path were read at its declaration, so the variable is the key.
                let path = self.cell(tree, *self.paths.get(name)?)?;
                let uses = BTreeSet::from([name.to_owned()]);
                Some(Cell { key: name.into(), names: path.names, uses, stable: true, entry: None })
            }
            View::Field { object, name } => {
                let mut cell = self.cell(tree, object)?;
                cell.names.push(tree.text(name).to_owned());
                cell.key = format!("{}.{}", cell.key, tree.text(name));
                Some(cell)
            }
            View::Method { object, call } => {
                let mut cell = self.cell(tree, object)?;
                match (tree.callee(call).as_slice(), tree.args(call).as_slice()) {
                    (["entry"], &[(false, key)]) if !cell.names.is_empty() => {
                        self.enter(tree, &mut cell, key, node);
                    }
                    (["as_path" | "as_ptr" | "deref"], []) => {}
                    _ => return None,
                }
                Some(cell)
            }
            _ => (tree.is(node, "ExprParenthesized"))
                .then(|| self.cell(tree, tree.children(node)[1]))?,
        }
    }

    /// Go from a map to one of its entries.
    pub(super) fn enter(&self, tree: &Tree, cell: &mut Cell, key: Node, node: Node) {
        cell.stable &= self.stable(tree, key, &mut cell.uses);
        cell.key = format!("{}[{}]", cell.key, tree.tokens(key));
        cell.entry = Some((cell.key.clone(), node));
    }

    /// The expression is the state of this contract, a part of it, or a path in it. A value that was
    /// read from storage is not: it can be the address of another contract.
    fn is_own(&self, tree: &Tree, node: Node) -> bool {
        if matches!(tree.kind(node), "ExprParenthesized" | "ExprUnary") {
            return tree.children(node).get(1).is_some_and(|&inner| self.is_own(tree, inner));
        }
        self.cell(tree, node).is_some()
    }

    /// The expression has no effects, and gives the same value while no variable in `uses` changes.
    #[allow(clippy::self_only_used_in_recursion)]
    pub(super) fn stable(&self, tree: &Tree, node: Node, uses: &mut BTreeSet<String>) -> bool {
        let mut all = |nodes: &[Node]| nodes.iter().all(|&n| self.stable(tree, n, uses));
        match tree.view(node) {
            View::Name => {
                uses.insert(tree.text(node).to_owned());
                return true;
            }
            View::Field { object, .. } => return all(&[object]),
            View::Method { object, call } => {
                let args: Vec<Node> = tree.args(call).into_iter().map(|(_, value)| value).collect();
                let plain = ["into", "try_into", "unwrap", "unbox", "span"];
                return tree.callee(call).last().is_some_and(|name| plain.contains(name))
                    && all(&[object])
                    && all(&args);
            }
            View::Call { call } => {
                return tree.args(call).is_empty()
                    && tree.callee(call).last().is_some_and(|name| GETTERS.contains(name));
            }
            View::Other => {}
        }
        match tree.kind(node) {
            "ExprPath"
            | "TerminalLiteralNumber"
            | "TerminalShortString"
            | "TerminalTrue"
            | "TerminalFalse" => true,
            "ExprParenthesized" | "ExprUnary" => all(&tree.children(node)[1..2]),
            "ExprBinary" => {
                let &[left, operator, right] = tree.children(node) else { return false };
                let plain =
                    ["TerminalPlus", "TerminalMinus", "TerminalMul", "TerminalDiv", "TerminalMod"];
                plain.contains(&tree.kind(operator)) && all(&[left, right])
            }
            "ExprListParenthesized" => tree.child(node, "ExprList").is_none_or(|list| {
                let items: Vec<Node> = tree
                    .children(list)
                    .iter()
                    .copied()
                    .filter(|&n| !tree.is(n, "TerminalComma"))
                    .collect();
                all(&items)
            }),
            _ => false,
        }
    }
}

/// The evaluation of an expression can end the call: arithmetic, or a value that is not there. The
/// types are not known, so arithmetic of `felt252` counts too.
pub(super) fn can_panic(tree: &Tree, node: Node) -> bool {
    tree.inside(node).any(|at| match (tree.kind(at), tree.children(at)) {
        ("ExprBinary", &[_, operator, _]) => !tree.is(operator, "TerminalDot"),
        ("ExprUnary", &[operator, _]) => tree.is(operator, "TerminalMinus"),
        ("ExprFunctionCall", _) => {
            tree.callee(at).last().is_some_and(|name| matches!(*name, "unwrap" | "expect"))
        }
        _ => false,
    })
}

/// Values that stay the same during one call of an entry point.
pub(super) const GETTERS: [&str; 7] = [
    "get_caller_address",
    "get_contract_address",
    "get_block_timestamp",
    "get_block_number",
    "get_tx_info",
    "get_block_info",
    "get_execution_info",
];

/// The variable and the value of `let x = value;`.
pub(super) fn simple_let(tree: &Tree, statement: Node) -> Option<(&str, Node)> {
    let children = tree.children(statement);
    let at = |kind| children.iter().position(|&child| tree.is(child, kind));
    if at("LetElseClause").is_some() {
        return None;
    }
    let pattern = children[at("TerminalLet")? + 1];
    let plain = matches!(tree.kind(pattern), "PatternIdentifier" | "ExprPath")
        && tree.child(pattern, "ModifierList").is_none()
        && tree.text(pattern).chars().all(|c| c.is_alphanumeric() || c == '_');
    let value = children[at("TerminalEq")? + 1];
    plain.then(|| (tree.text(pattern), value))
}

/// Everything that is known by name in all files.
#[derive(Debug, Default)]
pub(super) struct Library {
    pub(super) functions: Vec<Function>,
    by_name: HashMap<String, Vec<usize>>,
    /// Functions of a contract interface. A call through a dispatcher runs another contract.
    interface: HashSet<String>,
    /// Variables and members that hold a dispatcher, by name.
    dispatchers: HashSet<String>,
    effects: HashMap<String, Effect>,
    /// An operator or a dropped value of this project has an effect.
    operators: Effect,
}

impl Library {
    pub(super) fn read(trees: &[Tree]) -> Self {
        let mut library = Self::default();
        for (file, tree) in trees.iter().enumerate() {
            for node in 0..tree.len() {
                match tree.kind(node) {
                    "FunctionWithBody" | "TraitItemFunction" => {
                        if let Some(function) = Function::read(tree, file, node) {
                            let at = library.functions.len();
                            library.by_name.entry(function.name.clone()).or_default().push(at);
                            library.functions.push(function);
                        }
                    }
                    "ItemTrait" if is_interface(tree, node) => {
                        library.interface.extend(trait_functions(tree, node));
                    }
                    _ => {}
                }
            }
        }
        for tree in trees {
            library.dispatchers(tree);
        }
        library.solve(trees);
        library
    }

    /// Names whose declared type or first value is a dispatcher. The interface can come from a file
    /// that was not read, so the names of its functions do not tell.
    fn dispatchers(&mut self, tree: &Tree) {
        for node in 0..tree.len() {
            let found = match tree.kind(node) {
                "Member" | "Param" => {
                    let clause = tree.child(node, "TypeClause").map(|clause| tree.tokens(clause));
                    let is_one = clause.is_some_and(|clause| clause.contains("Dispatcher"));
                    tree.child(node, "TerminalIdentifier").filter(|_| is_one).map(|n| tree.text(n))
                }
                "StatementLet" => simple_let(tree, node)
                    .filter(|&(_, value)| self.gives_dispatcher(tree, node, value))
                    .map(|(name, _)| name),
                _ => None,
            };
            if let Some(name) = found {
                self.dispatchers.insert(name.to_owned());
            }
        }
    }

    /// The value of a `let` is a dispatcher.
    fn gives_dispatcher(&self, tree: &Tree, statement: Node, value: Node) -> bool {
        // `let x: ADispatcher = ..` or `let x = ADispatcher { .. }`
        let text = tree.tokens(statement);
        let named = text.split_once("Dispatcher");
        if named.is_some_and(|(before, _)| !before.contains(['(', '{'])) {
            return true;
        }
        match tree.view(value) {
            View::Method { object, call } => {
                tree.callee(call).last().is_some_and(|name| UNWRAP.contains(name))
                    && self.is_dispatcher(tree, object)
            }
            View::Field { .. } | View::Name => self.is_dispatcher(tree, value),
            _ => false,
        }
    }

    fn is_dispatcher(&self, tree: &Tree, node: Node) -> bool {
        tree.identifiers(node)
            .any(|name| name.ends_with("Dispatcher") || self.dispatchers.contains(name))
    }

    /// Effects of functions that call each other: repeat until nothing is new.
    fn solve(&mut self, trees: &[Tree]) {
        loop {
            let mut next: HashMap<String, Effect> = HashMap::new();
            let mut operators = Effect::default();
            for function in &self.functions {
                let tree = &trees[function.file];
                let effect = self.effect(tree, &function.scope, function.body);
                if function.silent && !effect.only_reads() {
                    operators.join(&effect);
                }
                next.entry(function.name.clone()).or_default().join(&effect);
            }
            let done = next == self.effects && operators == self.operators;
            (self.effects, self.operators) = (next, operators);
            if done {
                return;
            }
        }
    }

    pub(super) fn named(&self, name: &str) -> impl Iterator<Item = &Function> + '_ {
        self.by_name.get(name).into_iter().flatten().map(|&at| &self.functions[at])
    }

    /// The function that a node is in.
    pub(super) fn around(&self, tree: &Tree, file: usize, node: Node) -> Option<&Function> {
        let owner = tree.around(node).find(|&n| tree.child(n, "FunctionDeclaration").is_some())?;
        self.functions.iter().find(|function| function.file == file && function.node == owner)
    }

    /// What all calls inside of a node can do.
    pub(super) fn effect(&self, tree: &Tree, scope: &Scope, node: Node) -> Effect {
        let mut sum = self.operators.clone();
        for at in tree.inside(node) {
            match tree.kind(at) {
                "ExprFunctionCall" => sum.join(&self.call(tree, scope, at)),
                "ExprInlineMacro" => sum.join(&self.expanded(tree, at)),
                _ => {}
            }
        }
        sum
    }

    /// The parser does not look into a macro. Every name before a bracket counts as a call.
    pub(super) fn expanded(&self, tree: &Tree, node: Node) -> Effect {
        let mut sum = Effect::default();
        let leaves: Vec<Node> =
            tree.inside(node).filter(|&n| tree.children(n).is_empty()).collect();
        for pair in leaves.windows(2) {
            let name = tree.text(pair[0]);
            if !tree.is(pair[0], "TerminalIdentifier") || tree.text(pair[1]) != "(" {
                continue;
            }
            match name {
                "read" => sum.reads_any = true,
                "write" => sum.join(&Effect::anything("a write in a macro".into())),
                _ if self.interface.contains(name) => {
                    sum.calls_out = Some(format!("a macro calls {name}"));
                }
                _ => sum.join(&self.by_text(name)),
            }
        }
        sum
    }

    fn by_text(&self, name: &str) -> Effect {
        // The function of the core library, also if the project has one with this name.
        let shown = name == "emit" || SHOWN.contains(&name);
        if let Some(effect) = self.effects.get(name) {
            return Effect { shown: shown || effect.shown, ..effect.clone() };
        }
        if shown {
            return Effect { shown, ..Effect::default() };
        }
        let constructor = name.starts_with(|c: char| c.is_ascii_uppercase());
        let core = CORE.lines().any(|line| line == name);
        if constructor || core || listed(PLAIN, name) || !self.by_name_missing(name) {
            return Effect::default();
        }
        Effect::anything(format!("the code of {name} is not known"))
    }

    /// During the first round of [`Self::solve`] a function has no effect yet.
    fn by_name_missing(&self, name: &str) -> bool {
        !self.by_name.contains_key(name)
    }

    /// What one call can do, without its arguments.
    pub(super) fn call(&self, tree: &Tree, scope: &Scope, call: Node) -> Effect {
        let path = tree.callee(call);
        let Some((&name, before)) = path.split_last() else {
            return Effect::anything("a call without a name".into());
        };
        let object = tree.parent(call).and_then(|parent| match tree.view(parent) {
            View::Method { object, call: this } if this == call => Some(object),
            _ => None,
        });
        if let Some(effect) = object.and_then(|object| storage(tree, scope, object, call, name)) {
            return effect;
        }
        if name.ends_with("_syscall") {
            return system(name);
        }
        if object.is_none() && before.is_empty() && scope.closures.contains(name) {
            return Effect::anything(format!("{name} is a variable that holds a function"));
        }
        let owner = before.last().copied().unwrap_or_default();
        if scope.generic.contains(owner) {
            return Effect::anything(format!(
                "{owner}::{name} is supplied by the user of this code"
            ));
        }
        if owner == "Store" && name == "read" {
            return Effect { reads_any: true, ..Effect::default() };
        }
        let internal = object.map_or_else(
            || tree.args(call).iter().any(|&(_, arg)| scope.is_own(tree, arg)),
            |object| scope.is_own(tree, object),
        );
        let outside = |object| !internal && self.is_dispatcher(tree, object);
        let dispatcher = owner.contains("Dispatcher")
            || (object.is_some_and(outside) && !UNWRAP.contains(&name));
        if dispatcher || (self.interface.contains(name) && !internal) {
            let why = Some(format!("{name} is called on another contract"));
            return Effect { calls_out: why, ..Effect::default() };
        }
        self.by_text(name)
    }

    /// An operator of this project changes something, so no line is safe to reason about.
    pub(super) fn has_silent_effects(&self) -> bool {
        !self.operators.only_reads()
    }
}

/// `read`, `write` and similar on a storage path. Other methods are functions.
fn storage(tree: &Tree, scope: &Scope, object: Node, call: Node, name: &str) -> Option<Effect> {
    let count = tree.args(call).len();
    let place = scope.cell(tree, object).filter(|place| !place.names.is_empty());
    let names = |place: Cell| place.names.into_iter().collect::<BTreeSet<_>>();
    match (name, place) {
        ("read", Some(place)) if count < 2 => {
            Some(Effect { reads: names(place), ..Effect::default() })
        }
        ("write", Some(place)) if count > 0 => {
            Some(Effect { writes: names(place), ..Effect::default() })
        }
        ("entry" | "as_path" | "as_ptr" | "deref", Some(_)) => Some(Effect::default()),
        // A vector in storage.
        ("append" | "push" | "pop" | "allocate", Some(place)) => {
            Some(Effect { writes: names(place), ..Effect::default() })
        }
        ("read", None) => Some(Effect { reads_any: true, ..Effect::default() }),
        ("write" | "write_at_offset", _) => {
            Some(Effect::anything("a write to a place that is not known".into()))
        }
        _ => None,
    }
}

fn system(name: &str) -> Effect {
    if SHOWN.contains(&name) {
        return Effect { shown: true, ..Effect::default() };
    }
    if CALLS_OUT.contains(&name) {
        let why = Some(format!("{name} can run other code"));
        return Effect { calls_out: why, ..Effect::default() };
    }
    match name {
        "storage_write_syscall" => Effect::anything("storage_write_syscall".into()),
        // The class of a contract can change like a storage variable.
        "storage_read_syscall" | "get_class_hash_at_syscall" => {
            Effect { reads_any: true, ..Effect::default() }
        }
        _ if listed(QUIET, name) => Effect::default(),
        _ => Effect::anything(format!("{name} is not known")),
    }
}

pub(super) fn is_interface(tree: &Tree, node: Node) -> bool {
    tree.child(node, "AttributeList")
        .is_some_and(|list| tree.tokens(list).contains("starknet::interface"))
}

fn trait_functions(tree: &Tree, node: Node) -> impl Iterator<Item = String> + '_ {
    tree.inside(node)
        .filter(|&n| tree.is(n, "TraitItemFunction"))
        .filter_map(|n| tree.child(n, "FunctionDeclaration"))
        .filter_map(|n| tree.child(n, "TerminalIdentifier"))
        .map(|n| tree.text(n).to_owned())
}
