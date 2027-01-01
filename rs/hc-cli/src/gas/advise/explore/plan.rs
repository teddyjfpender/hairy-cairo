//! Build one deterministic catalogue over original source offsets. Use only
//! non-overlapping edits. Rebuild each trial from the unmodified text.
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::super::{
    cost::Rule,
    effects::Library,
    hashes, in_tests, is_test,
    kernels::Kernels,
    lanes, patch, rules,
    suggest::{Edit, Here, Suggestion},
    tree::{self, Tree},
    types::Types,
};

pub(super) struct Plan {
    paths: Vec<PathBuf>,
    trees: Vec<Tree>,
    pub changes: Vec<Change>,
}

#[derive(Clone)]
pub(super) struct Change {
    pub rule: &'static str,
    file: usize,
    line: usize,
    name: String,
    notes: String,
    edits: Vec<Edit>,
}

impl From<Suggestion> for Change {
    fn from(s: Suggestion) -> Self {
        Self {
            rule: s.kind,
            file: s.file,
            line: s.line,
            name: s.function,
            notes: s.assumes,
            edits: s.edits,
        }
    }
}

fn collect(root: &Path, dir: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(dir)? {
        let e = entry?;
        let path = e.path();
        let name = path.strip_prefix(root)?;
        let text = name.to_str().context("expected UTF-8 paths")?;
        if is_test(text) {
            continue;
        }
        if e.file_type()?.is_dir() {
            collect(root, &path, files)?;
        } else if e.file_type()?.is_file() && path.extension().is_some_and(|s| s == "cairo") {
            ensure!(!text.contains(['\n', '\r', '\t']), "invalid source path");
            files.push(name.to_owned());
        }
    }
    Ok(())
}

fn plain(here: &Here, rule: &'static str, edits: Vec<Edit>, notes: &str) -> Change {
    let f = here.function;
    Change {
        rule,
        file: f.file,
        line: here.tree.line_of(f.node),
        name: f.name.clone(),
        edits,
        notes: notes.into(),
    }
}

fn placement(here: &Here, changes: &mut Vec<Change>) {
    let f = here.function;
    let tree = here.tree;
    let start = tree.range(f.node).0;
    let header = &tree.text[start..tree.range(f.body).0];
    if !header.contains("inline") && !header.contains("#[external") {
        let generic_impl = tree
            .inside(f.node)
            .any(|n| matches!(tree.kind(n), "GenericParamImpl" | "GenericParamImplAnonymous"));
        for (rule, mode) in [("inline", "always"), ("outline", "never")] {
            if generic_impl && mode == "always" {
                continue;
            }
            let text = format!("#[inline({mode})]\n{}", tree.indent(f.node));
            changes.push(plain(
                here,
                rule,
                vec![here.edit((start, start), text)],
                "Measure both class size and invocation cost.",
            ));
        }
    }
    let Some(list) = tree.child(f.body, "StatementList") else { return };
    let Some(&first) = tree.children(list).first() else { return };
    if !tree.text(first).contains("gas::") {
        for (rule, op) in [
            ("redeposit", "core::gas::redeposit_gas();"),
            ("withdraw", "core::gas::withdraw_gas().expect('Out of gas');"),
        ] {
            changes.push(plain(
                here,
                rule,
                vec![here.before(first, op)],
                "Check behaviour near the gas limit.",
            ));
        }
    }
}

// Specialize a bounded generator-table fold. Keep the conditional table
// access, its order, and the final counter for code following the loop.
fn xor_fold(init: &str, body: &str, indent: &str) -> Option<String> {
    let pattern = concat!(
        "while $index<$count{let $bit:u8=$index.try_into().unwrap();",
        "if(OptBitShift::shr($word,$bit.into())&1)==1{",
        "$acc=$acc^*$table.at($index);}$index+=1;}"
    );
    let vars = lanes::bindings(pattern, body.trim_end_matches(';'))?;
    let (index, word, acc, table) = (vars["index"], vars["word"], vars["acc"], vars["table"]);
    let n = vars["count"].parse::<u32>().ok()?;
    if !(2..=8).contains(&n) || init != format!("let mut {index}=0_u32;") {
        return None;
    }
    let mut code = String::new();
    for i in 0..n {
        let mask = 1 << i;
        code.push_str(&format!(
            "if ({word} & {mask}) != 0 {{ {acc} = {acc} ^ *{table}.at({i}); }}\n{indent}"
        ));
    }
    code.push_str(&format!("{index} += {n};"));
    Some(code)
}

fn xor_folds(here: &Here, changes: &mut Vec<Change>) {
    let tree = here.tree;
    for list in tree.inside(here.function.body).filter(|&n| tree.kind(n) == "StatementList") {
        for pair in tree.children(list).windows(2) {
            let (init, stmt) = (pair[0], pair[1]);
            let raw = tree.text(stmt);
            if !raw.starts_with("while") || raw.contains("//") || raw.contains("/*") {
                continue;
            }
            if let Some(code) = xor_fold(&tree.tokens(init), &tree.tokens(stmt), tree.indent(stmt))
            {
                changes.push(plain(here, "fixed-xor-mask", vec![here.edit(tree.range(stmt), code)],
                    "Requires unsigned words with logical OptBitShift::shr and ordinary bitwise operators. Check all selector bits and low gas budgets."));
            }
        }
    }
}

fn priority(c: &Change) -> u8 {
    match c.rule {
        "power-table" => 0,
        "packed-sum" => 1,
        "fixed-point-sparse" | "fixed-point" => 2,
        "limb-slices" | "limb-slices-cold" => 3,
        "rounded-divrem" | "wide-product" | "counted-loop" => 4,
        "branch-group" => 6,
        "inline" | "outline" | "withdraw" | "redeposit" => 7,
        _ => 5,
    }
}

impl Plan {
    pub fn read(root: &Path, selected: &[PathBuf]) -> Result<Self> {
        let mut paths = Vec::new();
        collect(root, &root.join("src"), &mut paths)?;
        paths.sort();
        for filter in selected {
            ensure!(
                paths.iter().any(|path| path.starts_with(filter)),
                "no Cairo sources match {}",
                filter.display()
            );
        }
        let inputs = paths.iter().map(|p| root.join(p)).collect::<Vec<_>>();
        let trees = tree::parse(&inputs)?;
        for (tree, path) in trees.iter().zip(&paths) {
            ensure!(!tree.broken, "cannot parse {}", path.display());
        }
        let library = Library::read(&trees);
        let types = Types::read(&trees);
        let kernels = Kernels::read(&trees, &library);
        let mut changes = Vec::new();
        for f in &library.functions {
            if !selected.is_empty() && !selected.iter().any(|p| paths[f.file].starts_with(p)) {
                continue;
            }
            let tree = &trees[f.file];
            if in_tests(tree, f.node) {
                continue;
            }
            let here = Here { function: f, library: &library, tree, types: &types };
            for s in kernels
                .find(&here)
                .into_iter()
                .chain(kernels.fixed_point(&here, true))
                .chain(kernels.fixed_point(&here, false))
                .chain(kernels.slices(&here, true))
                .chain(kernels.unroll(&here))
                .chain(
                    [8, 16, 32, 64, 128]
                        .into_iter()
                        .filter_map(|width| rules::felt_sum(&here, width)),
                )
                .chain(rules::products(&here))
                .chain(rules::divisions(&here))
                .chain(hashes::find(&here))
                .chain(lanes::find(&here))
            {
                // Functions in a file can share one immutable lookup and overflow path.
                if s.kind == "power-table"
                    && let Some(t) = changes.iter_mut().find(|c: &&mut Change| {
                        c.file == s.file && c.rule == s.kind && c.edits.last() == s.edits.last()
                    })
                {
                    t.edits.pop();
                    t.edits.extend(s.edits);
                    t.name.push_str(", ");
                    t.name.push_str(&s.function);
                } else if !s.edits.is_empty() {
                    changes.push(Change::from(s));
                }
            }
            let guards = rules::branches(&here)
                .into_iter()
                .filter(|s| matches!(s.rule, Rule::NotRun { whole: false, .. }))
                .flat_map(|s| s.edits)
                .collect::<Vec<_>>();
            if !guards.is_empty() {
                changes.push(plain(&here,"branch-group",guards,"Charge conditional blocks where taken. Check gas limits and inputs exercising all branches."));
            }
            xor_folds(&here, &mut changes);
            placement(&here, &mut changes);
        }
        // Keep the alternate implementations of a site together. Functions with a
        // structural candidate are good first places to explore code placement.
        let sites = changes
            .iter()
            .filter(|c| priority(c) <= 5)
            .map(|c| (c.file, c.name.clone()))
            .collect::<BTreeSet<_>>();
        changes.sort_by_key(|c| {
            (priority(c), !sites.contains(&(c.file, c.name.clone())), c.file, c.line)
        });
        Ok(Self { paths, trees, changes })
    }

    /// Export byte offsets from the official parser, never offsets inferred from a diff.
    pub fn campaign(&self) -> Value {
        let library = Library::read(&self.trees);
        let mut changes = self.catalog();
        for (i, change) in self.changes.iter().enumerate() {
            changes[i]["key"] = json!(self.key(i));
            changes[i]["parts"] = json!(
                change
                    .edits
                    .iter()
                    .map(|e| json!({
                        "file":self.paths[e.file],"span":e.range,"text":e.text
                    }))
                    .collect::<Vec<_>>()
            );
        }
        let mut functions = vec![];
        for f in &library.functions {
            let t = &self.trees[f.file];
            if in_tests(t, f.node) {
                continue;
            }
            let Some(list) = t.child(f.body, "StatementList") else { continue };
            let statements = t
                .children(list)
                .iter()
                .map(|&n| {
                    json!({
                        "span":t.range(n),"tokens":t.tokens(n),"line":t.line_of(n)
                    })
                })
                .collect::<Vec<_>>();
            let params =
                f.params.iter().map(|p| json!([p.name, p.ty, p.by_ref])).collect::<Vec<_>>();
            functions.push(json!({"file":self.paths[f.file],"function":f.name,"params":params,
                "state":f.scope.is_state("self"),"returns":f.returns,"span":t.range(f.node),
                "line":t.line_of(f.node),"statements":statements}));
        }
        let mut constants = vec![];
        for (i, t) in self.trees.iter().enumerate() {
            for n in (0..t.len()).filter(|&n| t.is(n, "ItemConstant")) {
                constants.push(json!([self.paths[i], t.tokens(n)]));
            }
        }
        json!({"changes":changes,"functions":functions,"constants":constants})
    }

    pub fn catalog(&self) -> Value {
        Value::Array(self.changes.iter().enumerate().map(|(id,c)|json!({
            "id":id,"rule":c.rule,"file":self.paths[c.file],"line":c.line,"function":c.name,
            "review":c.notes,"edits":c.edits.len()
        })).collect())
    }

    pub fn conflicts(&self, a: usize, b: usize) -> bool {
        patch::overlap(&self.changes[a].edits, &self.changes[b].edits)
    }

    pub fn render(&self, ids: &[usize]) -> Result<(String, BTreeMap<usize, String>)> {
        let edits =
            ids.iter().flat_map(|&id| self.changes[id].edits.iter().cloned()).collect::<Vec<_>>();
        let mut patch_text = String::new();
        let mut updates = BTreeMap::new();
        for (file, parts) in patch::by_file(&edits) {
            let text = &self.trees[file].text;
            let name = self.paths[file].to_str().context("expected UTF-8 paths")?;
            let mut ranges = parts.iter().map(|p| p.range).collect::<Vec<_>>();
            ranges.sort_unstable();
            ensure!(ranges.windows(2).all(|w| w[0].1 <= w[1].0), "overlapping edits in {name}");
            updates.insert(file, patch::apply(text, &parts));
            patch_text.push_str(&patch::unified(name, text, &parts));
        }
        Ok((patch_text, updates))
    }

    pub fn apply(
        &self,
        root: &Path,
        updates: &BTreeMap<usize, String>,
        previous: &mut BTreeSet<usize>,
    ) -> Result<()> {
        previous.extend(updates.keys());
        for &file in previous.iter() {
            let path = root.join(&self.paths[file]);
            let text = updates.get(&file).unwrap_or(&self.trees[file].text);
            if fs::read_to_string(&path)? != *text {
                fs::write(path, text)?;
            }
        }
        *previous = updates.keys().copied().collect();
        Ok(())
    }
}

type Heat = BTreeMap<(PathBuf, String), u64>;

/// A profile may have been made with a different Scarb profile or workload.
/// It is only a scheduling hint. All rankings come from fresh release builds.
fn read_heat(profile: &Value) -> Result<Heat> {
    ensure!(profile["format"] == "hc-gas/v1", "expected an hc gas report");
    let mut heat = Heat::new();
    for entry in profile["entries"].as_array().context("missing profile entries")? {
        for f in entry["functions"].as_array().context("missing profile functions")? {
            let Some(file) = f["file"].as_str() else {
                continue;
            };
            let Some(name) = f["function"].as_str() else {
                continue;
            };
            let gas = f["own"].as_u64().unwrap_or(0);
            let total = heat.entry((PathBuf::from(file), name.to_owned())).or_default();
            *total = total.saturating_add(gas);
        }
    }
    Ok(heat)
}

impl Plan {
    /// Keep the catalogue and recipe stable across different profile orderings.
    pub fn order(&self, profile: Option<&Value>) -> Result<Vec<usize>> {
        let mut order: Vec<_> = (0..self.changes.len()).collect();
        if let Some(p) = profile {
            let heat = read_heat(p)?;
            let cost = |c: &Change| {
                c.name
                    .split(", ")
                    .map(|name| {
                        heat.get(&(self.paths[c.file].clone(), name.to_owned()))
                            .copied()
                            .unwrap_or(0)
                    })
                    .max()
                    .unwrap_or(0)
            };
            ensure!(
                self.changes.iter().any(|c| cost(c) > 0),
                "no applicable hot functions in the profile"
            );
            order.sort_by_cached_key(|&id| {
                let c = &self.changes[id];
                let group = priority(c);
                let gas = cost(c);
                (group > 5 && gas == 0, group, std::cmp::Reverse(gas))
            });
        }
        Ok(order)
    }

    fn key(&self, id: usize) -> String {
        let c = &self.changes[id];
        let changes: Vec<_> =
            c.edits.iter().map(|e| (&self.paths[e.file], e.range, &e.text)).collect();
        hc_core::sha256_hex(json!([c.rule, changes]).to_string().as_bytes())
    }
    pub fn recipe(&self, ids: &[usize]) -> Vec<String> {
        ids.iter().map(|&i| self.key(i)).collect()
    }

    pub fn seed(&self, doc: &Value) -> Result<Vec<usize>> {
        ensure!(doc["format"] == "hc-explore/v1", "expected an hc explore selection");
        let keys = doc["recipe"].as_array().context("missing recipe")?;
        ensure!(!keys.is_empty() && keys.len() <= self.changes.len(), "invalid or empty recipe");
        let lookup = (0..self.changes.len()).map(|i| (self.key(i), i)).collect::<BTreeMap<_, _>>();
        let mut ids = vec![];
        for key in keys {
            let id = *lookup
                .get(key.as_str().context("bad recipe key")?)
                .context("seed edit is no longer available")?;
            ensure!(
                !ids.contains(&id) && !ids.iter().any(|&i| self.conflicts(i, id)),
                "overlapping seed edits"
            );
            ids.push(id);
        }
        let (patch, _) = self.render(&ids)?;
        ensure!(doc["patch_sha256"] == hc_core::sha256_hex(patch.as_bytes()), "seed patch changed");
        Ok(ids)
    }
}

#[cfg(test)]
mod tests {
    use super::super::Mutation;
    use super::*;

    fn plan() -> Plan {
        let alternative = |rule, at, name: &str| Change {
            file: 0,
            name: name.to_owned(),
            line: at,
            notes: String::new(),
            rule,
            edits: vec![Edit { file: 0, range: (at, at + 1), text: rule.into() }],
        };
        Plan {
            paths: vec!["src/lib.cairo".into()],
            trees: vec![],
            changes: vec![
                alternative("packed-sum", 4, "cold"),
                alternative("inline", 10, "cold"),
                alternative("outline", 10, "cold"),
                alternative("inline", 20, "hot"),
            ],
        }
    }

    #[test]
    fn conflict_replaces_only_the_overlapping_site() {
        let p = plan();
        let parent = vec![0, 1, 3];
        assert_eq!(p.mutate(&parent, &Mutation::Add(2)).unwrap().0, vec![0, 3, 2]);
        assert!(p.mutate(&parent, &Mutation::Add(1)).is_none());
        assert_eq!(p.mutate(&parent, &Mutation::Omit(0)).unwrap().0, vec![1, 3]);
        assert_eq!(p.mutate(&parent, &Mutation::Omit(1)).unwrap().0, vec![0, 3]);
        assert_eq!(
            p.mutate(&parent, &Mutation::Prune(BTreeSet::from([0, 3]))).unwrap(),
            (vec![1], "prune")
        );
        assert_eq!(p.mutate(&[], &Mutation::Replay(parent.clone())).unwrap().0, parent);
    }

    #[test]
    fn profile_only_changes_order_and_cannot_move_tuning_before_kernels() {
        let p = plan();
        let recipe = p.recipe(&[0, 3]);
        let profile = json!({"format":"hc-gas/v1","entries":[{"functions":[
            {"file":"src/lib.cairo","function":"hot","own":100},
            {"file":"src/lib.cairo","function":"cold","own":20}
        ]}]});
        assert_eq!(p.order(Some(&profile)).unwrap(), vec![0, 3, 1, 2]);
        assert_eq!(p.order(None).unwrap(), vec![0, 1, 2, 3]);
        assert_eq!(recipe, p.recipe(&[0, 3]));
        assert!(p.order(Some(&json!({"format":"hc-gas/v1","entries":[]}))).is_err());
        assert!(p.order(Some(&json!({}))).is_err());
    }

    #[test]
    fn reject_stale_duplicate_and_conflicting_recipes() {
        let p = plan();
        for keys in [vec![], vec!["unknown".into()], p.recipe(&[1, 1]), p.recipe(&[1, 2])] {
            assert!(p.seed(&json!({"format":"hc-explore/v1","recipe":keys})).is_err());
        }
        let mut other = plan();
        other.changes[0].edits[0].text.push(' ');
        assert_ne!(p.key(0), other.key(0));
        assert_eq!(p.key(1), other.key(1));
    }
}

#[test]
fn bounded_xor_fold_guards_and_masks() {
    let init = "let mut k=0_u32;";
    let body = "while k<5{let bit:u8=k.try_into().unwrap();if(OptBitShift::shr(bits,bit.into())&1)==1{sum=sum^*gen.at(k);}k+=1;}";
    let out = xor_fold(init, body, "    ").unwrap();
    assert!(out.contains("(bits & 16) != 0 { sum = sum ^ *gen.at(4); }"));
    assert!(out.ends_with("k += 5;"));
    assert!(xor_fold("let mut k=1_u32;", body, "").is_none());
    for bad in ["k<9", "k<len", "j<5"] {
        assert!(xor_fold(init, &body.replace("k<5", bad), "").is_none());
    }
    assert!(xor_fold(init, &body.replace("gen.at(k)", "gen.at(i)"), "").is_none());
}
