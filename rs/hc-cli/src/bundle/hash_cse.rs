//! Reuse a keyed storage address, only under explicit Sierra gas repricing.
//!
//! The first computation keeps a duplicate of the map's felt prefix alive
//! until the second hash. Carry the computed `StorageBaseAddress` in that
//! variable instead. Its only other permitted use is an early-exit drop.
//! This never reuses the contents of storage or changes a syscall. The
//! duplicate no longer consumes a Pedersen instance or address range checks.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, ensure};
use hc_sierra::{
    BranchTarget, GenericArg, Invocation, LongId, SierraProgram, Statement, TypeId, VarId,
};
use serde_json::{Value, json};

use super::improve::Keep;
use super::inline::{Costs, Index, Product, fallthrough, valid};

struct Types {
    felt: TypeId,
    contract: TypeId,
    address: TypeId,
    pedersen: TypeId,
    rc: TypeId,
}

impl Types {
    fn find(p: &SierraProgram) -> Option<Self> {
        let plain = |name: &str| {
            p.types.iter().find(|d| d.long.generic == name && d.long.args.is_empty()).map(|d| d.id)
        };
        Some(Self {
            felt: plain("felt252")?,
            contract: plain("ContractAddress")?,
            address: plain("StorageBaseAddress")?,
            pedersen: plain("Pedersen")?,
            rc: plain("RangeCheck")?,
        })
    }
}

struct Seed {
    first: usize,
    key: VarId,
    carrier: VarId,
    cursor: VarId,
    vars: BTreeSet<VarId>,
}

struct Site {
    first: usize,
    second: usize,
    drops: BTreeSet<usize>,
}

struct Matcher<'a> {
    p: &'a SierraProgram,
    index: Index<'a>,
    ty: Types,
    definitions: BTreeMap<TypeId, &'a LongId>,
    parents: Vec<Vec<usize>>,
}

fn successor(pc: usize, target: BranchTarget) -> usize {
    match target {
        BranchTarget::Fallthrough => pc + 1,
        BranchTarget::Statement(q) => q,
    }
}

impl<'a> Matcher<'a> {
    fn new(p: &'a SierraProgram, index: Index<'a>, ty: Types) -> Result<Self> {
        let definitions: BTreeMap<_, _> = p.types.iter().map(|d| (d.id, &d.long)).collect();
        ensure!(definitions.len() == p.types.len(), "duplicate Sierra type");
        // Index::new already checked all targets and function boundaries.
        let mut parents = vec![Vec::new(); p.statements.len()];
        for (pc, row) in p.statements.iter().enumerate() {
            if let Statement::Invoke(inv) = row {
                for b in &inv.branches {
                    parents[successor(pc, b.target)].push(pc);
                }
            }
        }
        Ok(Self { p, index, ty, definitions, parents })
    }

    fn inv(&self, pc: usize) -> Option<&Invocation> {
        match self.p.statements.get(pc)? {
            Statement::Invoke(inv) => Some(inv),
            Statement::Return(_) => None,
        }
    }

    fn parameter(&self, pc: usize) -> Option<TypeId> {
        match self.index.declarations[&self.inv(pc)?.libfunc].args.as_slice() {
            [GenericArg::Type(t)] => Some(*t),
            _ => None,
        }
    }

    /// Match exact argument order, generic arguments and one fallthrough.
    fn row(
        &self,
        pc: usize,
        name: &str,
        ty: Option<TypeId>,
        args: &[VarId],
        outputs: usize,
    ) -> Option<&[VarId]> {
        let inv = self.inv(pc)?;
        let decl = self.index.declarations[&inv.libfunc];
        let results = &fallthrough(inv)?.results;
        let typed = match ty {
            Some(t) => decl.args == [GenericArg::Type(t)],
            None => decl.args.is_empty(),
        };
        (decl.generic == name && typed && inv.args == args && results.len() == outputs)
            .then_some(results)
    }

    fn key(&self, pc: usize) -> Option<[VarId; 3]> {
        let x = *self.inv(pc)?.args.first()?;
        let copy = self.row(pc, "dup", Some(self.ty.contract), &[x], 2)?;
        let v = self.row(pc + 1, "contract_address_to_felt252", None, &[copy[1]], 1)?;
        (copy[0] == x).then_some([x, copy[1], v[0]])
    }

    /// Const<Struct<_, felt252>, Const<felt252, N>>. The prefix is used
    /// directly from this value, so no comparison of hash constants is needed.
    fn prefix(&self, pc: usize) -> Option<[VarId; 5]> {
        let c = self.parameter(pc)?;
        let t = self.parameter(pc + 1)?;
        let constant = self.definitions.get(&c)?;
        let wrapper = self.definitions.get(&t)?;
        let [GenericArg::Type(inner), GenericArg::Type(k)] = constant.args.as_slice() else {
            return None;
        };
        let member = self.definitions.get(k)?;
        let felt = self.ty.felt;
        if constant.generic != "Const"
            || *inner != t
            || wrapper.generic != "Struct"
            || !matches!(wrapper.args.as_slice(),
                [GenericArg::UserType(_), GenericArg::Type(v)] if *v == felt)
            || member.generic != "Const"
            || !matches!(member.args.as_slice(),
                [GenericArg::Type(v), GenericArg::Value(_)] if *v == felt)
        {
            return None;
        }
        let k = self.row(pc, "const_as_immediate", Some(c), &[], 1)?;
        let pair = self.row(pc + 1, "snapshot_take", Some(t), k, 2)?;
        self.row(pc + 2, "drop", Some(t), &[pair[0]], 0)?;
        let field = self.row(pc + 3, "struct_deconstruct", Some(t), &[pair[1]], 1)?;
        let base = self.row(pc + 4, "rename", Some(felt), field, 1)?;
        Some([k[0], pair[0], pair[1], field[0], base[0]])
    }

    fn hash(&self, pc: usize, base: VarId, key: VarId) -> Option<[VarId; 6]> {
        let p = *self.inv(pc)?.args.first()?;
        let rc = *self.inv(pc + 2)?.args.first()?;
        let felt = Some(self.ty.felt);
        let pair = self.row(pc, "pedersen", None, &[p, base, key], 2)?;
        let h = pair[1];
        let address = self.row(pc + 2, "storage_base_address_from_felt252", None, &[rc, h], 2)?;
        if self.row(pc - 1, "store_temp", felt, &[base], 1)? != [base]
            || self.row(pc + 1, "store_temp", felt, &[h], 1)? != [h]
        {
            return None;
        }
        Some([p, pair[0], h, rc, address[0], address[1]])
    }

    fn first(&self, m: usize) -> Option<Seed> {
        let start = m.checked_sub(9)?;
        let [key, alias, felt_key] = self.key(start)?;
        let [constant, value, snapshot, field, carrier] = self.prefix(m - 7)?;
        let copies = self.row(m - 2, "dup", Some(self.ty.felt), &[carrier], 2)?;
        let [pedersen, cursor, hash, rc, next_rc, address] = self.hash(m, copies[1], felt_key)?;
        let vars = [
            key, alias, felt_key, constant, value, snapshot, field, carrier, copies[1], pedersen,
            cursor, hash, rc, next_rc, address,
        ];
        let unique: BTreeSet<_> = vars.into_iter().collect();
        (copies[0] == carrier
            && unique.len() == vars.len()
            && self.index.incoming.range(start + 1..=m + 2).next().is_none())
        .then_some(Seed { first: m, key, carrier, cursor, vars: unique })
    }

    fn second(&self, start: usize, seed: &Seed) -> Option<usize> {
        let n = start + 3;
        let [key, alias, felt_key] = self.key(start)?;
        let [pedersen, cursor, hash, rc, next_rc, address] =
            self.hash(n, seed.carrier, felt_key)?;
        let new = [alias, felt_key, cursor, hash, rc, next_rc, address];
        let mut bound = seed.vars.clone();
        (key == seed.key
            && pedersen == seed.cursor
            && new.into_iter().all(|id| bound.insert(id))
            && self.index.incoming.range(start + 1..=n + 2).next().is_none())
        .then_some(n)
    }

    /// Every live path must reach the same reuse or drop the carrier.
    /// The key itself may be dropped earlier only on an exit. Once a
    /// node has been visited, forward edges guarantee no new predecessor
    /// can arrive from the active traversal. Check outside edges separately.
    fn region(&self, seed: &Seed) -> Option<(Site, BTreeSet<usize>)> {
        let start = seed.first + 3;
        let mut pending = BTreeMap::from([(start, true)]);
        let mut interior = BTreeSet::new();
        let mut active = BTreeSet::new();
        let mut drops = BTreeSet::new();
        let mut second = None;
        while let Some((pc, mut key_live)) = pending.pop_first() {
            if active.len() >= 1024 {
                return None;
            }
            active.insert(pc);
            let inv = self.inv(pc)?;
            if inv.args.contains(&seed.carrier) {
                self.row(pc, "drop", Some(self.ty.felt), &[seed.carrier], 0)?;
                drops.insert(pc);
                continue;
            }
            if inv.args.contains(&seed.key) {
                if !key_live {
                    return None;
                }
                if self.row(pc, "drop", Some(self.ty.contract), &[seed.key], 0).is_some() {
                    key_live = false;
                } else {
                    if second.is_some() {
                        return None;
                    }
                    second = Some(self.second(pc, seed)?);
                    continue;
                }
            }
            if inv.args.contains(&seed.cursor) || inv.branches.is_empty() {
                return None;
            }
            interior.insert(pc);
            for branch in &inv.branches {
                let q = successor(pc, branch.target);
                if q <= pc
                    || branch
                        .results
                        .iter()
                        .any(|&v| [seed.key, seed.cursor, seed.carrier].contains(&v))
                    || pending.insert(q, key_live).is_some_and(|prior| prior != key_live)
                {
                    return None;
                }
            }
        }

        for &pc in &active {
            if self.parents[pc]
                .iter()
                .any(|&q| !(interior.contains(&q) || (pc == start && q == start - 1)))
            {
                return None;
            }
        }
        let first = seed.first;
        let second = second?;
        active.extend(first - 9..=first + 2);
        active.extend(second - 3..=second + 2);
        Some((Site { first, second, drops }, active))
    }

    fn select(&self) -> Vec<Site> {
        let mut sites = Vec::new();
        let mut covered = BTreeSet::new();
        for (pc, row) in self.p.statements.iter().enumerate() {
            if let Statement::Invoke(inv) = row
                && self.index.declarations[&inv.libfunc].generic == "pedersen"
                && let Some(seed) = self.first(pc)
                && let Some((site, active)) = self.region(&seed)
                && covered.is_disjoint(&active)
            {
                covered.extend(active);
                sites.push(site);
            }
        }
        sites
    }
}

/// All new invocations use existing typed declarations. The two stores
/// forward the current builtin cursors into the old result IDs. Let Sierra's
/// compiler solve AP and builtin movement again for the entire function.
struct Operations<'a> {
    duplicate: &'a Value,
    discard: &'a Value,
    address: &'a Value,
    pedersen: &'a Value,
    rc: &'a Value,
}

fn single(op: &Value, arg: &Value, results: &[&Value]) -> Value {
    json!({"Invocation":{
        "libfunc_id":op,
        "args":[arg],
        "branches":[{"target":"Fallthrough","results":results}]
    }})
}

impl<'a> Operations<'a> {
    fn find(input: &'a Value, p: &SierraProgram, ty: &Types) -> Option<Self> {
        let id = |name: &str, t: TypeId| {
            let i = p
                .libfuncs
                .iter()
                .position(|d| d.long.generic == name && d.long.args == [GenericArg::Type(t)])?;
            Some(&input["libfunc_declarations"][i]["id"])
        };
        Some(Self {
            duplicate: id("dup", ty.address)?,
            discard: id("drop", ty.address)?,
            address: id("rename", ty.address)?,
            pedersen: id("store_temp", ty.pedersen)?,
            rc: id("store_temp", ty.rc)?,
        })
    }

    fn replace(&self, old: &[Value], site: &Site, edits: &mut BTreeMap<usize, Vec<Value>>) {
        let (m, n) = (site.first, site.second);
        let carrier = &old[m - 2]["Invocation"]["args"][0];
        let address = &old[m + 2]["Invocation"]["branches"][0]["results"][1];

        // Consume the original felt directly. Once its hash is converted
        // to a storage address, reuse the now free variable for a copy.
        edits.insert(m - 2, vec![]);
        let mut store = old[m - 1].clone();
        store["Invocation"]["args"][0]["id"].clone_from(&carrier["id"]);
        edits.insert(m - 1, vec![store]);
        edits.insert(
            m + 2,
            vec![old[m + 2].clone(), single(self.duplicate, address, &[address, carrier])],
        );
        for &pc in &site.drops {
            let mut drop_row = old[pc].clone();
            drop_row["Invocation"]["libfunc_id"].clone_from(self.discard);
            edits.insert(pc, vec![drop_row]);
        }

        // The old second key dup left the input ID live. Omitting that
        // dup and its conversion leaves the same input live. A join may
        // target this first row, so keep its original label.
        let hash = &old[n]["Invocation"];
        let convert = &old[n + 2]["Invocation"];
        let p = &hash["args"][0];
        let rc = &convert["args"][0];
        let p_out = &hash["branches"][0]["results"][0];
        let rc_out = &convert["branches"][0]["results"][0];
        let result = &convert["branches"][0]["results"][1];
        edits.insert(
            n - 3,
            vec![
                single(self.pedersen, p, &[p_out]),
                single(self.rc, rc, &[rc_out]),
                single(self.address, carrier, &[result]),
            ],
        );
        for pc in n - 2..=n + 2 {
            edits.insert(pc, vec![]);
        }
    }
}

fn rewrite(
    input: &Value,
    p: &SierraProgram,
    entries: &Costs,
    ops: &Operations<'_>,
    sites: &[Site],
) -> Result<Product> {
    let old = input["statements"].as_array().context("missing statements")?;
    let mut edits = BTreeMap::new();
    let mut witness = Vec::with_capacity(sites.len());
    for site in sites {
        ops.replace(old, site, &mut edits);
        witness.push(json!({"first":site.first, "second":site.second, "drops":site.drops}));
    }

    let mut image = vec![None; old.len()];
    let mut rows = Vec::with_capacity(old.len());
    for (pc, row) in old.iter().enumerate() {
        let start = rows.len();
        if let Some(replacement) = edits.remove(&pc) {
            rows.extend(replacement);
        } else {
            rows.push(row.clone());
        }
        if rows.len() > start {
            image[pc] = Some(start);
        }
    }
    ensure!(
        edits.is_empty() && rows.len() + 3 * sites.len() == old.len(),
        "overlapping storage address rewrites"
    );
    let locate = |pc: usize| image.get(pc).copied().flatten().context("missing destination");
    for (pc, row) in p.statements.iter().enumerate() {
        if let Statement::Invoke(inv) = row {
            for (i, branch) in inv.branches.iter().enumerate() {
                if let BranchTarget::Statement(q) = branch.target {
                    rows[locate(pc)?]["Invocation"]["branches"][i]["target"]["Statement"] =
                        json!(locate(q)?);
                }
            }
        }
    }

    let mut doc = input.clone();
    doc["statements"] = Value::Array(rows);
    for (i, f) in p.functions.iter().enumerate() {
        doc["funcs"][i]["entry_point"] = json!(locate(f.entry)?);
    }
    let relocated =
        entries.iter().map(|(&pc, &price)| Ok((locate(pc)?, price))).collect::<Result<Costs>>()?;
    Ok((doc, relocated, json!({"format":"hc-hash-cse/v1","sites":witness})))
}

/// Reject explicit gas observations. Decline the whole candidate if the
/// cached value cannot survive a call, AP change, or branch reconciliation.
pub(super) fn apply(input: &Value, entries: &Costs, keep: &Keep) -> Result<Product> {
    ensure!(input.get("debug_info").is_none(), "statement debug info requires relocation");
    let p = hc_sierra::parse_json(&serde_json::to_vec(input)?)?;
    let index = Index::new(&p)?;
    if let Some(types) = Types::find(&p)
        && let Some(ops) = Operations::find(input, &p, &types)
    {
        let matcher = Matcher::new(&p, index, types)?;
        let mut sites = matcher.select();
        sites.retain(|site| keep.allows(site.second));
        if !sites.is_empty() {
            let candidate = rewrite(input, &p, entries, &ops, &sites)?;
            if valid(&candidate).is_ok() {
                return Ok(candidate);
            }
        }
    }
    Ok((input.clone(), entries.clone(), json!({"format":"hc-hash-cse/v1","sites":[]})))
}
