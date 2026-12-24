//! Give every unit of gas of one call to a source line.
//!
//! The machine trace says which statements ran. A contract pays when it withdraws gas, and it
//! withdraws enough for the dearest way that can follow. So a call can pay for lines that it did
//! not run. `need` is the least gas with which a statement can go on until the next withdrawal.
//! A payment above the need of the way taken goes into a pool, together with the lines that made
//! the other way dearer. A redeposit gives gas back from the pool. What is left at the return of
//! a function was paid for lines that did not run.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use anyhow::{Result, bail, ensure};

use super::class::{Class, Role, Unsupported};
use super::foundry::Step;
use super::prices::syscall_name;
use super::source::{Chain, NOWHERE, Sources};

/// What gas is paid for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Kind {
    Computation,
    Storage,
    Events,
    Hashes,
    Syscalls,
    /// All that a called contract used.
    Calls,
    /// Lines that did not run.
    NotRun,
}

impl Kind {
    pub(super) const ALL: [Self; 7] = [
        Self::Computation,
        Self::Storage,
        Self::Events,
        Self::Hashes,
        Self::Syscalls,
        Self::Calls,
        Self::NotRun,
    ];

    pub(super) fn name(self) -> &'static str {
        match self {
            Self::Computation => "computation",
            Self::Storage => "storage",
            Self::Events => "events",
            Self::Hashes => "hashes",
            Self::Syscalls => "syscalls",
            Self::Calls => "calls",
            Self::NotRun => "not_run",
        }
    }

    pub(super) fn of(operation: &str) -> Self {
        match operation {
            "storage_read_syscall" | "storage_write_syscall" => Self::Storage,
            "emit_event_syscall" => Self::Events,
            "pedersen"
            | "hades_permutation"
            | "keccak_syscall"
            | "sha256_process_block_syscall"
            | "sha512_process_block_syscall" => Self::Hashes,
            name if name.starts_with("blake2s_") => Self::Hashes,
            name if name.ends_with("_syscall") => Self::Syscalls,
            _ => Self::Computation,
        }
    }
}

/// Gas by the chain of source lines and by kind.
pub(super) type Gas = HashMap<(Chain, Kind), i64>;

/// A system call that the trace passed, by the name of the protocol.
#[derive(Clone, Copy, Debug)]
pub(super) struct Site {
    pub(super) name: &'static str,
    pub(super) kind: Kind,
    pub(super) chain: Chain,
}

/// One call without the prices of the protocol.
#[derive(Debug, Default)]
pub(super) struct Walked {
    pub(super) gas: Gas,
    /// What the contract withdrew and did not give back, with the entry charge.
    pub(super) total: i64,
    pub(super) sites: Vec<Site>,
    /// The entry point returned a panic.
    pub(super) failed: bool,
    /// How often the code of a chain ran. Only `hc advise` asks for it.
    pub(super) runs: HashMap<Chain, u32>,
    /// Each choice between ways through the program. Only `hc advise` asks for it.
    pub(super) gaps: Vec<Gap>,
}

/// A choice that a call made, and the gas that it paid there for a dearer way.
#[derive(Clone, Debug)]
pub(super) struct Gap {
    pub(super) at: usize,
    pub(super) branch: usize,
    /// Index of the token.
    pub(super) token: usize,
    /// Gas that the call never got back.
    pub(super) burned: i64,
    /// The function gave some gas back after the choice, or withdrew less.
    pub(super) returned: bool,
    /// What makes the other way dearer, without the places of the callers.
    pub(super) lines: Rc<Lines>,
}

/// Gas on lines, with a minus sign where the way taken is dearer on that line.
pub(super) type Lines = Vec<(Chain, i64)>;
type Pool = BTreeMap<Chain, i64>;
/// The least gas, and the branch that asks for it.
type Need = (i64, Option<usize>);

/// The walker of one class. It keeps what it learns for the next call.
#[derive(Debug)]
pub(super) struct Walker {
    class: Rc<Class>,
    tokens: Vec<usize>,
    needs: Vec<Vec<Option<Need>>>,
    /// Lines on the dearest way through a function, by entry and token.
    bodies: HashMap<(usize, usize), Lines>,
    /// Lines that make another branch dearer, by statement, branch and token.
    excess: HashMap<(usize, usize, usize), Rc<Lines>>,
}

struct Frame {
    back: usize,
    base: Chain,
    pools: Vec<Pool>,
    gaps: Vec<Vec<Gap>>,
}

/// A redeposit takes the same share from each gap as from each line.
fn scale(gaps: &mut [Gap], pool: i64, returned: i64) {
    for gap in gaps {
        gap.returned = true;
        if pool > 0 {
            gap.burned -= gap.burned * returned / pool;
        }
    }
}

impl Walker {
    pub(super) fn new(class: Rc<Class>) -> Self {
        let tokens = class.used_tokens();
        let needs = vec![vec![None; class.statements.len()]; tokens.len()];
        Self { class, tokens, needs, bodies: HashMap::new(), excess: HashMap::new() }
    }

    fn known(&self, statement: usize, t: usize) -> Result<i64> {
        self.needs[t][statement]
            .map(|need| need.0)
            .ok_or_else(|| anyhow::anyhow!("statement {statement} has no gas need"))
    }

    /// Compute the need of a statement and of all that can follow it. Programs are too long for
    /// recursion.
    fn need(&mut self, statement: usize, t: usize) -> Result<Need> {
        let mut todo = vec![(statement, false)];
        while let Some((at, ready)) = todo.pop() {
            if self.needs[t][at].is_some() {
                continue;
            }
            let row = &self.class.statements[at];
            let callee = if let Role::Call(entry) = row.role { Some(entry) } else { None };
            let after = self.class.open(at).map(|branch| row.targets[branch]).chain(callee);
            let missing: Vec<usize> = after.filter(|&next| self.needs[t][next].is_none()).collect();
            if !missing.is_empty() {
                // A second visit finds all needs, unless the program can loop without paying.
                ensure!(!ready, "statement {at} is in a loop that withdraws no gas");
                todo.push((at, true));
                todo.extend(missing.into_iter().map(|next| (next, false)));
                continue;
            }
            let mut best: Need = (0, None);
            for branch in self.class.open(at) {
                let inner = callee.map_or(Ok(0), |entry| self.known(entry, t))?;
                let own = self.class.cost(at, branch, self.tokens[t]);
                let gas = own + self.known(row.targets[branch], t)? + inner;
                if best.1.is_none() || gas > best.0 {
                    best = (gas, Some(branch));
                }
            }
            self.needs[t][at] = Some(best);
        }
        self.needs[t][statement].ok_or_else(|| anyhow::anyhow!("no gas need"))
    }

    /// Statements on the dearest way, with the branch that each one takes.
    fn dearest(&mut self, from: usize, t: usize) -> Result<Vec<(usize, usize)>> {
        let mut way = Vec::new();
        let mut at = from;
        while let (_, Some(branch)) = self.need(at, t)? {
            way.push((at, branch));
            at = self.class.statements[at].targets[branch];
        }
        Ok(way)
    }

    fn collect(
        &mut self,
        way: &[(usize, usize)],
        t: usize,
        sign: i64,
        out: &mut Pool,
        sources: &mut Sources,
    ) -> Result<()> {
        let class = Rc::clone(&self.class);
        for &(at, branch) in way {
            let row = &class.statements[at];
            let own = self.class.cost(at, branch, self.tokens[t]);
            if own != 0 {
                *out.entry(row.chain).or_default() += sign * own;
            }
            if let Role::Call(entry) = row.role {
                for (chain, gas) in self.body(entry, t, sources)? {
                    *out.entry(sources.join(row.chain, chain)).or_default() += sign * gas;
                }
            }
        }
        Ok(())
    }

    fn body(&mut self, entry: usize, t: usize, sources: &mut Sources) -> Result<Lines> {
        if let Some(lines) = self.bodies.get(&(entry, t)) {
            return Ok(lines.clone());
        }
        let way = self.dearest(entry, t)?;
        let mut pool = Pool::new();
        self.collect(&way, t, 1, &mut pool, sources)?;
        let lines: Lines = pool.into_iter().filter(|&(_, gas)| gas != 0).collect();
        self.bodies.insert((entry, t), lines.clone());
        Ok(lines)
    }

    /// Why the need before a statement is higher than the way through `branch` asks for.
    fn dearer(
        &mut self,
        at: usize,
        branch: usize,
        t: usize,
        sources: &mut Sources,
    ) -> Result<Rc<Lines>> {
        if let Some(lines) = self.excess.get(&(at, branch, t)) {
            return Ok(Rc::clone(lines));
        }
        let class = Rc::clone(&self.class);
        let targets = &class.statements[at].targets;
        let best = self.need(at, t)?.1.unwrap_or(branch);
        let mut taken = vec![(at, branch)];
        taken.extend(self.dearest(targets[branch], t)?);
        let mut dear = vec![(at, best)];
        dear.extend(self.dearest(targets[best], t)?);
        // After a common statement both ways are the same.
        let seen: HashMap<usize, usize> =
            taken.iter().enumerate().skip(1).map(|(i, &(at, _))| (at, i)).collect();
        if let Some((i, j)) =
            dear.iter().enumerate().skip(1).find_map(|(i, (at, _))| seen.get(at).map(|&j| (i, j)))
        {
            dear.truncate(i);
            taken.truncate(j);
        }
        let mut pool = Pool::new();
        self.collect(&dear, t, 1, &mut pool, sources)?;
        self.collect(&taken, t, -1, &mut pool, sources)?;
        let lines: Rc<Lines> = Rc::new(pool.into_iter().filter(|&(_, gas)| gas != 0).collect());
        self.excess.insert((at, branch, t), Rc::clone(&lines));
        Ok(lines)
    }

    /// What the charge of the entry point pays above its need, by token.
    fn prepaid(&mut self, entry: usize) -> Result<Vec<Pool>> {
        let mut pools = vec![Pool::new(); self.tokens.len()];
        for (t, pool) in pools.iter_mut().enumerate() {
            let paid = if self.tokens[t] == 0 { self.class.entry_gas } else { 0 };
            let spare = paid - self.need(entry, t)?.0;
            ensure!(spare >= 0, "the entry charge does not cover the entry point");
            if spare > 0 {
                pool.insert(NOWHERE, spare);
            }
        }
        Ok(pools)
    }

    /// Follow the trace of a call from the entry point.
    pub(super) fn walk(
        &mut self,
        entry: usize,
        trace: &[Step],
        sources: &mut Sources,
    ) -> Result<Walked> {
        let class = Rc::clone(&self.class);
        let mut out = Walked { total: class.entry_gas, ..Walked::default() };
        let mut steps = Steps { trace, at: 0, code_end: class.code_end };
        let mut visits: HashMap<(usize, Chain), u32> = HashMap::new();
        let mut frames: Vec<Frame> = Vec::new();
        let mut base = NOWHERE;
        let mut pools = self.prepaid(entry)?;
        let mut gaps: Vec<Vec<Gap>> = vec![Vec::new(); self.tokens.len()];
        let mut at = entry;
        loop {
            let row = &class.statements[at];
            let refund = class.refund(at);
            let passed = steps.pass(row.pc, class.end(at), refund.map(|(pc, _)| pc));
            if row.role == Role::Return {
                self.burn(&pools, &mut out.gas);
                self.close(&mut gaps, &mut out.gaps);
                let Some(frame) = frames.pop() else { break };
                (at, base, pools, gaps) = (frame.back, frame.base, frame.pools, frame.gaps);
                continue;
            }
            // The last result is the one that the entry point returns.
            out.failed = class.panics(at).unwrap_or(out.failed);
            let operation = class.operation(at);
            let branch = steps.branch(&class, at)?;
            let chain = sources.join(base, row.chain);
            let kind = Kind::of(operation);
            if sources.exact {
                *visits.entry((at, chain)).or_default() += 1;
            }
            for (t, pool) in pools.iter_mut().enumerate() {
                let token = self.tokens[t];
                let own = class.cost(at, branch, token);
                if own != 0 {
                    *out.gas.entry((chain, kind)).or_default() += own * class.prices[token];
                }
                let amount = class.amount(at, token);
                let way = own + self.need(row.targets[branch], t)?.0;
                match row.role {
                    Role::Withdraw if branch == 0 => {
                        out.total += amount * class.prices[token];
                        let spare = self.need(at, t)?.0 + amount - way;
                        if spare > 0 {
                            *pool.entry(chain).or_default() += spare;
                        } else {
                            scale(&mut gaps[t], pool.values().sum(), -spare);
                            shrink(pool, -spare, operation)?;
                        }
                    }
                    Role::Redeposit => {
                        out.total -= amount * class.prices[token];
                        scale(&mut gaps[t], pool.values().sum(), amount);
                        shrink(pool, amount, operation)?;
                    }
                    Role::Plain if row.targets.len() > 1 => {
                        let burned = self.need(at, t)?.0 - way;
                        let lines = match burned {
                            0 => Rc::default(),
                            _ => self.dearer(at, branch, t, sources)?,
                        };
                        for &(line, gas) in lines.iter() {
                            *pool.entry(sources.join(base, line)).or_default() += gas;
                        }
                        if sources.exact {
                            gaps[t].push(Gap { at, branch, token, burned, returned: false, lines });
                        }
                    }
                    _ => {}
                }
            }
            if let Some((_, gas)) = refund.filter(|_| passed > 0) {
                // Nothing pays in advance for this gas, so it is no part of a pool.
                *out.gas.entry((chain, kind)).or_default() -= passed * gas;
                out.total -= passed * gas;
            }
            if operation.ends_with("_syscall") {
                let Some(name) = syscall_name(operation) else {
                    return Err(Unsupported(format!("operation {operation} is not known")).into());
                };
                out.sites.push(Site { name, kind, chain });
            }
            if let Role::Call(callee) = row.role {
                let fresh = vec![Pool::new(); self.tokens.len()];
                let pools = std::mem::replace(&mut pools, fresh);
                let gaps = std::mem::replace(&mut gaps, vec![Vec::new(); self.tokens.len()]);
                frames.push(Frame { back: row.targets[branch], base, pools, gaps });
                (at, base) = (callee, chain);
            } else {
                at = row.targets[branch];
            }
        }
        for ((_, chain), count) in visits {
            let runs = out.runs.entry(chain).or_default();
            *runs = count.max(*runs);
        }
        ensure!(steps.done(), "the trace goes on after the entry point returned");
        out.gas.retain(|_, gas| *gas != 0);
        let sum: i64 = out.gas.values().sum();
        ensure!(sum == out.total, "the lines add up to {sum} gas, and the call paid {}", out.total);
        Ok(out)
    }

    /// Keep the gaps of a function that returned, in gas.
    fn close(&self, gaps: &mut [Vec<Gap>], out: &mut Vec<Gap>) {
        for (gaps, &token) in gaps.iter_mut().zip(&self.tokens) {
            let price = self.class.prices[token];
            for mut gap in gaps.drain(..) {
                gap.burned *= price;
                out.push(gap);
            }
        }
    }

    fn burn(&self, pools: &[Pool], out: &mut Gas) {
        for (pool, &token) in pools.iter().zip(&self.tokens) {
            for (&chain, &gas) in pool {
                *out.entry((chain, Kind::NotRun)).or_default() += gas * self.class.prices[token];
            }
        }
    }
}

/// Take `gas` out of the pool, from each line in proportion. The rounding is the same each time.
fn shrink(pool: &mut Pool, gas: i64, operation: &str) -> Result<()> {
    if gas == 0 {
        return Ok(());
    }
    let sum: i64 = pool.values().sum();
    ensure!(gas > 0 && gas <= sum, "operation {operation} gives back {gas} gas of {sum}");
    let left = i128::from(sum - gas);
    let mut rest = sum - gas;
    for part in pool.values_mut() {
        let scaled = (i128::from(*part) * left).div_euclid(i128::from(sum));
        *part = i64::try_from(scaled)?;
        rest -= *part;
    }
    // Each division dropped less than one unit.
    for part in pool.values_mut() {
        if rest == 0 {
            break;
        }
        *part += 1;
        rest -= 1;
    }
    pool.retain(|_, part| *part != 0);
    Ok(())
}

struct Steps<'a> {
    trace: &'a [Step],
    at: usize,
    code_end: usize,
}

/// Nothing can run this branch: it matches a value of an enum without variants. Such a branch has
/// no code, so the next branch starts at the same place.
fn impossible(class: &Class, mut at: usize) -> bool {
    let start = class.statements[at].pc;
    while let &[next] = class.statements[at].targets.as_slice() {
        if class.statements[next].pc != start || next <= at {
            return false;
        }
        at = next;
    }
    class.statements[at].targets.is_empty() && class.statements[at].role != Role::Return
}

impl Steps<'_> {
    /// Foundry counts offsets from 1.
    fn pc(&self) -> Option<usize> {
        self.trace.get(self.at).map(|step| step.pc.wrapping_sub(1))
    }

    /// Skip the steps of one statement, and steps outside of the code. Count those at `watched`.
    fn pass(&mut self, start: usize, end: usize, watched: Option<usize>) -> i64 {
        let mut count = 0;
        while let Some(pc) =
            self.pc().filter(|pc| (start..end).contains(pc) || *pc >= self.code_end)
        {
            count += i64::from(watched == Some(pc));
            self.at += 1;
        }
        count
    }

    fn done(&self) -> bool {
        self.at == self.trace.len()
    }

    /// The branch whose code runs next.
    fn branch(&self, class: &Class, statement: usize) -> Result<usize> {
        let targets = &class.statements[statement].targets;
        if targets.len() == 1 {
            return Ok(0);
        }
        let next = self.pc();
        let mut found = (0..targets.len()).filter(|&b| {
            Some(class.statements[targets[b]].pc) == next && !impossible(class, targets[b])
        });
        match (found.next(), found.next()) {
            (Some(branch), None) => Ok(branch),
            _ => bail!(
                "the trace does not follow the class at operation {}. Run the tests again",
                class.operation(statement)
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::class::tests::two_branches;
    use super::*;

    fn steps(pcs: &[usize]) -> Vec<Step> {
        pcs.iter().map(|pc| Step { pc: pc + 1 }).collect()
    }

    #[test]
    fn a_cheap_branch_pays_for_the_dear_one() -> Result<()> {
        let class = Rc::new(two_branches()?);
        let mut sources = Sources::new("/w".into());
        for line in 1..8 {
            let file = sources.file("/w/a.cairo").expect("a file");
            let span = super::super::source::Span::default();
            sources.intern(vec![super::super::source::Place { file, line, span }]);
        }
        let mut walker = Walker::new(class);
        let cheap = walker.walk(0, &steps(&[0, 2, 4, 6, 8]), &mut sources)?;
        // 10000 at the entry, 900 and one Pedersen hash withdrawn.
        assert_eq!(cheap.total, 10_000 + 900 + 4050);
        let of = |walked: &Walked, line, kind| {
            walked.gas.get(&(Chain(line), kind)).copied().unwrap_or(0)
        };
        assert_eq!(of(&cheap, 3, Kind::Computation), 100);
        // The dear line is 600 gas and one hash above the cheap one.
        assert_eq!(of(&cheap, 5, Kind::NotRun), 700 + 4050);
        assert_eq!(of(&cheap, 3, Kind::NotRun), -100);
        let dear = walker.walk(0, &steps(&[0, 2, 4, 9, 12]), &mut sources)?;
        assert_eq!(dear.total, cheap.total);
        assert_eq!((cheap.failed, dear.failed), (false, true));
        assert_eq!(of(&dear, 5, Kind::Computation), 700 + 4050);
        assert_eq!(of(&dear, 5, Kind::NotRun), 0);
        // The dear operation gives 40 gas back each time it passes offset 10.
        let back = walker.walk(0, &steps(&[0, 2, 4, 9, 10, 9, 10, 12]), &mut sources)?;
        assert_eq!(back.total, dear.total - 80);
        assert_eq!(of(&back, 5, Kind::Computation), 700 + 4050 - 80);
        Ok(())
    }

    #[test]
    fn a_foreign_trace_is_an_error() -> Result<()> {
        let class = Rc::new(two_branches()?);
        let mut sources = Sources::new("/w".into());
        let mut walker = Walker::new(class);
        for pcs in [&[0, 2, 5][..], &[0, 2, 4, 6, 8, 3], &[]] {
            assert!(walker.walk(0, &steps(pcs), &mut sources).is_err());
        }
        Ok(())
    }

    #[test]
    fn a_match_without_variants_is_not_a_way() -> Result<()> {
        let mut class = two_branches()?;
        assert!(!impossible(&class, 2));
        (class.statements[3].pc, class.statements[3].role) = (6, Role::Plain);
        assert!(impossible(&class, 2));
        Ok(())
    }

    #[test]
    fn a_smaller_pool_keeps_its_sum() -> Result<()> {
        let mut pool = Pool::from([(Chain(1), 7), (Chain(2), -2), (Chain(3), 5)]);
        shrink(&mut pool, 3, "x")?;
        assert_eq!(pool.values().sum::<i64>(), 7);
        assert!(shrink(&mut pool, 8, "x").is_err());
        Ok(())
    }
}
