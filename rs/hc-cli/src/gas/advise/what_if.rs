//! What a call would pay if a block withdrew its own gas.
//!
//! A withdrawal pays for the dearest way to the next withdrawals. This computes that need again
//! with a new withdrawal at the start of some blocks, for each choice that a measured call made.

use std::collections::HashMap;

use crate::gas::class::{Class, Role};

/// The gas that a call must have before each statement of a class, for one token.
pub(super) struct Needs<'a> {
    class: &'a Class,
    token: usize,
    /// Statements of the blocks that withdraw their own gas.
    inside: &'a [bool],
    known: Vec<Option<i64>>,
    /// Whether every way from a statement comes to such a block in the same function.
    covered: HashMap<usize, bool>,
}

impl<'a> Needs<'a> {
    pub(super) fn new(class: &'a Class, token: usize, inside: &'a [bool]) -> Self {
        Self {
            class,
            token,
            inside,
            known: vec![None; class.statements.len()],
            covered: HashMap::new(),
        }
    }

    /// The program enters a block here, so the withdrawal of the block pays for the rest.
    fn enters(&self, from: usize, to: usize) -> bool {
        self.inside[to] && !self.inside[from]
    }

    fn next(&self, from: usize, to: usize) -> Option<i64> {
        if self.enters(from, to) { Some(0) } else { self.known[to] }
    }

    /// `None` if the program can loop without a withdrawal, which the compiler excludes.
    fn need(&mut self, statement: usize) -> Option<i64> {
        let mut todo = vec![(statement, false)];
        while let Some((at, ready)) = todo.pop() {
            if self.known[at].is_some() {
                continue;
            }
            let row = &self.class.statements[at];
            let callee = if let Role::Call(entry) = row.role { Some(entry) } else { None };
            let after = self.class.open(at).map(|branch| row.targets[branch]).chain(callee);
            let missing: Vec<usize> = after.filter(|&next| self.next(at, next).is_none()).collect();
            if !missing.is_empty() {
                if ready {
                    return None;
                }
                todo.push((at, true));
                todo.extend(missing.into_iter().map(|next| (next, false)));
                continue;
            }
            let inner = callee.map_or(Some(0), |entry| self.next(at, entry))?;
            let ways = self.class.open(at).map(|branch| {
                Some(self.class.cost(at, branch, self.token) + self.next(at, row.targets[branch])?)
            });
            let most = ways.collect::<Option<Vec<i64>>>()?.into_iter().max().unwrap_or(0);
            self.known[at] = Some(most + inner);
        }
        self.known[statement]
    }

    /// Every way from here comes to the start of a block before the function returns.
    fn withdraws(&mut self, statement: usize) -> bool {
        let mut todo = vec![(statement, false)];
        while let Some((at, ready)) = todo.pop() {
            if self.covered.contains_key(&at) {
                continue;
            }
            let targets = &self.class.statements[at].targets;
            let next: Vec<usize> =
                targets.iter().copied().filter(|&to| !self.enters(at, to)).collect();
            let missing = next.iter().filter(|to| !self.covered.contains_key(to));
            let missing: Vec<usize> = missing.copied().collect();
            if ready || missing.is_empty() {
                // A loop that comes to no block counts as a way that has none.
                let all = next.iter().all(|to| self.covered.get(to) == Some(&true));
                self.covered.insert(at, all && !targets.is_empty());
                continue;
            }
            todo.push((at, true));
            todo.extend(missing.into_iter().map(|to| (to, false)));
        }
        self.covered[&statement]
    }

    /// How much more the dearest way costs than `branch`. `plain` has no blocks.
    pub(super) fn gap(&mut self, plain: &mut Self, at: usize, branch: usize) -> Option<i64> {
        let target = self.class.statements[at].targets[branch];
        let left = self.need(at)? - self.class.cost(at, branch, self.token);
        // Gas that is left over is still there when the block withdraws, so it takes less.
        if self.enters(at, target) || self.withdraws(target) {
            return Some((left - plain.need(target)?).max(0));
        }
        Some(left - self.need(target)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gas::class::tests::two_branches;

    #[test]
    fn a_block_that_withdraws_is_not_paid_before() -> anyhow::Result<()> {
        let class = two_branches()?;
        let none = vec![false; class.statements.len()];
        let gaps = |mark: &[bool]| {
            let (mut needs, mut plain) =
                (Needs::new(&class, 0, mark), Needs::new(&class, 0, &none));
            [0, 1].map(|branch| needs.gap(&mut plain, 1, branch))
        };
        let mut mark = none.clone();
        // Statement 2 is cheap and statement 4 is dear.
        assert_eq!(gaps(&mark), [Some(600), Some(0)]);
        mark[4] = true;
        assert_eq!(gaps(&mark), [Some(0), Some(0)]);
        mark[4] = false;
        mark[2] = true;
        // The dear way stays, so nothing is saved.
        assert_eq!(gaps(&mark), [Some(600), Some(0)]);
        Ok(())
    }
}
