//! The one search of the engine. A rule offers sites, each with one or more variants, and the
//! search keeps those that an acceptance test allows. It starts from the original program, which
//! stays the result if nothing is accepted. It counts candidates and never looks at a clock, so
//! equal inputs give equal results on any machine. Nothing here is trusted: acceptance comes from
//! `hc-check`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Display;

use anyhow::Result;

/// The variant that was chosen for each site.
pub(super) type Choice<K> = BTreeMap<K, usize>;

/// A place where a rule applies. Variants are numbered from the best one.
#[derive(Clone)]
pub(super) struct Site<K> {
    pub(super) key: K,
    pub(super) variants: usize,
}

/// Sites to try, in groups that are checked together.
pub(super) struct Open<K> {
    pub(super) groups: Vec<Vec<Site<K>>>,
    /// Sites that are not worth their code by themselves. They stay only where the program is
    /// refused without them.
    pub(super) spare: BTreeSet<K>,
}

impl<K: Ord> Open<K> {
    /// Sites with one variant each, checked together first.
    pub(super) fn together(keys: Vec<K>) -> Self {
        let all = keys.into_iter().map(|key| Site { key, variants: 1 }).collect();
        Self { groups: vec![all], spare: BTreeSet::new() }
    }
}

/// How far to search. Each bound counts candidates.
#[derive(Clone, Copy, Debug)]
pub(super) struct Limits {
    pub(super) checks: usize,
    pub(super) refused: usize,
    /// How many times to ask for new sites after some were accepted.
    pub(super) rounds: usize,
    /// How many times to try leaving spare sites out.
    pub(super) trims: usize,
}

impl Limits {
    pub(super) const ONCE: Self =
        Self { checks: usize::MAX, refused: usize::MAX, rounds: 1, trims: 0 };
}

/// What a rule can do to one program.
pub(super) trait Space {
    type Key: Ord + Clone + Display;
    type Made;

    /// The sites that are open after those in `kept`.
    fn open(&mut self, kept: &Choice<Self::Key>) -> Result<Open<Self::Key>>;

    /// The program with these sites rewritten, or the reason why the rule declines them.
    fn make(&mut self, choice: &Choice<Self::Key>) -> Result<Result<Self::Made, String>>;

    /// The reason for a refusal, or nothing. A broken checker is an error.
    fn refuses(&mut self, made: &Self::Made) -> Result<Option<String>>;

    /// Tells equal candidates apart from new ones.
    fn digest(&self, _: &Self::Made) -> Option<String> {
        None
    }

    /// Report a site that is lost.
    fn lost(&self, site: &Self::Key, why: &str);

    /// Report that the search stopped early.
    fn stopped(&self, left: usize, checks: usize);
}

/// The accepted sites, or nothing if the original program stays.
pub(super) fn run<S: Space>(space: &mut S, limits: Limits) -> Result<Choice<S::Key>> {
    let mut kept = Choice::new();
    let mut minor = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let (mut checks, mut refused) = (0, 0);
    'rounds: for _ in 0..limits.rounds {
        let before = kept.len();
        let open = space.open(&kept)?;
        minor.extend(open.spare);
        let mut todo: Vec<Vec<(Site<S::Key>, usize)>> =
            open.groups.into_iter().map(|g| g.into_iter().map(|s| (s, 0)).collect()).collect();
        todo.reverse();
        while let Some(mut group) = todo.pop() {
            if group.is_empty() {
                continue;
            }
            if checks == limits.checks || refused == limits.refused {
                let left = group.len() + todo.iter().map(Vec::len).sum::<usize>();
                space.stopped(left, checks);
                break 'rounds;
            }
            let mut wanted = kept.clone();
            wanted.extend(group.iter().map(|(site, variant)| (site.key.clone(), *variant)));
            let reason = match space.make(&wanted)? {
                Err(why) => Some(why),
                Ok(made) if space.digest(&made).is_some_and(|d| !seen.insert(d)) => None,
                Ok(made) => {
                    checks += 1;
                    match space.refuses(&made)? {
                        None => {
                            kept = wanted;
                            continue;
                        }
                        why => why,
                    }
                }
            };
            if let [(site, variant)] = group.as_mut_slice() {
                // A candidate that was seen before was also decided before.
                refused += usize::from(reason.is_some());
                *variant += 1;
                if *variant < site.variants {
                    todo.push(group);
                } else {
                    space.lost(&site.key, reason.as_deref().unwrap_or("nothing new"));
                }
            } else {
                let right = group.split_off(group.len() / 2);
                todo.push(right);
                todo.push(group);
            }
        }
        if kept.len() == before {
            break;
        }
    }
    trim(space, kept, &minor, limits.trims)
}

/// Leave out the spare sites that the others do not need, by halving.
fn trim<S: Space>(
    space: &mut S,
    mut kept: Choice<S::Key>,
    minor: &BTreeSet<S::Key>,
    trims: usize,
) -> Result<Choice<S::Key>> {
    let extra: Vec<_> = kept.keys().filter(|k| minor.contains(k)).cloned().collect();
    if extra.is_empty() {
        return Ok(kept);
    }
    if extra.len() == kept.len() {
        return Ok(Choice::new());
    }
    let mut open = vec![extra];
    for _ in 0..trims {
        let Some(mut group) = open.pop() else { break };
        let mut wanted = kept.clone();
        wanted.retain(|k, _| !group.contains(k));
        let accepted = match space.make(&wanted)? {
            Ok(made) => space.refuses(&made)?.is_none(),
            Err(_) => false,
        };
        if accepted {
            kept = wanted;
        } else if group.len() > 1 {
            let right = group.split_off(group.len() / 2);
            open.insert(0, group);
            open.insert(0, right);
        }
    }
    Ok(kept)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Sites `0..n`. A candidate is refused if it has a site from `bad` at a variant below the
    /// one that `bad` asks for, or if it declines a pair.
    struct Toy {
        sites: Vec<Site<usize>>,
        bad: BTreeMap<usize, usize>,
        pair: Option<(usize, usize)>,
        spare: BTreeSet<usize>,
        made: usize,
        repeat: bool,
    }

    impl Toy {
        fn new(n: usize, variants: usize) -> Self {
            let sites = (0..n).map(|key| Site { key, variants }).collect();
            Self {
                sites,
                bad: BTreeMap::new(),
                pair: None,
                spare: BTreeSet::new(),
                made: 0,
                repeat: false,
            }
        }
    }

    impl Space for Toy {
        type Key = usize;
        type Made = Choice<usize>;

        fn open(&mut self, kept: &Choice<usize>) -> Result<Open<usize>> {
            let next: Vec<_> =
                self.sites.iter().filter(|s| !kept.contains_key(&s.key)).cloned().collect();
            let groups =
                if self.repeat { next.first().cloned().map(|s| vec![s]) } else { Some(next) };
            Ok(Open { groups: groups.into_iter().collect(), spare: self.spare.clone() })
        }

        fn make(&mut self, choice: &Choice<usize>) -> Result<Result<Choice<usize>, String>> {
            self.made += 1;
            Ok(match self.pair {
                Some((a, b)) if choice.contains_key(&a) && choice.contains_key(&b) => {
                    Err("declined".into())
                }
                _ => Ok(choice.clone()),
            })
        }

        fn refuses(&mut self, made: &Choice<usize>) -> Result<Option<String>> {
            let wrong = made.iter().any(|(k, v)| self.bad.get(k).is_some_and(|least| v < least));
            Ok(wrong.then(|| "refused".into()))
        }

        fn lost(&self, _: &usize, _: &str) {}
        fn stopped(&self, _: usize, _: usize) {}
    }

    const MANY: Limits = Limits { rounds: 100, trims: 48, ..Limits::ONCE };

    #[test]
    fn all_sites_at_once() {
        let mut toy = Toy::new(9, 1);
        assert_eq!(run(&mut toy, Limits::ONCE).unwrap().len(), 9);
        assert_eq!(toy.made, 1);
    }

    #[test]
    fn a_refused_site_goes_and_the_others_stay() {
        let mut toy = Toy::new(9, 2);
        toy.bad = BTreeMap::from([(4, 9)]);
        let kept = run(&mut toy, Limits::ONCE).unwrap();
        assert_eq!(kept.keys().copied().collect::<Vec<_>>(), [0, 1, 2, 3, 5, 6, 7, 8]);
        assert!(kept.values().all(|v| *v == 0));
    }

    #[test]
    fn a_weaker_variant_replaces_a_refused_one() {
        let mut toy = Toy::new(3, 4);
        toy.bad = BTreeMap::from([(1, 2)]);
        assert_eq!(run(&mut toy, Limits::ONCE).unwrap(), BTreeMap::from([(0, 0), (1, 2), (2, 0)]));
    }

    #[test]
    fn a_checker_that_refuses_everything_keeps_the_original() {
        let mut toy = Toy::new(5, 2);
        toy.bad = (0..5).map(|k| (k, 9)).collect();
        assert!(run(&mut toy, MANY).unwrap().is_empty());
    }

    #[test]
    fn sites_that_exclude_each_other() {
        let mut toy = Toy::new(4, 1);
        toy.pair = Some((1, 2));
        assert_eq!(run(&mut toy, Limits::ONCE).unwrap().len(), 3);
    }

    #[test]
    fn limits_count_candidates() {
        let mut toy = Toy::new(8, 1);
        toy.bad = (0..8).map(|k| (k, 9)).collect();
        assert!(run(&mut toy, Limits { checks: 3, ..Limits::ONCE }).unwrap().is_empty());
        assert_eq!(toy.made, 3);
        let mut toy = Toy::new(8, 1);
        toy.repeat = true;
        assert_eq!(run(&mut toy, Limits { rounds: 5, ..Limits::ONCE }).unwrap().len(), 5);
    }

    #[test]
    fn spare_sites_go_unless_needed() {
        let mut toy = Toy::new(4, 1);
        toy.spare = BTreeSet::from([2, 3]);
        assert_eq!(run(&mut toy, MANY).unwrap().keys().copied().collect::<Vec<_>>(), [0, 1]);
        let mut toy = Toy::new(4, 1);
        toy.spare = (0..4).collect();
        assert!(run(&mut toy, MANY).unwrap().is_empty());
    }
}
