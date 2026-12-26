//! `fit` against a small model of storage: write each value of the old type, read it with the new one, and compare.
//!
//! The model writes and reads as the core library does. An answer `same` or `compatible` has to hold for all values
//! that it tries, also on top of an older value and in cells that nobody has written. For nearly every `changed` there
//! has to be a value that shows it.

use std::collections::BTreeMap;

use num_bigint::BigInt;

use super::fit::{Fit, stored};
use super::layout::{Kind, Layout, Member, Number, Variant};

struct Dice(u64);

impl Dice {
    fn roll(&mut self, sides: usize) -> usize {
        self.0 =
            self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((self.0 >> 33) % sides as u64).expect("a small number")
    }
}

type Cells = BTreeMap<u32, BigInt>;

/// A part of a value with its name, with and without the names of members that are alone, and what it says.
#[derive(Clone, Debug)]
struct Fact {
    full: String,
    short: String,
    says: String,
}

fn of(kind: Kind) -> Layout {
    Layout { ty: String::new(), spare: vec![], kind }
}

fn number(low: i64, high: i64) -> Layout {
    let family = "integer".into();
    of(Kind::Value(Number { family, low: low.to_string(), high: high.to_string() }))
}

fn leaf(dice: &mut Dice) -> Layout {
    let families = ["felt", "integer", "bool"];
    match dice.roll(9) {
        0..=3 => number(0, [1, 3, 255][dice.roll(3)]),
        4 => number(-3, 3),
        5 => of(Kind::U256),
        6 => of(Kind::NonZero { of: Box::new(number(0, 3)) }),
        7 => of(Kind::Value(Number {
            family: families[2].into(),
            low: "0".into(),
            high: "1".into(),
        })),
        _ => of(Kind::Value(Number {
            family: families[0].into(),
            low: String::new(),
            high: String::new(),
        })),
    }
}

/// Variants with the numbers that the derived code gives them.
fn numbered(mut variants: Vec<Variant>, default: Option<usize>) -> Kind {
    for (at, variant) in variants.iter_mut().enumerate() {
        let place = u32::try_from(at).expect("few variants");
        variant.number = match default {
            Some(default) if at == default => 0,
            Some(default) if at > default => place,
            _ => place + 1,
        };
    }
    Kind::Enum { variants }
}

fn random(dice: &mut Dice, depth: usize) -> Layout {
    if depth == 0 || dice.roll(3) == 0 {
        return leaf(dice);
    }
    let count = 1 + dice.roll(3);
    if dice.roll(2) == 0 {
        let named = dice.roll(4) != 0;
        let name = |at: usize| if named { ["a", "b", "c"][at].to_owned() } else { at.to_string() };
        let member = |at| Member { name: name(at), layout: random(dice, depth - 1) };
        return of(Kind::Struct { named, members: (0..count).map(member).collect() });
    }
    let variants = (0..count)
        .map(|at| {
            let layout = if dice.roll(2) == 0 { unit() } else { random(dice, depth - 1) };
            Variant { name: ["A", "B", "C"][at].into(), number: 0, layout }
        })
        .collect();
    let default = Some(dice.roll(count)).filter(|_| dice.roll(2) == 0);
    of(numbered(variants, default))
}

fn unit() -> Layout {
    of(Kind::Struct { named: false, members: vec![] })
}

/// The next version: one small edit somewhere in the type.
fn edited(dice: &mut Dice, old: &Layout) -> Layout {
    let mut new = old.clone();
    match &mut new.kind {
        Kind::Struct { named, members } if !members.is_empty() => {
            match dice.roll(6) {
                0 => {
                    let at = dice.roll(members.len());
                    members.remove(at);
                }
                1 => {
                    let at = dice.roll(members.len());
                    members.swap(0, at);
                }
                2 | 3 => {
                    let at =
                        if dice.roll(3) == 0 { dice.roll(members.len()) } else { members.len() };
                    members.insert(at, Member { name: "new".into(), layout: random(dice, 1) });
                }
                _ => {
                    let at = dice.roll(members.len());
                    members[at].layout = edited(dice, &members[at].layout);
                }
            }
            // The names of a tuple are the places of its members.
            for (at, member) in members.iter_mut().enumerate().filter(|_| !*named) {
                member.name = at.to_string();
            }
        }
        Kind::Enum { variants } => {
            let default = variants.iter().position(|variant| variant.number == 0);
            let mut list = variants.clone();
            let mut next = default;
            match dice.roll(6) {
                0 => {
                    let at = dice.roll(list.len());
                    list.swap(0, at);
                }
                1 | 2 => {
                    let layout = if dice.roll(2) == 0 { unit() } else { random(dice, 1) };
                    list.push(Variant { name: "New".into(), number: 0, layout });
                }
                3 => next = Some(dice.roll(list.len())).filter(|_| default.is_none()),
                _ => {
                    let at = dice.roll(list.len());
                    list[at].layout = edited(dice, &list[at].layout);
                }
            }
            new.kind = numbered(list, next);
        }
        _ => return leaf(dice),
    }
    new
}

/// Some values of a type, as the cells that a write changes.
fn values(layout: &Layout) -> Vec<Cells> {
    let one = |value: BigInt| Cells::from([(0, value)]);
    match &layout.kind {
        Kind::Value(number) if number.low.is_empty() => {
            vec![one(0.into()), one(1.into()), one(BigInt::from(1) << 200)]
        }
        Kind::Value(number) => {
            let (low, high): (i64, i64) =
                (number.low.parse().expect("a number"), number.high.parse().expect("a number"));
            let all = if high - low < 8 { (low..=high).collect() } else { vec![low, 1, high] };
            all.into_iter().map(|value| one(value.into())).collect()
        }
        Kind::U256 => [(0, 0), (1, 0), (2, 1)]
            .map(|(low, high)| Cells::from([(0, low.into()), (1, high.into())]))
            .into(),
        Kind::NonZero { of } => {
            values(of).into_iter().filter(|cells| cells.values().any(|v| *v != 0.into())).collect()
        }
        Kind::Struct { members, .. } => {
            let mut all = vec![Cells::new()];
            let mut at = 0;
            for member in members {
                let inner = values(&member.layout);
                all = all
                    .iter()
                    .flat_map(|cells| inner.iter().map(|more| join(cells, more, at)))
                    .take(200)
                    .collect();
                at += size(&member.layout);
            }
            all
        }
        Kind::Enum { variants } => variants
            .iter()
            .flat_map(|variant| {
                let tag = one(variant.number.into());
                values(&variant.layout).into_iter().map(move |more| join(&tag, &more, 1)).take(60)
            })
            .collect(),
        _ => unreachable!("the model has no other type"),
    }
}

fn size(layout: &Layout) -> u32 {
    layout.cells().and_then(|cells| cells.known()).expect("a size")
}

fn join(cells: &Cells, more: &Cells, at: u32) -> Cells {
    let more = more.iter().map(|(place, value)| (place + at, value.clone()));
    cells.clone().into_iter().chain(more).collect()
}

/// Read a value. `None`: the read fails.
fn read(layout: &Layout, cells: &Cells, at: u32, full: &str, short: &str) -> Option<Vec<Fact>> {
    let cell = |at: u32| cells.get(&at).cloned().unwrap_or_default();
    let fact = |says: String| Fact { full: full.into(), short: short.into(), says };
    match &layout.kind {
        Kind::Value(number) => {
            let value = cell(at);
            let inside = number.low.is_empty()
                || value >= number.low.parse().ok()? && value <= number.high.parse().ok()?;
            // Reading a bool tests only whether the cell is 0, but no old bool has another number than 1.
            (number.family == "bool" || inside).then(|| {
                let value = if number.family == "bool" {
                    u8::from(value != 0.into()).into()
                } else {
                    value
                };
                vec![fact(value.to_string())]
            })
        }
        Kind::U256 => {
            let half = BigInt::from(1) << 128;
            let (low, high) = (cell(at), cell(at + 1));
            let good = |value: &BigInt| *value >= 0.into() && *value < half;
            (good(&low) && good(&high)).then(|| vec![fact((high * &half + low).to_string())])
        }
        Kind::NonZero { of } => {
            let facts = read(of, cells, at, full, short)?;
            facts.iter().any(|fact| fact.says != "0").then_some(facts)
        }
        Kind::Struct { members, .. } => {
            let mut out = vec![];
            let mut place = at;
            for member in members {
                let full = format!("{full}.{}", member.name);
                let short = if members.len() == 1 {
                    short.into()
                } else {
                    format!("{short}.{}", member.name)
                };
                out.extend(read(&member.layout, cells, place, &full, &short)?);
                place += size(&member.layout);
            }
            Some(out)
        }
        Kind::Enum { variants } => {
            let variant = variants.iter().find(|variant| cell(at) == variant.number.into())?;
            let mut out = vec![fact(variant.name.clone())];
            let (full, short) =
                (format!("{full}.{}", variant.name), format!("{short}.{}", variant.name));
            out.extend(read(&variant.layout, cells, at + 1, &full, &short)?);
            Some(out)
        }
        _ => unreachable!("the model has no other type"),
    }
}

/// Whether the new version reads all that the old one says, and nothing that is left from an older value. `last` has
/// only the cells of the last write.
fn holds(old: &Layout, new: &Layout, cells: &Cells, last: &Cells) -> bool {
    let Some(was) = read(old, cells, 0, "", "") else { return true };
    let Some(is) = read(new, cells, 0, "", "") else { return false };
    let Some(clean) = read(new, last, 0, "", "") else { return false };
    let same = |a: &Fact, b: &Fact| (a.full == b.full || a.short == b.short) && a.says == b.says;
    was.iter().all(|a| is.iter().any(|b| same(a, b)))
        && is.len() == clean.len()
        && is.iter().zip(&clean).all(|(a, b)| same(a, b))
}

/// All states that the old version can leave after up to two writes, and the last write alone.
fn states(old: &Layout) -> Vec<(Cells, Cells)> {
    let all = values(old);
    let some = all.iter().step_by(1 + all.len() / 12);
    let twice = some.flat_map(|first| {
        all.iter().take(60).map(|second| (join(first, second, 0), second.clone()))
    });
    let once = all.iter().map(|cells| (cells.clone(), cells.clone()));
    std::iter::once((Cells::new(), Cells::new())).chain(once).chain(twice).collect()
}

#[test]
fn a_safe_answer_holds_for_every_value_of_the_model() {
    let mut dice = Dice(2026);
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    let mut without = vec![];
    for _ in 0..5_000 {
        let old = random(&mut dice, 2);
        let new = if dice.roll(8) == 0 { random(&mut dice, 2) } else { edited(&mut dice, &old) };
        let found = stored(&old, &new);
        let broken = states(&old).into_iter().find(|(cells, last)| !holds(&old, &new, cells, last));
        *counts.entry(found.fit().word()).or_default() += 1;
        match (found.fit(), broken) {
            (Fit::Same | Fit::Compatible, Some(cells)) => {
                panic!("a false {}\n{old:?}\n{new:?}\n{cells:?}\n{found:?}", found.fit().word())
            }
            (Fit::Changed, None) => without.push(format!("{old:?}\n{new:?}\n{found:?}")),
            _ => {}
        }
    }
    assert!(counts.values().all(|count| *count > 80) && counts.len() == 4, "{counts:?}");
    // The model has only some values of each type, so it does not find a witness for each change.
    let few = without.len() * 100 < counts["changed"];
    assert!(few, "{} without a witness, {counts:?}\n{}", without.len(), without[..3].join("\n\n"));
}
