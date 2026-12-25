//! Check the names in a rule against the operations of Cairo. A name that no operation has matches
//! nothing, and a rule without a use looks harmless.

use anyhow::{Result, anyhow, ensure};
use hc_compile::describe::{Descriptions, TEXT};

use super::text::{Arm, Rule, Shape, Test, Then, Word};

/// Every operation exists and has the branches that the rule names.
pub(crate) fn check(rules: &[Rule]) -> Result<()> {
    let ds = Descriptions::read(TEXT).map_err(|e| anyhow!(e))?;
    rules.iter().try_for_each(|r| one(&ds, r).map_err(|e| anyhow!("rule {}: {e}", r.name)))
}

fn one(ds: &Descriptions, rule: &Rule) -> Result<()> {
    let lines = &rule.lines;
    for (test, at) in rule.when.iter().zip(&lines.when) {
        if let Test::Among(_, names) = test {
            names.iter().try_for_each(|name| exists(ds, name, *at))?;
        }
    }
    for ((arm, shape), at) in rule.given.iter().zip(&lines.given) {
        operation(ds, shape, *at)?;
        branch(ds, rule, shape, arm, *at)?;
    }
    operation(ds, &rule.find, lines.find)?;
    for ((_, shape), at) in rule.with.iter().zip(&lines.with) {
        operation(ds, shape, *at)?;
    }
    match &rule.then {
        Then::Known(arm) => branch(ds, rule, &rule.find, arm, lines.then),
        Then::Compute => Ok(()),
        Then::Op(shape, arms) => {
            operation(ds, shape, lines.then)?;
            arms.iter().try_for_each(|(from, to)| {
                branch(ds, rule, shape, from, lines.then)?;
                branch(ds, rule, &rule.find, to, lines.then)
            })
        }
    }
}

fn operation(ds: &Descriptions, shape: &Shape, at: usize) -> Result<()> {
    match &shape.op {
        Word::Is(name) => exists(ds, name, at),
        Word::Any(_) => Ok(()),
    }
}

fn exists(ds: &Descriptions, name: &str, at: usize) -> Result<()> {
    if ds.lines(name).is_some() {
        return Ok(());
    }
    let near = ds.ids().map(|(id, _)| (distance(name, id), id)).min();
    let near = near
        .filter(|(d, _)| *d <= 3)
        .map_or_else(String::new, |(_, id)| format!(". The nearest name is {id}"));
    Err(anyhow!("line {at}: Cairo has no operation {name}{near}"))
}

/// An operation that the rule leaves open has the branch if one of those that it may be has it.
fn branch<'a>(
    ds: &Descriptions,
    rule: &'a Rule,
    shape: &'a Shape,
    arm: &Arm,
    at: usize,
) -> Result<()> {
    let Word::Is(b) = arm.branch else { return Ok(()) };
    let names: Vec<&'a String> = match &shape.op {
        Word::Is(name) => vec![name],
        Word::Any(var) => {
            let of = |t: &'a Test| match t {
                Test::Among(v, names) if v == var => names.iter().collect(),
                _ => vec![],
            };
            rule.when.iter().flat_map(of).collect()
        }
    };
    let most = names.iter().map(|name| ds.branches(name)).try_fold(0, |n, b| Some(n.max(b?)));
    let Some(most) = most.filter(|_| !names.is_empty()) else { return Ok(()) };
    let what = if let [name] = names.as_slice() { name.as_str() } else { "each of them" };
    ensure!(b < most, "line {at}: {what} has no branch {b}. The last one is {}", most - 1);
    Ok(())
}

/// The least number of letters to change, add or leave out.
fn distance(a: &str, b: &str) -> usize {
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, x) in a.bytes().enumerate() {
        let mut corner = std::mem::replace(&mut row[0], i + 1);
        for (j, y) in b.bytes().enumerate() {
            let old = row[j + 1];
            row[j + 1] = (corner + usize::from(x != y)).min(old + 1).min(row[j] + 1);
            corner = old;
        }
    }
    row[b.len()]
}

#[cfg(test)]
mod tests {
    use super::super::text::read;
    use super::{check, distance};

    #[test]
    fn counts_changed_letters() {
        assert_eq!(distance("u8_eq", "u8_eq"), 0);
        assert_eq!(distance("u8_overflowing_subb", "u8_overflowing_sub"), 1);
        assert_eq!(distance("abc", "xbcd"), 2);
        assert_eq!(distance("", "ab"), 2);
    }

    #[test]
    fn refuses_names_that_match_nothing() {
        for (text, why) in [
            (
                "rule a\nfind u8_overflowing_subb(x, y)\nthen 0(x)\n",
                "line 2: Cairo has no operation u8_overflowing_subb. The nearest name is u8_overflowing_sub",
            ),
            (
                "rule a\ngiven 5(z) = u8_overflowing_sub(x, y)\nfind u8_overflowing_sub(x, y)\nthen 0(z)\n",
                "line 2: u8_overflowing_sub has no branch 5. The last one is 1",
            ),
            ("rule a\nfind u8_is_zero(x)\nthen 2()\n", "line 3: u8_is_zero has no branch 2"),
            (
                "rule a\nfind F(x, y)\nwhen F in {u8_eq, u8_eqq}\nthen 0()\n",
                "line 3: Cairo has no operation u8_eqq",
            ),
            (
                "rule a\nfind F(x, y)\nwhen F in {u8_eq, u16_eq}\nthen 2()\n",
                "line 4: each of them has no branch 2",
            ),
        ] {
            let error = check(&read(text).unwrap()).unwrap_err().to_string();
            assert!(error.contains(why), "{text}: {error}");
        }
        check(&read(include_str!("../library.rules")).unwrap()).unwrap();
    }
}
