//! A rule as an equation of the improvement checker (`spec/HairyCairoSpec/Improve/Rules.lean`).
//!
//! The checker replaces an operation with a known outcome where it has a proved equation for it.
//! This writes the statement. The proof is Lean's.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::{Context, Result, bail, ensure};
use num_bigint::Sign;

use super::sketch::ordered;
use super::text::{Arg, Num, Rule, Shape, Then, Word};

/// A rule in Lean.
pub(in crate::engine) struct Equation {
    /// The name of its entry in the library.
    name: String,
    says: Vec<String>,
    op: String,
    /// Earlier results that have to be there, though no operand names them.
    known: Vec<String>,
    args: Vec<String>,
    branch: usize,
    results: Vec<String>,
}

/// What the checker calls an operation, and the number of results of each branch without cursors.
/// `Read.lean` gives the same operations their meaning.
fn operation(name: &str) -> Option<(String, &'static [usize])> {
    let plain = |op: &str, widths: &'static [usize]| Some((op.to_owned(), widths));
    match name {
        "u128_overflowing_add" => return plain(".addOver", &[1, 1]),
        "u128_overflowing_sub" => return plain(".subOver", &[1, 1]),
        "u8_safe_divmod"
        | "u16_safe_divmod"
        | "u32_safe_divmod"
        | "u64_safe_divmod"
        | "u128_safe_divmod"
        | "bounded_int_div_rem" => return plain(".divRem", &[2]),
        "bitwise" => return plain(".bits", &[3]),
        "felt252_add" | "bounded_int_add" => return plain(".feltAdd", &[1]),
        "felt252_mul" | "bounded_int_mul" => return plain(".feltMul", &[1]),
        "u128s_from_felt252" => return plain(".feltSplit", &[1, 2]),
        "u128_is_zero" => return plain(".isZero", &[0, 1]),
        _ => {}
    }
    [8, 16, 32, 64].into_iter().find_map(|w| {
        let kind = name.strip_prefix(&format!("u{w}_"))?;
        match kind {
            "overflowing_add" => Some((format!("(.addWord {w})"), [1, 1].as_slice())),
            "overflowing_sub" => Some((format!("(.subWord {w})"), [1, 1].as_slice())),
            _ => None,
        }
    })
}

/// Operations that keep the number, so the checker sees their operand.
const KEEP: [&str; 12] = [
    "upcast",
    "unwrap_non_zero",
    "u8_to_felt252",
    "u16_to_felt252",
    "u32_to_felt252",
    "u64_to_felt252",
    "u128_to_felt252",
    "contract_address_to_felt252",
    "class_hash_to_felt252",
    "storage_address_to_felt252",
    "storage_address_from_base",
    "rename",
];

/// The names of a rule as Lean expressions.
#[derive(Default)]
struct Terms {
    of: BTreeMap<String, String>,
    /// The names of `var 0`, `var 1` and so on.
    vars: Vec<String>,
}

impl Terms {
    fn number(n: &Num) -> Result<String> {
        match n {
            Num::Is(n) if n.sign() != Sign::Minus => Ok(format!("num {n}")),
            _ => bail!("an equation needs a number here, and the rule computes one"),
        }
    }

    fn operand(&mut self, a: &Arg) -> Result<String> {
        match a {
            Arg::Number(n) => Self::number(n),
            Arg::Rest(s) => bail!("*{s} stands for any number of operands"),
            Arg::One(s) => Ok(self.of.get(s).cloned().unwrap_or_else(|| {
                let term = format!("var {}", self.vars.len());
                self.vars.push(s.clone());
                self.of.insert(s.clone(), term.clone());
                term
            })),
        }
    }

    fn operands(&mut self, shape: &Shape) -> Result<Vec<String>> {
        shape.args.iter().map(|a| self.operand(a)).collect()
    }

    fn result(&self, a: &Arg) -> Result<String> {
        match a {
            Arg::Number(n) => Self::number(n),
            Arg::One(s) => self.of.get(s).cloned().with_context(|| format!("{s} has no value")),
            Arg::Rest(s) => bail!("*{s} stands for any number of results"),
        }
    }
}

fn named(shape: &Shape) -> Result<&str> {
    match &shape.op {
        Word::Is(name) => Ok(name),
        Word::Any(var) => bail!("{var} stands for several operations. Write one rule for each"),
    }
}

impl Equation {
    /// An error says why the rule is not an equation of this form.
    pub(in crate::engine) fn of(rule: &Rule) -> Result<Self> {
        ensure!(rule.when.is_empty(), "an equation has no conditions as in `when`");
        ensure!(rule.with.is_empty(), "an equation has no new operations as in `with`");
        let arm = match &rule.then {
            Then::Known(arm) => arm,
            Then::Compute => {
                bail!(
                    "an equation has the results in its text, and `then compute` finds them later"
                )
            }
            Then::Op(..) => bail!(
                "an equation gives the branch and the results of `find`, and this rule runs \
                 another operation in its place"
            ),
        };
        let mut terms = Terms::default();
        let mut runs = Vec::new();
        for (arm, shape) in ordered(rule)? {
            let name = named(shape)?;
            let args = terms.operands(shape)?;
            if KEEP.contains(&name) {
                if let ([Arg::One(out)], [arg]) = (arm.outs.as_slice(), args.as_slice()) {
                    terms.of.insert(out.clone(), arg.clone());
                    continue;
                }
                bail!("{name} has one operand and one result");
            }
            let (op, widths) = operation(name).with_context(|| {
                format!("the checker has no meaning for {name} in an equation (docs/optimization-lab.md)")
            })?;
            let Word::Is(b) = arm.branch else { bail!("a line of `given` with an open branch") };
            let n = *widths.get(b).with_context(|| format!("{name} has no branch {b}"))?;
            ensure!(
                n > 0,
                "branch {b} of {name} has no result, and the checker only sees that an operation ran \
                 by a result that is still there"
            );
            ensure!(n == arm.outs.len(), "branch {b} of {name} has {n} results without builtins");
            let args = args.join(", ");
            let all = (0..n).map(|j| format!("res {op} {b} {n} {j} [{args}]")).collect::<Vec<_>>();
            for (term, out) in all.iter().zip(&arm.outs) {
                let Arg::One(out) = out else { bail!("a result of `given` without a name") };
                terms.of.insert(out.clone(), term.clone());
            }
            runs.push(all);
        }
        let name = named(&rule.find)?;
        let (op, _) = operation(name).with_context(|| {
            format!(
                "the checker has no meaning for {name} in an equation (docs/optimization-lab.md)"
            )
        })?;
        let args = terms.operands(&rule.find)?;
        // An operand that contains a result says already that its operation ran.
        let shown = args.join(", ");
        runs.retain(|all: &Vec<String>| !all.iter().any(|term| shown.contains(term)));
        let known = runs.into_iter().filter_map(|all| all.into_iter().next()).collect();
        let Word::Is(branch) = arm.branch else { bail!("`then` with an open branch") };
        let results = arm.outs.iter().map(|a| terms.result(a)).collect::<Result<_>>()?;
        let mut says: Vec<_> = rule.says.lines().map(ToOwned::to_owned).collect();
        let vars = terms.vars.iter().enumerate().map(|(i, v)| format!("`var {i}` is {v}"));
        says.push(vars.collect::<Vec<_>>().join(", ") + ".");
        Ok(Self { name: camel(&rule.name), says, op, known, args, branch, results })
    }

    /// What Lean has to prove.
    pub(in crate::engine) fn statement(&self) -> String {
        let list = |all: &[String]| format!("[{}]", all.join(", "));
        format!(
            "Follows {} {} {} {} {}",
            self.op,
            list(&self.known),
            list(&self.args),
            self.branch,
            list(&self.results)
        )
    }

    fn comment(&self) -> String {
        format!("/-- {} -/", self.says.join("\n"))
    }

    /// A Lean file with the statement and `proof` for it.
    pub(in crate::engine) fn file(&self, proof: &str) -> String {
        format!(
            "import HairyCairoSpec.Improve.Rules\n\nnamespace HairyCairoSpec.Improve.Rules\n\n{}\n\
             theorem proof : {} := by\n  {proof}\n\nend HairyCairoSpec.Improve.Rules\n",
            self.comment(),
            self.statement()
        )
    }

    /// The lines behind a file that let Lean say whether it proves the statement of the rule.
    pub(in crate::engine) fn question(&self) -> String {
        format!(
            "\nopen HairyCairoSpec.Improve HairyCairoSpec.Improve.Rules in\nexample : {} :=\n  \
             HairyCairoSpec.Improve.Rules.proof\n#print axioms HairyCairoSpec.Improve.Rules.proof\n",
            self.statement()
        )
    }

    /// The entry for the library of the checker.
    pub(in crate::engine) fn entry(&self, automatic: bool) -> String {
        let mut out =
            format!("{}\ndef {} : Equation where\n  op := {}\n", self.comment(), self.name, {
                self.op.trim_matches(['(', ')'])
            });
        if !self.known.is_empty() {
            let _ = writeln!(out, "  known := [{}]", self.known.join(", "));
        }
        let _ = writeln!(
            out,
            "  args := [{}]\n  branch := {}\n  results := [{}]\n  sound := {}",
            self.args.join(", "),
            self.branch,
            self.results.join(", "),
            if automatic { "by equation" } else { "proof" }
        );
        out
    }

    pub(in crate::engine) fn name(&self) -> &str {
        &self.name
    }
}

/// `add-back` as a Lean name.
fn camel(name: &str) -> String {
    let mut out = String::new();
    for (i, part) in name.split(['-', '_']).filter(|p| !p.is_empty()).enumerate() {
        let (first, rest) = part.split_at(1);
        out += &if i == 0 { first.to_lowercase() } else { first.to_uppercase() };
        out += rest;
    }
    if out.starts_with(|c: char| c.is_ascii_digit()) { format!("rule{out}") } else { out }
}

#[cfg(test)]
mod tests {
    use super::super::text::read;
    use super::Equation;

    fn equation(text: &str) -> Result<Equation, String> {
        Equation::of(&read(text).expect("a rule")[0]).map_err(|e| e.to_string())
    }

    #[test]
    fn a_rule_becomes_a_statement() {
        let rule = "rule add-back\n# c = a - b\ngiven 0(c) = u128_overflowing_sub(a, b)\n\
                    find u128_overflowing_add(c, b)\nthen 0(a)\n";
        let e = equation(rule).expect("an equation");
        assert_eq!(
            e.statement(),
            "Follows .addOver [] [res .subOver 0 1 0 [var 0, var 1], var 1] 0 [var 0]"
        );
        assert!(
            e.entry(true)
                .starts_with("/-- c = a - b\n`var 0` is a, `var 1` is b. -/\ndef addBack :")
        );
    }

    #[test]
    fn a_line_that_no_operand_shows_is_a_condition() {
        let rule = "rule small\ngiven 1(w) = u8_overflowing_sub(a, b)\nfind u8_safe_divmod(a, b)\n\
                    then 0(0, a)\n";
        assert_eq!(
            equation(rule).expect("an equation").statement(),
            "Follows .divRem [res (.subWord 8) 1 1 0 [var 0, var 1]] [var 0, var 1] 0 [num 0, var 0]"
        );
    }

    #[test]
    fn a_result_of_a_division_may_be_the_second_one() {
        let rule = "rule again\ngiven 0(q, r) = u128_safe_divmod(a, b)\nfind u128_safe_divmod(r, b)\n\
                    then 0(0, r)\n";
        assert_eq!(
            equation(rule).expect("an equation").statement(),
            "Follows .divRem [] [res .divRem 0 2 1 [var 0, var 1], var 1] 0 \
             [num 0, res .divRem 0 2 1 [var 0, var 1]]"
        );
    }

    #[test]
    fn other_rules_say_why_not() {
        for (rule, why) in [
            ("find F(x, y)\nwhen F in {u8_eq, u16_eq}\nthen 0()", "conditions"),
            ("find array_len(x)\nthen 0(0)", "no meaning for array_len"),
            (
                "given 0() = u128_is_zero(x)\nfind u128_overflowing_add(x, y)\nthen 0(y)",
                "no result",
            ),
            (
                "find felt252_add(x, 0)\nthen felt252_mul(x, 1) {0(z) => 0(z)}",
                "runs another operation in its place",
            ),
            (
                "find felt252_mul(x, 2)\nwith w = felt252_add(x, x)\nthen 0(w)",
                "no new operations as in `with`",
            ),
            ("find felt252_add(x, y)\nwhen const x\nwhen const y\nthen compute", "conditions"),
        ] {
            let said = equation(&format!("rule r\n{rule}\n")).err().expect("no equation");
            assert!(said.contains(why), "{said}");
        }
    }
}
