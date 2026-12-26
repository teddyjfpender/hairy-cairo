//! The text of a rewrite rule (docs/optimization-lab.md).

use std::fmt::{self, Display};

use anyhow::{Result, anyhow, bail, ensure};
use num_bigint::BigInt;

/// A number that a condition or a result computes from a match.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Num {
    Is(BigInt),
    /// The constant value of a variable, or a number among the generic arguments.
    Of(String),
    /// The ends of the range that the type of a variable allows.
    Min(String),
    Max(String),
    Pair(char, Box<Num>, Box<Num>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Order {
    Less,
    AtMost,
    Equal,
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Test {
    Compare(Num, Order, Num),
    /// The operation is one of these.
    Among(String, Vec<String>),
    /// All of these values are constants.
    Constant(Vec<Arg>),
}

/// A value in a list of operands or results.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Arg {
    One(String),
    /// All values that are left.
    Rest(String),
    /// A constant. As an operand of a pattern it has to be that number.
    Number(Num),
}

/// A fixed name, or a name for whatever is there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Word<T> {
    Is(T),
    Any(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum TypeArg {
    Any(String),
    Rest(String),
    Number(BigInt),
    Is(String, Vec<TypeArg>),
}

/// An operation with its operands, without the builtin cursors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Shape {
    pub(crate) op: Word<String>,
    /// Nothing means that the generic arguments do not matter.
    pub(crate) types: Option<Vec<TypeArg>>,
    pub(crate) args: Vec<Arg>,
}

/// One branch of an operation with its results.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Arm {
    pub(crate) branch: Word<usize>,
    pub(crate) outs: Vec<Arg>,
}

/// What takes the place of the operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Then {
    /// It takes this branch with these results.
    Known(Arm),
    /// It runs on constants, so its outcome is computed now.
    Compute,
    /// Another operation. Each of its branches goes on at a branch of the old one.
    Op(Shape, Vec<(Arm, Arm)>),
}

/// A rule with one operation to replace.
#[derive(Debug, Clone)]
pub(crate) struct Rule {
    pub(crate) name: String,
    /// The comment under the name.
    pub(crate) says: String,
    /// Operations that every path has already run.
    pub(crate) given: Vec<(Arm, Shape)>,
    pub(crate) find: Shape,
    pub(crate) when: Vec<Test>,
    /// New operations before the end of the replacement.
    pub(crate) with: Vec<(String, Shape)>,
    pub(crate) then: Then,
    pub(crate) text: String,
    pub(super) lines: Lines,
}

impl Rule {
    /// The branch of `find` that the rule says is always taken.
    pub(crate) fn takes(&self) -> Option<usize> {
        match &self.then {
            Then::Known(Arm { branch: Word::Is(b), .. }) => Some(*b),
            _ => None,
        }
    }
}

/// Where the parts of a rule are in its file.
#[derive(Debug, Clone, Default)]
pub(super) struct Lines {
    pub(super) given: Vec<usize>,
    pub(super) find: usize,
    pub(super) when: Vec<usize>,
    pub(super) with: Vec<usize>,
    pub(super) then: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Name(String),
    Number(BigInt),
    Sign(&'static str),
}

impl Display for Token {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Name(s) => f.write_str(s),
            Self::Number(n) => n.fmt(f),
            Self::Sign(s) => f.write_str(s),
        }
    }
}

const SIGNS: [&str; 23] = [
    "=>", "<=", ">=", "==", "!=", "(", ")", "<", ">", "{", "}", ",", "=", "*", "+", "-", "/", "%",
    "^", "|", "!", "[", "]",
];

fn tokens(line: &str) -> Result<Vec<Token>> {
    let mut out = Vec::new();
    let mut rest = line.trim_start();
    while let Some(c) = rest.chars().next() {
        let word =
            rest.find(|c: char| !c.is_ascii_alphanumeric() && c != '_').unwrap_or(rest.len());
        if word > 0 {
            let (text, tail) = rest.split_at(word);
            out.push(if c.is_ascii_digit() {
                let digits = text.replace('_', "");
                let n = digits.strip_prefix("0x").map_or_else(
                    || BigInt::parse_bytes(digits.as_bytes(), 10),
                    |hex| BigInt::parse_bytes(hex.as_bytes(), 16),
                );
                Token::Number(n.ok_or_else(|| anyhow!("{text} is not a number"))?)
            } else {
                Token::Name(text.to_owned())
            });
            rest = tail.trim_start();
            continue;
        }
        let sign = SIGNS.into_iter().find(|s| rest.starts_with(s));
        let sign = sign.ok_or_else(|| anyhow!("unexpected character {c}"))?;
        out.push(Token::Sign(sign));
        rest = rest[sign.len()..].trim_start();
    }
    Ok(out)
}

fn upper(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_uppercase())
}

struct Reader {
    tokens: Vec<Token>,
    at: usize,
}

impl Reader {
    fn new(text: &str) -> Result<Self> {
        Ok(Self { tokens: tokens(text)?, at: 0 })
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at)
    }

    fn next(&mut self) -> Result<Token> {
        let t = self.peek().cloned().ok_or_else(|| anyhow!("the line ends too early"))?;
        self.at += 1;
        Ok(t)
    }

    fn sees(&self, sign: &str) -> bool {
        matches!(self.peek(), Some(Token::Sign(s)) if *s == sign)
    }

    fn eat(&mut self, sign: &str) -> bool {
        let found = self.sees(sign);
        self.at += usize::from(found);
        found
    }

    fn want(&mut self, sign: &str) -> Result<()> {
        ensure!(
            self.eat(sign),
            "expected {sign}{}",
            self.peek().map_or_else(String::new, |t| format!(" before {t}"))
        );
        Ok(())
    }

    fn name(&mut self) -> Result<String> {
        match self.next()? {
            Token::Name(s) => Ok(s),
            t => bail!("expected a name, not {t}"),
        }
    }

    fn end(&self) -> Result<()> {
        ensure!(
            self.at == self.tokens.len(),
            "unexpected {}",
            self.peek().map_or_else(String::new, ToString::to_string)
        );
        Ok(())
    }

    /// Items up to the closing sign.
    fn list<T>(&mut self, close: &str, item: impl Fn(&mut Self) -> Result<T>) -> Result<Vec<T>> {
        let mut out = Vec::new();
        while !self.eat(close) {
            if !out.is_empty() {
                self.want(",")?;
            }
            out.push(item(self)?);
        }
        Ok(out)
    }

    fn arg(&mut self) -> Result<Arg> {
        if self.eat("*") {
            return Ok(Arg::Rest(self.name()?));
        }
        if matches!(self.peek(), Some(Token::Name(s)) if s == "const") {
            self.at += 1;
            return Ok(Arg::Number(self.num()?));
        }
        match self.next()? {
            Token::Name(s) => {
                ensure!(!upper(&s), "the value {s} has to begin with a small letter");
                Ok(Arg::One(s))
            }
            Token::Number(n) => Ok(Arg::Number(Num::Is(n))),
            t @ Token::Sign(_) => bail!("expected a value, not {t}"),
        }
    }

    fn type_arg(&mut self) -> Result<TypeArg> {
        if self.eat("*") {
            return Ok(TypeArg::Rest(self.name()?));
        }
        let minus = self.eat("-");
        match self.next()? {
            Token::Number(n) => Ok(TypeArg::Number(if minus { -n } else { n })),
            Token::Name(s) if self.eat("<") => Ok(TypeArg::Is(s, self.list(">", Self::type_arg)?)),
            // A single capital, with or without a number, names whatever is there.
            Token::Name(s) if upper(&s) && s[1..].chars().all(|c| c.is_ascii_digit()) => {
                Ok(TypeArg::Any(s))
            }
            Token::Name(s) => Ok(TypeArg::Is(s, vec![])),
            t @ Token::Sign(_) => bail!("expected a type, not {t}"),
        }
    }

    fn shape(&mut self) -> Result<Shape> {
        let name = self.name()?;
        let op = if upper(&name) { Word::Any(name) } else { Word::Is(name) };
        let types = self.eat("<").then(|| self.list(">", Self::type_arg)).transpose()?;
        self.want("(")?;
        Ok(Shape { op, types, args: self.list(")", Self::arg)? })
    }

    fn arm(&mut self) -> Result<Arm> {
        let branch = match self.next()? {
            Token::Number(n) => {
                Word::Is(usize::try_from(n).map_err(|_| anyhow!("a branch has a small number"))?)
            }
            Token::Name(s) if upper(&s) => Word::Any(s),
            t => bail!("expected a branch, not {t}"),
        };
        self.want("(")?;
        Ok(Arm { branch, outs: self.list(")", Self::arg)? })
    }

    fn num(&mut self) -> Result<Num> {
        let mut left = self.product()?;
        loop {
            let sign = if self.eat("+") {
                '+'
            } else if self.eat("-") {
                '-'
            } else {
                return Ok(left);
            };
            left = Num::Pair(sign, Box::new(left), Box::new(self.product()?));
        }
    }

    fn product(&mut self) -> Result<Num> {
        let mut left = self.power()?;
        loop {
            let sign = if self.eat("*") {
                '*'
            } else if self.eat("/") {
                '/'
            } else if self.eat("%") {
                '%'
            } else {
                return Ok(left);
            };
            left = Num::Pair(sign, Box::new(left), Box::new(self.power()?));
        }
    }

    fn power(&mut self) -> Result<Num> {
        let left = match self.next()? {
            Token::Number(n) => Num::Is(n),
            Token::Sign("-") => {
                Num::Pair('-', Box::new(Num::Is(0.into())), Box::new(self.power()?))
            }
            Token::Sign("(") => {
                let n = self.num()?;
                self.want(")")?;
                n
            }
            Token::Name(s) if s == "min" || s == "max" => {
                self.want("(")?;
                let x = self.name()?;
                self.want(")")?;
                if s == "min" { Num::Min(x) } else { Num::Max(x) }
            }
            Token::Name(s) => Num::Of(s),
            t @ Token::Sign(_) => bail!("expected a number, not {t}"),
        };
        Ok(if self.eat("^") {
            Num::Pair('^', Box::new(left), Box::new(self.power()?))
        } else {
            left
        })
    }

    fn test(&mut self) -> Result<Test> {
        if matches!(self.peek(), Some(Token::Name(s)) if s == "const") {
            self.at += 1;
            let mut all = vec![self.arg()?];
            while self.eat(",") {
                all.push(self.arg()?);
            }
            return Ok(Test::Constant(all));
        }
        if matches!(self.tokens.get(self.at + 1), Some(Token::Name(s)) if s == "in") {
            let name = self.name()?;
            self.at += 1;
            self.want("{")?;
            return Ok(Test::Among(name, self.list("}", Self::name)?));
        }
        let left = self.num()?;
        let sign = self.next()?;
        let right = self.num()?;
        Ok(match sign {
            Token::Sign("<") => Test::Compare(left, Order::Less, right),
            Token::Sign("<=") => Test::Compare(left, Order::AtMost, right),
            Token::Sign(">") => Test::Compare(right, Order::Less, left),
            Token::Sign(">=") => Test::Compare(right, Order::AtMost, left),
            Token::Sign("==") => Test::Compare(left, Order::Equal, right),
            Token::Sign("!=") => Test::Compare(left, Order::Other, right),
            t => bail!("expected a comparison, not {t}"),
        })
    }

    fn then(&mut self) -> Result<Then> {
        if matches!(self.peek(), Some(Token::Name(s)) if s == "compute") {
            self.at += 1;
            return Ok(Then::Compute);
        }
        let op = match (self.peek(), self.tokens.get(self.at + 1)) {
            (Some(Token::Name(s)), Some(Token::Sign("("))) => !upper(s),
            (Some(Token::Name(_)), _) => true,
            _ => false,
        };
        if !op {
            return Ok(Then::Known(self.arm()?));
        }
        let shape = self.shape()?;
        self.want("{")?;
        let arms = self.list("}", |r| {
            let from = r.arm()?;
            r.want("=>")?;
            Ok((from, r.arm()?))
        })?;
        Ok(Then::Op(shape, arms))
    }
}

/// Split a file into rules. A comment that ends just above `rule NAME` belongs to that rule.
pub(crate) fn read(text: &str) -> Result<Vec<Rule>> {
    let mut rules: Vec<(usize, Vec<(usize, String)>)> = Vec::new();
    // Comments that may belong to the next rule.
    let mut above: Vec<(usize, String)> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let line = line.trim_end();
        if line.starts_with('#') {
            above.push((i + 1, line.to_owned()));
            continue;
        }
        if line.starts_with("rule ") {
            rules.push((i, std::mem::take(&mut above)));
        } else if let Some((_, lines)) = rules.last_mut() {
            lines.append(&mut above);
        }
        match rules.last_mut() {
            _ if line.is_empty() => above.clear(),
            None => bail!("line {}: expected `rule NAME`", i + 1),
            // A line that is set in goes on with the one before it.
            Some((_, lines)) if line.starts_with([' ', '\t']) && !lines.is_empty() => {
                if let Some(last) = lines.last_mut() {
                    last.1.push('\n');
                    last.1.push_str(line);
                }
            }
            Some((_, lines)) => lines.push((i + 1, line.to_owned())),
        }
    }
    if let Some((_, lines)) = rules.last_mut() {
        lines.append(&mut above);
    }
    ensure!(!rules.is_empty(), "no rule in this file");
    rules.into_iter().map(|(_, lines)| rule(&lines)).collect()
}

fn rule(lines: &[(usize, String)]) -> Result<Rule> {
    let mut name = String::new();
    let mut says = Vec::new();
    let (mut given, mut when, mut with) = (Vec::new(), Vec::new(), Vec::new());
    let (mut find, mut then) = (None, None);
    let mut places = Lines::default();
    for (at, line) in lines {
        let mut part = || -> Result<()> {
            if let Some(comment) = line.strip_prefix('#') {
                says.push(comment.trim().to_owned());
                return Ok(());
            }
            let (word, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
            if word == "rule" {
                rest.trim().clone_into(&mut name);
                let fit = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '-';
                ensure!(
                    !name.is_empty() && name.chars().all(fit),
                    "a name has small letters, digits and hyphens"
                );
                return Ok(());
            }
            let mut r = Reader::new(rest)?;
            match word {
                "given" => {
                    let arm = r.arm()?;
                    r.want("=")?;
                    given.push((arm, r.shape()?));
                    places.given.push(*at);
                }
                "find" => {
                    ensure!(find.is_none(), "a rule replaces one operation");
                    find = Some(r.shape()?);
                    places.find = *at;
                }
                "when" => {
                    when.push(r.test()?);
                    places.when.push(*at);
                }
                "with" => {
                    let x = r.name()?;
                    r.want("=")?;
                    with.push((x, r.shape()?));
                    places.with.push(*at);
                }
                "then" => {
                    ensure!(then.is_none(), "a rule has one replacement");
                    then = Some(r.then()?);
                    places.then = *at;
                }
                _ => bail!("expected given, find, when, with or then, not {word}"),
            }
            r.end()
        };
        part().map_err(|e| anyhow!("line {at}: {e}"))?;
    }
    let text: Vec<_> = lines.iter().map(|l| l.1.as_str()).collect();
    let rule = Rule {
        says: says.join(" "),
        given,
        find: find.ok_or_else(|| anyhow!("rule {name} has no `find` line"))?,
        when,
        with,
        then: then.ok_or_else(|| anyhow!("rule {name} has no `then` line"))?,
        text: text.join("\n"),
        lines: places,
        name,
    };
    bound(&rule).map_err(|e| anyhow!("rule {}: {e}", rule.name))?;
    Ok(rule)
}

/// Every name that is used has to be bound by an operation that the rule looks for.
fn bound(rule: &Rule) -> Result<()> {
    let mut names = std::collections::BTreeSet::new();
    let mut learn = |shape: &Shape, arm: Option<&Arm>| {
        if let Word::Any(s) = &shape.op {
            names.insert(s.clone());
        }
        let mut types: Vec<&TypeArg> = shape.types.iter().flatten().collect();
        while let Some(t) = types.pop() {
            match t {
                TypeArg::Any(s) | TypeArg::Rest(s) => {
                    names.insert(s.clone());
                }
                TypeArg::Is(_, args) => types.extend(args),
                TypeArg::Number(_) => {}
            }
        }
        for arg in shape.args.iter().chain(arm.iter().flat_map(|a| &a.outs)) {
            if let Arg::One(s) | Arg::Rest(s) = arg {
                names.insert(s.clone());
            }
        }
        if let Some(Arm { branch: Word::Any(s), .. }) = arm {
            names.insert(s.clone());
        }
    };
    for (arm, shape) in &rule.given {
        learn(shape, Some(arm));
    }
    learn(&rule.find, None);
    let mut used = Vec::new();
    let known = |used: &[String], names: &std::collections::BTreeSet<String>, at: usize| {
        let missing = used.iter().find(|s| !names.contains(*s));
        ensure!(missing.is_none(), "line {at}: nothing binds {}", missing.map_or("", |s| s));
        Ok(())
    };
    for (test, at) in rule.when.iter().zip(&rule.lines.when) {
        used.clear();
        match test {
            Test::Compare(a, _, b) => {
                mentions(a, &mut used);
                mentions(b, &mut used);
            }
            Test::Among(s, _) => used.push(s.clone()),
            Test::Constant(args) => args.iter().for_each(|a| uses(a, &mut used)),
        }
        known(&used, &names, *at)?;
    }
    for ((out, shape), at) in rule.with.iter().zip(&rule.lines.with) {
        used.clear();
        shape.args.iter().for_each(|a| uses(a, &mut used));
        known(&used, &names, *at)?;
        ensure!(names.insert(out.clone()), "line {at}: {out} has two meanings");
    }
    used.clear();
    let at = rule.lines.then;
    match &rule.then {
        Then::Compute => {}
        Then::Known(arm) => {
            arm.outs.iter().for_each(|a| uses(a, &mut used));
            if let Word::Any(s) = &arm.branch {
                used.push(s.clone());
            }
        }
        Then::Op(shape, arms) => {
            shape.args.iter().for_each(|a| uses(a, &mut used));
            for (from, to) in arms {
                ensure!(
                    matches!((&from.branch, &to.branch), (Word::Is(_), Word::Is(_))),
                    "line {at}: the branches of a new operation are numbers"
                );
                ensure!(
                    from.outs == to.outs && from.outs.iter().all(|a| matches!(a, Arg::One(_))),
                    "line {at}: a new operation gives its results to the old branch in the same \
                     order, as in 0(x) => 1(x). A rule cannot leave one out, reorder them or put a \
                     constant there"
                );
            }
        }
    }
    known(&used, &names, at)
}

fn uses(arg: &Arg, out: &mut Vec<String>) {
    match arg {
        Arg::One(s) | Arg::Rest(s) => out.push(s.clone()),
        Arg::Number(n) => mentions(n, out),
    }
}

fn mentions(n: &Num, out: &mut Vec<String>) {
    match n {
        Num::Is(_) => {}
        Num::Of(s) | Num::Min(s) | Num::Max(s) => out.push(s.clone()),
        Num::Pair(_, a, b) => {
            mentions(a, out);
            mentions(b, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const AGAIN: &str = "\
# A file can begin with a comment.

rule again
# The same operation gives the same result.
given K(*r) = F<*T>(*x)
find F<*T>(*x)
when F in {u8_overflowing_sub,
  bounded_int_div_rem}
then K(*r)

rule fits
find u8_overflowing_add(a, b)
when a + b < 2^8
when const a, b
then 0(const a + b)
";

    #[test]
    fn reads_rules() {
        let rules = read(AGAIN).unwrap();
        assert_eq!(rules.len(), 2);
        assert_eq!(rules[0].says, "The same operation gives the same result.");
        assert_eq!(rules[0].given.len(), 1);
        assert_eq!(
            rules[0].when,
            [Test::Among(
                "F".into(),
                vec!["u8_overflowing_sub".into(), "bounded_int_div_rem".into()]
            )]
        );
        assert!(matches!(&rules[1].then, Then::Known(arm) if arm.branch == Word::Is(0)));
        assert_eq!(rules[1].when.len(), 2);
    }

    #[test]
    fn a_comment_above_a_rule_belongs_to_it() {
        let text = "# About the file.\n\n# First.\nrule a\nfind f(x)\nthen 0(x)\n\n\
                    # Second,\n# in two lines.\nrule b\n# And below.\nfind f(x)\n# Inside.\nthen 0(x)\n\
                    # At the end.\n";
        let says: Vec<_> = read(text).unwrap().into_iter().map(|r| r.says).collect();
        assert_eq!(says, ["First.", "Second, in two lines. And below. Inside. At the end."]);
    }

    #[test]
    fn reads_a_new_operation() {
        let text = "rule turned\ngiven 0(n) = bool_not_impl(b)\nfind enum_match_v2<T>(n)\n\
                    then enum_match_v2<T>(b) {0(v) => 1(v), 1(v) => 0(v)}\n";
        let rule = read(text).unwrap().remove(0);
        assert!(matches!(rule.then, Then::Op(_, arms) if arms.len() == 2));
    }

    #[test]
    fn refuses_mistakes() {
        for (text, why) in [
            ("rule a\nfind f(x)\nthen 0(y)\n", "line 3: nothing binds y"),
            ("rule a\nfind f(x)\nwhen y < 2\nthen 0(x)\n", "line 3: nothing binds y"),
            ("rule a\nfind f(x)\nthen g(x) {0(y) => 0(0)}\n", "line 3: a new operation gives"),
            ("rule a\nfind f(x)\n", "no `then` line"),
            ("rule a\nfind f(X)\nthen 0(x)\n", "line 2: the value X"),
            ("rule a\nfind f(x) y\nthen 0(x)\n", "line 2: unexpected y"),
            ("find f(x)\n", "line 1: expected `rule NAME`"),
            ("rule a\nfind f(x)\nwhen x <\nthen 0(x)\n", "line 3: the line ends too early"),
            ("rule A\nfind f(x)\nthen 0(x)\n", "small letters"),
            ("rule a\nfind f(x)\nfind g(x)\nthen 0(x)\n", "line 3: a rule replaces one"),
        ] {
            let error = read(text).unwrap_err().to_string();
            assert!(error.contains(why), "{text}: {error}");
        }
    }
}
