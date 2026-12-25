//! Reads the operation descriptions of `libfuncs/operations.sierra-ops`. The format is documented
//! in `libfuncs/README.md`. The Haskell backend reads the same file with its own parser.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::LazyLock;

use num_bigint::{BigInt, BigUint};
use num_traits::{Num, Zero};

/// The shipped descriptions.
pub(crate) static SHIPPED: LazyLock<Parsed<Descriptions>> = LazyLock::new(|| parse(TEXT));

/// The shipped text.
pub const TEXT: &str =
    include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../libfuncs/operations.sierra-ops"));

pub(crate) type Parsed<T> = Result<T, String>;
/// Names live as long as the program: labels and hints keep them.
pub(crate) type Word = &'static str;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Infix {
    Or,
    And,
    Eq,
    Ne,
    Le,
    Ge,
    Lt,
    Gt,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Pow,
}

#[derive(Debug, Clone)]
pub(crate) enum Expr {
    Int(BigInt),
    Text(Word),
    Tag(Word),
    Name(Word),
    Call(Word, Vec<Expr>),
    Infix(Infix, Box<Expr>, Box<Expr>),
    Negate(Box<Expr>),
    Not(Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    List(Vec<Expr>),
    Splat(Box<Expr>),
}

impl Expr {
    fn truth(value: bool) -> Self {
        Self::Name(if value { "true" } else { "false" })
    }
}

/// What a description calls the cells of a parameter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParameterName {
    /// A builtin pointer.
    Buffer(&'static str),
    /// One name for the list of all cells.
    Whole(&'static str),
    /// One name per cell.
    Cells(Vec<&'static str>),
}

/// How code reads an argument.
#[derive(Debug, Clone)]
pub(crate) enum Mode {
    Deref,
    DerefOrImm,
    Buffer(Expr),
    AllDeref,
    AllRaw,
}

#[derive(Debug, Clone)]
pub(crate) enum Pattern {
    Whole(Word, Mode),
    Cells(Vec<(Word, Mode)>),
}

/// `each name in-list =>`
pub(crate) type Binder = Option<(Word, Expr)>;

#[derive(Debug, Clone)]
pub(crate) enum Param {
    Named { each: Binder, pattern: Pattern, ty: Expr },
    Unnamed(Expr),
}

#[derive(Debug, Clone)]
pub(crate) struct Output {
    pub(crate) each: Binder,
    pub(crate) cells: Expr,
    pub(crate) ty: Expr,
    pub(crate) reference: Expr,
}

#[derive(Debug, Clone)]
pub(crate) struct Branch {
    pub(crate) line: usize,
    pub(crate) each: Binder,
    pub(crate) label: Word,
    pub(crate) outputs: Vec<Output>,
    pub(crate) ap: Vec<Expr>,
    pub(crate) cost: Vec<Expr>,
    pub(crate) new_vars: Expr,
}

#[derive(Debug, Clone)]
pub(crate) enum Clause {
    Let(Word, Expr),
    Need(Expr, Expr),
    Only(Expr),
    In(Vec<Param>),
}

#[derive(Debug, Clone)]
pub(crate) enum Body {
    /// Outputs reuse the argument cells.
    Reuse,
    /// Statements, under an optional condition.
    Code(Option<Expr>, Block),
    Native(Word, Vec<Expr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum GenericKind {
    Type,
    Integer,
    Function,
    Rest,
}

#[derive(Debug, Clone)]
pub(crate) struct Operation {
    pub(crate) line: usize,
    pub(crate) generics: Vec<(GenericKind, Word)>,
    /// With their lines.
    pub(crate) clauses: Vec<(usize, Clause)>,
    pub(crate) branches: Vec<Branch>,
    pub(crate) no_fallthrough: bool,
    pub(crate) body: Body,
}

/// Statements with their lines.
pub(crate) type Block = Vec<(usize, Stmt)>;

#[derive(Debug, Clone)]
pub(crate) enum Stmt {
    Let(Word, Expr),
    Allocate(Vec<Word>),
    Store(Word, Expr),
    StoreUnlessCell(Word, Expr),
    Equal(Expr, Expr),
    QmEqual(Expr, Expr),
    Put(Expr, Vec<Expr>),
    Get(Expr, Vec<Word>),
    IfNonZero(Expr, Expr),
    Goto(Expr),
    At(Expr),
    Fail,
    AdvanceAp(Expr),
    Hint(Word, Vec<(Word, Expr)>, Vec<(Word, Expr)>),
    When(Expr, Block, Block),
    Each(Word, Expr, Block),
    Pad(Block),
    Do(Vec<Word>, Word, Vec<Expr>),
}

#[derive(Debug, Clone)]
pub(crate) struct Procedure {
    pub(crate) params: Vec<Word>,
    pub(crate) results: Vec<Word>,
    pub(crate) body: Block,
}

/// A hint in a description.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HintUse {
    /// Where it is.
    pub line: usize,
    /// The name that the VM knows.
    pub name: &'static str,
    /// The names of what it reads.
    pub inputs: Vec<&'static str>,
    /// The names of the cells that it writes.
    pub outputs: Vec<&'static str>,
}

/// Every operation, with the functions and procedures they use.
#[derive(Debug, Clone, Default)]
pub struct Descriptions {
    pub(crate) operations: BTreeMap<Word, Operation>,
    /// Alternatives by profile and operation.
    pub(crate) variants: BTreeMap<(Word, Word), Operation>,
    /// Operations outside the pinned inventory.
    pub(crate) extensions: BTreeSet<Word>,
    pub(crate) functions: BTreeMap<Word, (Vec<Word>, Expr)>,
    pub(crate) procedures: BTreeMap<Word, Procedure>,
    pub(crate) tags: BTreeMap<Word, BigUint>,
}

impl Descriptions {
    /// Reads descriptions from text. The expanded text is kept for the life of the process.
    pub fn read(text: &str) -> Result<Self, String> {
        parse(text)
    }

    /// Reads declarations from text and puts them in place of those with the same names.
    pub fn replace(&mut self, text: &str) -> Result<(), String> {
        let new = parse(text)?;
        self.extensions.extend(new.extensions);
        self.operations.extend(new.operations);
        self.functions.extend(new.functions);
        self.procedures.extend(new.procedures);
        Ok(())
    }

    /// The kinds of an operation's generic arguments: `T` a type, `n` an integer, `f` a function
    /// and `*` the rest.
    pub fn shape(&self, id: &str) -> Option<String> {
        let kind = |kind| match kind {
            GenericKind::Type => 'T',
            GenericKind::Integer => 'n',
            GenericKind::Function => 'f',
            GenericKind::Rest => '*',
        };
        Some(self.operations.get(id)?.generics.iter().map(|(k, _)| kind(*k)).collect())
    }

    /// A user type's id.
    pub fn tag(&self, name: &str) -> Option<&BigUint> {
        self.tags.get(name)
    }

    /// The same operations without the requirements on their generic arguments.
    #[must_use]
    pub fn without_requirements(&self) -> Self {
        let mut out = self.clone();
        for operation in out.operations.values_mut() {
            operation.clauses.retain(|(_, clause)| !matches!(clause, Clause::Need(..)));
        }
        out
    }

    /// Where an operation is described, and the lines of its branches with their labels.
    pub fn lines(&self, id: &str) -> Option<(usize, Vec<(usize, &'static str)>)> {
        let op = self.operations.get(id)?;
        Some((op.line, op.branches.iter().map(|b| (b.line, b.label)).collect()))
    }

    /// The number of an operation's branches. `None` if it depends on the generic arguments.
    pub fn branches(&self, id: &str) -> Option<usize> {
        let op = self.operations.get(id)?;
        op.branches.iter().all(|b| b.each.is_none()).then_some(op.branches.len())
    }

    /// The hints of all operations and procedures.
    pub fn hints(&self) -> Vec<HintUse> {
        fn walk(block: &Block, out: &mut Vec<HintUse>) {
            let names = |cells: &[(Word, Expr)]| cells.iter().map(|(name, _)| *name).collect();
            for (line, statement) in block {
                match statement {
                    Stmt::Hint(name, inputs, outputs) => out.push(HintUse {
                        line: *line,
                        name,
                        inputs: names(inputs),
                        outputs: names(outputs),
                    }),
                    Stmt::When(_, yes, no) => [yes, no].into_iter().for_each(|b| walk(b, out)),
                    Stmt::Each(_, _, body) | Stmt::Pad(body) => walk(body, out),
                    _ => {}
                }
            }
        }
        let mut out = Vec::new();
        for operation in self.operations.values().chain(self.variants.values()) {
            if let Body::Code(_, block) = &operation.body {
                walk(block, &mut out);
            }
        }
        self.procedures.values().for_each(|p| walk(&p.body, &mut out));
        out
    }

    /// The names of an operation's parameters, one entry per parameter, and the line of each.
    /// `None` if their number depends on the generic arguments.
    pub fn parameters(&self, id: &str) -> Option<Vec<(usize, ParameterName)>> {
        let mut out = Vec::new();
        for (line, clause) in &self.operations.get(id)?.clauses {
            let Clause::In(params) = clause else { continue };
            for param in params {
                let Param::Named { each: None, pattern, .. } = param else { return None };
                let name = match pattern {
                    Pattern::Whole(name, Mode::Buffer(_)) => ParameterName::Buffer(name),
                    Pattern::Whole(name, Mode::AllDeref | Mode::AllRaw) => {
                        ParameterName::Whole(name)
                    }
                    Pattern::Whole(name, _) => ParameterName::Cells(vec![name]),
                    Pattern::Cells(cells) => {
                        ParameterName::Cells(cells.iter().map(|(name, _)| *name).collect())
                    }
                };
                out.push((*line, name));
            }
        }
        Some(out)
    }

    /// The names of the cells that an operation gives, over all branches.
    pub fn results(&self, id: &str) -> Vec<&'static str> {
        fn walk(e: &Expr, out: &mut Vec<&'static str>) {
            match e {
                Expr::Name(name) => out.push(name),
                Expr::List(all) => all.iter().for_each(|e| walk(e, out)),
                _ => {}
            }
        }
        let mut out = Vec::new();
        let branches = self.operations.get(id).into_iter().flat_map(|op| &op.branches);
        branches.flat_map(|b| &b.outputs).for_each(|o| walk(&o.cells, &mut out));
        out
    }

    /// The names of an operation's generic arguments.
    pub fn generics(&self, id: &str) -> Option<Vec<&'static str>> {
        Some(self.operations.get(id)?.generics.iter().map(|(_, name)| *name).collect())
    }

    /// The described generic ids, with whether each is an extension.
    pub fn ids(&self) -> impl Iterator<Item = (&'static str, bool)> + '_ {
        self.operations.keys().map(|id| (*id, self.extensions.contains(id)))
    }
}

// Rows --------------------------------------------------------------------------------------------

fn fields(row: &str) -> Vec<&str> {
    let mut rest = row.trim_start();
    let mut out = Vec::new();
    while !rest.is_empty() {
        let (field, after) = match rest.strip_prefix('"') {
            Some(quoted) => quoted.split_once('"').unwrap_or((quoted, "")),
            None => rest.split_once(char::is_whitespace).unwrap_or((rest, "")),
        };
        out.push(field);
        rest = after.trim_start();
    }
    out
}

/// Replaces every `for` block by one copy of its body per row. Each line keeps the number it had.
pub fn expand(text: &str) -> Parsed<Vec<(usize, String)>> {
    let mut lines = text
        .lines()
        .enumerate()
        .map(|(n, line)| (n + 1, line.split_once('#').map_or(line, |(code, _)| code).trim_end()));
    let mut out = Vec::new();
    while let Some((number, line)) = lines.next() {
        let Some(head) = line.strip_prefix("for ") else {
            out.push((number, line.to_owned()));
            continue;
        };
        let mut head = head.to_owned();
        while head.ends_with(" in") || head.ends_with(';') {
            let (_, more) = lines.next().ok_or("unfinished rows")?;
            head.push(' ');
            head.push_str(more);
        }
        let (names, rows) = head
            .split_once(" in ")
            .ok_or_else(|| format!("line {number}: expected `in` after `for`"))?;
        let names: Vec<String> =
            names.split_whitespace().map(|name| format!("{{{name}}}")).collect();
        let mut body = Vec::new();
        loop {
            match lines.next() {
                None => return Err(format!("line {number}: `for` without `done`")),
                Some((_, "done")) => break,
                Some(line) => body.push(line),
            }
        }
        for row in rows.split(';') {
            let values = fields(row);
            if values.len() != names.len() {
                return Err(format!("line {number}: malformed row `{}`", row.trim()));
            }
            for (n, line) in &body {
                let mut line = (*line).to_owned();
                for (name, value) in names.iter().zip(&values) {
                    line = line.replace(name, value);
                }
                out.push((*n, line));
            }
        }
    }
    Ok(out)
}

// Tokens ------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum Lexeme {
    Word(Word),
    Int(BigInt),
    Text(Word),
    Tag(Word),
    Punct(Word),
    End,
}

#[derive(Debug, Clone)]
struct Token {
    line: usize,
    /// No space before it, as in `f(x)` and `p[k]`.
    glued: bool,
    lexeme: Lexeme,
}

const PUNCTUATION: [&str; 31] = [
    "->", "=>", ":=", "?=", "==", "!=", "<=", ">=", "&&", "||", "+", "-", "*", "/", "%", "^", "<",
    ">", "(", ")", "[", "]", ",", ":", ";", "=", "!", "?", "~", "&", ".",
];

fn tokens(line: usize, text: Word, nesting: &mut usize, out: &mut Vec<Token>) -> Parsed<()> {
    let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut rest = text;
    let mut glued = false;
    while let Some(first) = rest.chars().next() {
        if first.is_whitespace() {
            rest = rest.trim_start();
            glued = false;
            continue;
        }
        let word_end =
            |from: usize| rest[from..].find(|c| !is_word(c)).map_or(rest.len(), |end| from + end);
        let (lexeme, end) = if first.is_ascii_digit() {
            let end = word_end(0);
            let digits = &rest[..end];
            let number = match digits.strip_prefix("0x") {
                Some(hex) => BigInt::from_str_radix(hex, 16),
                None => BigInt::from_str_radix(digits, 10),
            };
            (Lexeme::Int(number.map_err(|e| format!("line {line}: {digits}: {e}"))?), end)
        } else if is_word(first) {
            let end = word_end(0);
            (Lexeme::Word(&rest[..end]), end)
        } else if first == '"' {
            let len = rest[1..].find('"').ok_or_else(|| format!("line {line}: open quote"))?;
            (Lexeme::Text(&rest[1..=len]), len + 2)
        } else if first == '$' {
            let end = word_end(1);
            (Lexeme::Tag(&rest[1..end]), end)
        } else if first == '@' {
            let end = word_end(1);
            (Lexeme::Text(&rest[..end]), end)
        } else {
            let p = PUNCTUATION
                .into_iter()
                .find(|p| rest.starts_with(p))
                .ok_or_else(|| format!("line {line}: unexpected `{first}`"))?;
            match p {
                "(" | "[" => *nesting += 1,
                ")" | "]" => *nesting = nesting.saturating_sub(1),
                _ => {}
            }
            (Lexeme::Punct(p), p.len())
        };
        out.push(Token { line, glued, lexeme });
        rest = &rest[end..];
        glued = true;
    }
    if *nesting == 0 {
        out.push(Token { line, glued: false, lexeme: Lexeme::End });
    }
    Ok(())
}

// Grammar -----------------------------------------------------------------------------------------

pub(super) struct Cursor {
    tokens: Vec<Token>,
    at: usize,
}

fn parse(text: &str) -> Parsed<Descriptions> {
    let mut c = Cursor::new(text)?;
    let mut out = Descriptions::default();
    while c.at < c.tokens.len() {
        c.declaration(&mut out)?;
    }
    Ok(out)
}

fn stream(text: &str) -> Parsed<Vec<Token>> {
    let lines = expand(text)?;
    let joined: String = lines.iter().flat_map(|(_, l)| [l.as_str(), "\n"]).collect();
    let kept: Word = Box::leak(joined.into_boxed_str());
    let mut stream = Vec::new();
    let mut nesting = 0;
    for ((number, _), line) in lines.iter().zip(kept.lines()) {
        tokens(*number, line, &mut nesting, &mut stream)?;
    }
    Ok(stream)
}

/// The binding strength of an operator, weakest first.
fn infix(p: Word) -> Option<(u8, Infix)> {
    Some(match p {
        "||" => (1, Infix::Or),
        "&&" => (2, Infix::And),
        "==" => (3, Infix::Eq),
        "!=" => (3, Infix::Ne),
        "<=" => (3, Infix::Le),
        ">=" => (3, Infix::Ge),
        "<" => (3, Infix::Lt),
        ">" => (3, Infix::Gt),
        "+" => (SUM, Infix::Add),
        "-" => (SUM, Infix::Sub),
        "*" => (5, Infix::Mul),
        "/" => (5, Infix::Div),
        "%" => (5, Infix::Rem),
        "^" => (POWER, Infix::Pow),
        _ => return None,
    })
}
const SUM: u8 = 4;
const POWER: u8 = 6;

impl Cursor {
    pub(super) fn new(text: &str) -> Parsed<Self> {
        Ok(Self { tokens: stream(text)?, at: 0 })
    }

    fn peek(&self) -> &Lexeme {
        self.tokens.get(self.at).map_or(&Lexeme::End, |t| &t.lexeme)
    }

    fn next(&mut self) -> Lexeme {
        let lexeme = self.peek().clone();
        self.at += 1;
        lexeme
    }

    pub(super) fn fail<T>(&self, expected: &str) -> Parsed<T> {
        let line = self.line();
        Err(format!("operations.sierra-ops:{line}: expected {expected}, found {:?}", self.peek()))
    }

    pub(super) fn line(&self) -> usize {
        self.tokens.get(self.at).or(self.tokens.last()).map_or(0, |t| t.line)
    }

    pub(super) fn skip(&mut self, p: Word) -> bool {
        let found = *self.peek() == Lexeme::Punct(p);
        self.at += usize::from(found);
        found
    }

    pub(super) fn keyword(&mut self, w: Word) -> bool {
        let found = *self.peek() == Lexeme::Word(w);
        self.at += usize::from(found);
        found
    }

    pub(super) fn expect(&mut self, p: Word) -> Parsed<()> {
        if self.skip(p) { Ok(()) } else { self.fail(p) }
    }

    pub(super) fn word(&mut self) -> Parsed<Word> {
        match *self.peek() {
            Lexeme::Word(w) => {
                self.at += 1;
                Ok(w)
            }
            _ => self.fail("a name"),
        }
    }

    /// `@Name`, or an empty label.
    pub(super) fn label(&mut self) -> Word {
        match *self.peek() {
            Lexeme::Text(s) if s.starts_with('@') => {
                self.at += 1;
                &s[1..]
            }
            _ => "",
        }
    }

    /// Skips line ends. False at the end of the text.
    pub(super) fn next_line(&mut self) -> bool {
        while self.at < self.tokens.len() && *self.peek() == Lexeme::End {
            self.at += 1;
        }
        self.at < self.tokens.len()
    }

    pub(super) fn commas<T>(
        &mut self,
        mut item: impl FnMut(&mut Self) -> Parsed<T>,
    ) -> Parsed<Vec<T>> {
        let mut out = vec![item(self)?];
        while self.skip(",") {
            out.push(item(self)?);
        }
        Ok(out)
    }

    fn enclosed<T>(
        &mut self,
        close: Word,
        item: impl FnMut(&mut Self) -> Parsed<T>,
    ) -> Parsed<Vec<T>> {
        if self.skip(close) {
            return Ok(vec![]);
        }
        let out = self.commas(item)?;
        self.expect(close)?;
        Ok(out)
    }

    pub(super) fn at_section_end(&self) -> bool {
        matches!(self.peek(), Lexeme::End | Lexeme::Punct(";" | ","))
    }

    fn sequence(&mut self) -> Parsed<Vec<Expr>> {
        let mut out = Vec::new();
        while !self.at_section_end() {
            out.push(self.expr()?);
        }
        Ok(out)
    }

    pub(super) fn expr(&mut self) -> Parsed<Expr> {
        self.binding(0)
    }

    /// An operand of a statement, where comparisons belong to the statement.
    fn operand(&mut self) -> Parsed<Expr> {
        self.binding(SUM)
    }

    fn binding(&mut self, weakest: u8) -> Parsed<Expr> {
        let mut left = self.prefix()?;
        while let Lexeme::Punct(p) = *self.peek()
            && let Some((strength, op)) = infix(p)
            && strength >= weakest
        {
            self.at += 1;
            let right = self.binding(strength + 1)?;
            left = Expr::Infix(op, Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn prefix(&mut self) -> Parsed<Expr> {
        let mut out = match self.next() {
            Lexeme::Punct("-") => return Ok(Expr::Negate(Box::new(self.binding(POWER)?))),
            Lexeme::Punct("!") => return Ok(Expr::Not(Box::new(self.prefix()?))),
            Lexeme::Punct("*") => return Ok(Expr::Splat(Box::new(self.prefix()?))),
            Lexeme::Punct("(") => {
                let e = self.expr()?;
                self.expect(")")?;
                e
            }
            Lexeme::Punct("[") => Expr::List(self.enclosed("]", Self::expr)?),
            Lexeme::Int(n) => Expr::Int(n),
            Lexeme::Text(s) => Expr::Text(s),
            Lexeme::Tag(s) => Expr::Tag(s),
            Lexeme::Word(w) if self.glued("(") => Expr::Call(w, self.enclosed(")", Self::expr)?),
            Lexeme::Word(w) => Expr::Name(w),
            _ => {
                self.at -= 1;
                return self.fail("an expression");
            }
        };
        while self.glued("[") {
            let index = self.expr()?;
            self.expect("]")?;
            out = Expr::Index(Box::new(out), Box::new(index));
        }
        Ok(out)
    }

    fn glued(&mut self, p: Word) -> bool {
        let found =
            self.tokens.get(self.at).is_some_and(|t| t.glued && t.lexeme == Lexeme::Punct(p));
        self.at += usize::from(found);
        found
    }

    fn declaration(&mut self, out: &mut Descriptions) -> Parsed<()> {
        if !self.next_line() {
            return Ok(());
        }
        let fresh = match self.word()? {
            "tag" => {
                let name = self.word()?;
                let mut digits = Vec::new();
                while let Lexeme::Int(n) = self.peek() {
                    digits.push(u32::try_from(n).map_err(|e| format!("tag {name}: {e}"))?);
                    self.at += 1;
                }
                out.tags.insert(name, BigUint::new(digits)).is_none()
            }
            "fn" => {
                let name = self.word()?;
                let params = self.names()?;
                self.expect("=")?;
                out.functions.insert(name, (params, self.expr()?)).is_none()
            }
            "def" => {
                let name = self.word()?;
                let params = self.names()?;
                let results = if self.skip("->") { self.commas(Self::word)? } else { vec![] };
                let body = self.block()?;
                self.end()?;
                out.procedures.insert(name, Procedure { params, results, body }).is_none()
            }
            "extension" => out.extensions.insert(self.word()?),
            "variant" => {
                let profile = self.word()?;
                self.next_line();
                if !self.keyword("op") {
                    return self.fail("an operation");
                }
                let (name, op) = self.operation()?;
                out.variants.insert((profile, name), op).is_none()
            }
            "op" => {
                let (name, op) = self.operation()?;
                out.operations.insert(name, op).is_none()
            }
            _ => {
                self.at -= 1;
                return self.fail("a declaration");
            }
        };
        if fresh { Ok(()) } else { self.fail("a new name before this point") }
    }

    fn end(&mut self) -> Parsed<()> {
        if self.keyword("end") { Ok(()) } else { self.fail("end") }
    }

    fn names(&mut self) -> Parsed<Vec<Word>> {
        if self.skip("(") { self.enclosed(")", Self::word) } else { Ok(vec![]) }
    }

    fn operation(&mut self) -> Parsed<(Word, Operation)> {
        let line = self.line();
        let name = self.word()?;
        self.expect("(")?;
        let generics = self.enclosed(")", |c| {
            if c.skip("&") {
                return Ok((GenericKind::Function, c.word()?));
            }
            if c.skip("*") {
                return Ok((GenericKind::Rest, c.word()?));
            }
            let w = c.word()?;
            let is_type = w.starts_with(|c: char| c.is_ascii_uppercase());
            Ok((if is_type { GenericKind::Type } else { GenericKind::Integer }, w))
        })?;
        let mut op = Operation {
            line,
            generics,
            clauses: vec![],
            branches: vec![],
            no_fallthrough: false,
            body: Body::Reuse,
        };
        while self.next_line() {
            match *self.peek() {
                Lexeme::Word(
                    w @ ("let" | "const" | "need" | "only" | "in" | "fact" | "nofall" | "out"
                    | "branch"),
                ) => {
                    self.at += 1;
                    self.clause(w, &mut op)?;
                }
                Lexeme::Word("code") => {
                    self.at += 1;
                    let guard = if self.keyword("if") { Some(self.expr()?) } else { None };
                    op.body = Body::Code(guard, self.block()?);
                    break;
                }
                Lexeme::Word("native") => {
                    self.at += 1;
                    op.body = Body::Native(self.word()?, self.sequence()?);
                    break;
                }
                _ => break,
            }
        }
        Ok((name, op))
    }

    fn clause(&mut self, word: Word, op: &mut Operation) -> Parsed<()> {
        let line = self.line();
        match word {
            "let" | "const" => {
                let name = self.word()?;
                self.expect("=")?;
                op.clauses.push((line, Clause::Let(name, self.expr()?)));
            }
            "need" => {
                let condition = self.expr()?;
                self.expect(",")?;
                op.clauses.push((line, Clause::Need(condition, self.expr()?)));
            }
            "only" => op.clauses.push((line, Clause::Only(self.expr()?))),
            "in" => op.clauses.push((line, Clause::In(self.commas(Self::param)?))),
            // Facts serve the Haskell facts walk only.
            "fact" => drop(self.sequence()?),
            "nofall" => op.no_fallthrough = true,
            "branch" => {
                let each = self.binder()?;
                op.branches.push(self.branch(each)?);
            }
            _ => op.branches.push(self.branch(None)?),
        }
        if *self.peek() == Lexeme::End { Ok(()) } else { self.fail("the end of the line") }
    }

    fn binder(&mut self) -> Parsed<Binder> {
        if !self.keyword("each") {
            return Ok(None);
        }
        let name = self.word()?;
        let list = self.expr()?;
        self.expect("=>")?;
        Ok(Some((name, list)))
    }

    fn param(&mut self) -> Parsed<Param> {
        if self.skip("*") {
            return Ok(Param::Unnamed(self.expr()?));
        }
        let cell = |c: &mut Self| {
            let name = c.word()?;
            let mode = match *c.peek() {
                Lexeme::Punct("?") => Mode::DerefOrImm,
                Lexeme::Punct("*") => Mode::AllDeref,
                Lexeme::Punct("~") => Mode::AllRaw,
                Lexeme::Punct("+") => {
                    c.at += 1;
                    return Ok((name, Mode::Buffer(c.prefix()?)));
                }
                _ => return Ok((name, Mode::Deref)),
            };
            c.at += 1;
            Ok((name, mode))
        };
        let each = self.binder()?;
        let pattern = if self.skip("[") {
            Pattern::Cells(self.enclosed("]", cell)?)
        } else {
            let (name, mode) = cell(self)?;
            Pattern::Whole(name, mode)
        };
        self.expect(":")?;
        Ok(Param::Named { each, pattern, ty: self.expr()? })
    }

    fn branch(&mut self, each: Binder) -> Parsed<Branch> {
        let line = self.line();
        let label = self.label();
        let outputs = if self.at_section_end() {
            vec![]
        } else {
            self.commas(|c| {
                let each = c.binder()?;
                let cells = c.expr()?;
                c.expect(":")?;
                Ok(Output { each, cells, ty: c.expr()?, reference: c.expr()? })
            })?
        };
        let zero = || vec![Expr::Int(BigInt::zero())];
        let mut out = Branch {
            line,
            each,
            label,
            outputs,
            ap: zero(),
            cost: zero(),
            new_vars: Expr::truth(false),
        };
        while self.skip(";") {
            match self.word()? {
                "ap" => out.ap = self.sequence()?,
                "cost" => out.cost = self.sequence()?,
                "newvars" => {
                    out.new_vars =
                        if self.at_section_end() { Expr::truth(true) } else { self.expr()? };
                }
                _ => return self.fail("ap, cost or newvars before this point"),
            }
        }
        Ok(out)
    }

    /// Statements up to a word that closes a block or starts a declaration.
    fn block(&mut self) -> Parsed<Block> {
        let mut out = Vec::new();
        while self.next_line() {
            if let Lexeme::Word(
                "end" | "else" | "op" | "fn" | "def" | "tag" | "variant" | "extension",
            ) = self.peek()
            {
                break;
            }
            out.push((self.line(), self.statement()?));
        }
        Ok(out)
    }

    fn statement(&mut self) -> Parsed<Stmt> {
        let start = self.at;
        let word = self.word()?;
        Ok(match word {
            "let" | "const" => {
                let name = self.word()?;
                self.expect("=")?;
                Stmt::Let(name, self.expr()?)
            }
            "put" => Stmt::Put(self.operand()?, self.commas(Self::operand)?),
            "get" => Stmt::Get(self.operand()?, self.commas(Self::word)?),
            "ifnz" => Stmt::IfNonZero(self.operand()?, self.operand()?),
            "goto" => Stmt::Goto(self.operand()?),
            "at" => Stmt::At(self.operand()?),
            "fail" => Stmt::Fail,
            "ap" => Stmt::AdvanceAp(self.expr()?),
            "hint" => {
                let named = |c: &mut Self| {
                    let name = c.word()?;
                    c.expect("=")?;
                    Ok((name, c.expr()?))
                };
                let name = self.word()?;
                self.expect("(")?;
                let inputs = self.enclosed(")", named)?;
                let outputs = if self.skip("->") { self.commas(named)? } else { vec![] };
                Stmt::Hint(name, inputs, outputs)
            }
            "when" => {
                let condition = self.expr()?;
                let yes = self.block()?;
                let no = if self.keyword("else") { self.block()? } else { vec![] };
                self.end()?;
                Stmt::When(condition, yes, no)
            }
            "each" => {
                let name = self.word()?;
                if !self.keyword("in") {
                    return self.fail("in");
                }
                let list = self.expr()?;
                let body = self.block()?;
                self.end()?;
                Stmt::Each(name, list, body)
            }
            "pad" => {
                let body = self.block()?;
                self.end()?;
                Stmt::Pad(body)
            }
            "do" => self.expansion(vec![])?,
            "qm31" => {
                let left = self.operand()?;
                self.expect("==")?;
                Stmt::QmEqual(left, self.operand()?)
            }
            _ => {
                self.at = start;
                self.assignment()?
            }
        })
    }

    fn expansion(&mut self, results: Vec<Word>) -> Parsed<Stmt> {
        match self.expr()? {
            Expr::Call(name, args) => Ok(Stmt::Do(results, name, args)),
            _ => self.fail("a procedure call before this point"),
        }
    }

    fn assignment(&mut self) -> Parsed<Stmt> {
        let mut targets = self.commas(Self::operand)?;
        if targets.len() == 1 && self.skip("==") {
            return Ok(Stmt::Equal(targets.remove(0), self.operand()?));
        }
        let names = targets
            .iter()
            .map(|t| if let Expr::Name(w) = t { Some(*w) } else { None })
            .collect::<Option<Vec<_>>>();
        let Some(names) = names else { return self.fail("names before this point") };
        if self.skip("=") {
            if self.keyword("tmp") {
                return Ok(Stmt::Allocate(names));
            }
            return if self.keyword("do") { self.expansion(names) } else { self.fail("tmp or do") };
        }
        let [name] = names[..] else { return self.fail("=") };
        if self.skip(":=") {
            Ok(Stmt::Store(name, self.operand()?))
        } else if self.skip("?=") {
            Ok(Stmt::StoreUnlessCell(name, self.operand()?))
        } else {
            self.fail("an assignment")
        }
    }
}
