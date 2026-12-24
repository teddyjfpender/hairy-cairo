//! Read Sierra assembly directly into the compiler's program model.
//! Grammar and textual ID conventions: cairo-lang-sierra 2.22.0,
//! src/parser.lalrpop and src/ids.rs. Groups keep their original spelling:
//! monomorphised loop names can contain arbitrary nested token trees.
use num_bigint::{BigInt, BigUint};
use sha3::{Digest, Keccak256};
use std::collections::BTreeMap;

use crate::{
    BranchInfo, BranchTarget, Function, FunctionId, GenericArg, Invocation, LibfuncDeclaration,
    LibfuncId, LongId, SierraProgram, Statement, TypeDeclaration, TypeId, TypeInfo, VarId,
    parse_json,
};

type Parse<T> = Result<T, String>;

/// Accept either representation without depending on the file name.
pub fn read_program(bytes: &[u8]) -> Parse<SierraProgram> {
    let source = std::str::from_utf8(bytes)
        .map_err(|e| e.to_string())?
        .trim_start_matches('\u{feff}')
        .trim_start();
    if source.starts_with('{') {
        parse_json(source.as_bytes()).map_err(|e| e.to_string())
    } else {
        parse_text(source)
    }
}

#[derive(Debug)]
struct Token<'a> {
    text: &'a str,
    inner: Vec<Token<'a>>,
    line: usize,
}

impl Token<'_> {
    fn starts(&self, c: char) -> bool {
        self.text.starts_with(c)
    }
}

struct Lexer<'a> {
    remaining: &'a str,
    line: usize,
}

impl<'a> Lexer<'a> {
    fn scan(&mut self, end: Option<char>, depth: u16) -> Parse<Vec<Token<'a>>> {
        if depth > 256 {
            return Err("excessive nesting in Sierra text".into());
        }
        let mut tokens = Vec::new();
        while let Some(c) = self.remaining.chars().next() {
            let line = self.line;
            let start = self.remaining;
            self.remaining = &start[c.len_utf8()..];
            if Some(c) == end {
                return Ok(tokens);
            }
            if c.is_whitespace() {
                self.line += usize::from(c == '\n');
                continue;
            }
            let mut inner = Vec::new();
            match c {
                '(' | '[' | '{' | '<' => {
                    let close = match c {
                        '(' => ')',
                        '[' => ']',
                        '{' => '}',
                        _ => '>',
                    };
                    inner = self.scan(Some(close), depth + 1)?;
                }
                ')' | ']' | '}' | '>' => return Err(format!("line {line}: unexpected {c}")),
                '/' if start.starts_with("//") => {
                    self.remaining = start.trim_start_matches(|x| x != '\n');
                    continue;
                }
                ':' if start.starts_with("::") => self.remaining = &start[2..],
                '-' if start.starts_with("->") => self.remaining = &start[2..],
                _ if c.is_alphanumeric() || c == '_' => {
                    self.remaining = self
                        .remaining
                        .trim_start_matches(|x: char| x.is_alphanumeric() || x == '_');
                }
                _ => {}
            }
            tokens.push(Token { text: &start[..start.len() - self.remaining.len()], inner, line });
        }
        if let Some(last) = end {
            return Err(format!("line {}: missing {last}", self.line));
        }
        Ok(tokens)
    }
}

type Tokens<'a> = &'a [Token<'a>];

fn parts<'a>(t: Tokens<'a>, delimiter: &str) -> Parse<(Tokens<'a>, Tokens<'a>)> {
    let i = t
        .iter()
        .position(|x| x.text == delimiter)
        .ok_or_else(|| format!("expected {delimiter}"))?;
    Ok((&t[..i], &t[i + 1..]))
}

fn group(t: Tokens<'_>, c: char) -> Parse<Tokens<'_>> {
    if let [g] = t
        && g.starts(c)
    {
        Ok(&g.inner)
    } else {
        Err(format!("expected group starting with {c}"))
    }
}

fn items<'a, T>(t: Tokens<'a>, f: impl FnMut(Tokens<'a>) -> Parse<T>) -> Parse<Vec<T>> {
    let t = if let [start @ .., last] = t
        && last.text == ","
    {
        start
    } else {
        t
    };
    if t.is_empty() {
        return Ok(vec![]);
    }
    t.split(|w| w.text == ",").map(f).collect()
}

fn name(t: Tokens<'_>) -> Parse<String> {
    if t.is_empty() || t.iter().any(|token| matches!(token.text, "=" | ":" | ";" | "," | "->")) {
        return Err("expected an identifier".into());
    }
    Ok(t.iter().map(|token| token.text).collect())
}

fn basic(id: &str) -> bool {
    id.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && id.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn anonymous(t: Tokens<'_>) -> Option<&str> {
    let [token] = t else { return None };
    let [n] = &token.inner[..] else { return None };
    (token.starts('[') && n.text.bytes().all(|x| x.is_ascii_digit())).then_some(n.text)
}

fn identity<K: Ord + Copy>(
    table: &mut BTreeMap<K, String>,
    key: impl FnOnce(u64) -> K,
    t: Tokens<'_>,
) -> Parse<K> {
    if let Some(id) = anonymous(t) {
        return Ok(key(id.parse().map_err(|_| "id outside u64")?));
    }
    let label = name(t)?;
    let hash = label
        .bytes()
        .fold(0xcbf2_9ce4_8422_2325_u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3));
    let id = key(hash);
    if let Some(old) = table.get(&id) {
        if old != &label {
            return Err("ambiguous numeric ID".into());
        }
    } else {
        table.insert(id, label);
    }
    Ok(id)
}

fn generic_arg(p: &mut SierraProgram, t: Tokens<'_>) -> Parse<GenericArg> {
    if let [kind, at, rest @ ..] = t
        && at.text == "@"
    {
        return match kind.text {
            "lib" => Ok(GenericArg::Libfunc(identity(&mut p.libfunc_names, LibfuncId, rest)?)),
            "user" => Ok(GenericArg::UserFunc(identity(&mut p.function_names, FunctionId, rest)?)),
            "ut" => {
                let n = if let Some(s) = anonymous(rest) {
                    s.parse().map_err(|_| "invalid user type id")?
                } else {
                    let label = name(rest)?;
                    let mut bytes = Keccak256::digest(label.as_bytes());
                    bytes[0] &= 3;
                    let n = BigUint::from_bytes_be(&bytes);
                    p.user_type_names.insert(n.clone(), label);
                    n
                };
                Ok(GenericArg::UserType(n))
            }
            _ => Err("unknown generic argument qualifier".into()),
        };
    }
    if let Ok(n) = name(t)?.parse::<BigInt>() {
        return Ok(GenericArg::Value(n));
    }
    Ok(GenericArg::Type(identity(&mut p.type_names, TypeId, t)?))
}

fn long_id(p: &mut SierraProgram, t: Tokens<'_>) -> Parse<LongId> {
    let (lhs, args) = if let [g @ .., a] = t
        && a.starts('<')
    {
        (g, items(&a.inner, |arg| generic_arg(p, arg))?)
    } else {
        (t, vec![])
    };
    let generic = name(lhs)?;
    if !generic.split("::").all(basic) {
        return Err("invalid generic identifier".into());
    }
    Ok(LongId { generic, args })
}

fn type_info(properties: Tokens<'_>) -> Parse<TypeInfo> {
    let flags = items(properties, |a| {
        let [k, colon, v] = a else { return Err("expected type property".into()) };
        if colon.text != ":" {
            return Err("missing colon in type property".into());
        }
        Ok((k.text, v.text.parse::<bool>().map_err(|_| "expected boolean")?))
    })?;
    match flags.as_slice() {
        [("storable", s), ("drop", d), ("dup", u), ("zero_sized", z)] => {
            Ok(TypeInfo { storable: *s, droppable: *d, duplicatable: *u, zero_sized: *z })
        }
        _ => Err("expected storable, drop, dup, zero_sized".into()),
    }
}

type Labels = BTreeMap<String, usize>;

fn target(t: &Token<'_>, labels: &Labels) -> Parse<usize> {
    labels
        .get(t.text)
        .copied()
        .or_else(|| t.text.parse().ok())
        .ok_or_else(|| format!("unknown statement label {}", t.text))
}

fn variable(p: &mut SierraProgram, t: Tokens<'_>) -> Parse<VarId> {
    if anonymous(t).is_none() && !matches!(t,[w] if basic(w.text)) {
        return Err("expected a variable".into());
    }
    identity(&mut p.var_names, VarId, t)
}

fn vars(p: &mut SierraProgram, t: Tokens<'_>) -> Parse<Vec<VarId>> {
    items(group(t, '(')?, |arg| variable(p, arg))
}

fn function(p: &mut SierraProgram, t: Tokens<'_>, labels: &Labels) -> Parse<Function> {
    let (left, right) = parts(t, "@")?;
    let id = identity(&mut p.function_names, FunctionId, left)?;
    let [start, params, arrow, rets] = right else {
        return Err("expected a function signature".into());
    };
    if arrow.text != "->" {
        return Err("expected -> in function".into());
    }
    let params = items(group(std::slice::from_ref(params), '(')?, |param| {
        let (v, ty) = parts(param, ":")?;
        Ok((variable(p, v)?, identity(&mut p.type_names, TypeId, ty)?))
    })?;
    let ret_types = items(group(std::slice::from_ref(rets), '(')?, |ty| {
        identity(&mut p.type_names, TypeId, ty)
    })?;
    Ok(Function {
        id,
        entry: target(start, labels)?,
        param_types: params.iter().map(|x| x.1).collect(),
        ret_types,
        params,
    })
}

fn statement(p: &mut SierraProgram, t: Tokens<'_>, labels: &Labels) -> Parse<Statement> {
    if let [r, parens] = t
        && r.text == "return"
    {
        return Ok(Statement::Return(vars(p, std::slice::from_ref(parens))?));
    }
    let (head, branches) = if let [head @ .., arrow, result] = t
        && arrow.text == "->"
    {
        (
            head,
            vec![BranchInfo {
                target: BranchTarget::Fallthrough,
                results: vars(p, std::slice::from_ref(result))?,
            }],
        )
    } else if let [head @ .., block] = t
        && block.starts('{')
    {
        let mut branches = Vec::new();
        for pair in block.inner.chunks(2) {
            let [dest, vs] = pair else { return Err("incomplete branch".into()) };
            let target = if dest.text == "fallthrough" {
                BranchTarget::Fallthrough
            } else {
                BranchTarget::Statement(target(dest, labels)?)
            };
            branches.push(BranchInfo { target, results: vars(p, std::slice::from_ref(vs))? });
        }
        (head, branches)
    } else {
        return Err("expected return, -> or a branch block".into());
    };
    let [id @ .., parens] = head else { return Err("expected invocation".into()) };
    let libfunc = identity(&mut p.libfunc_names, LibfuncId, id)?;
    Ok(Statement::Invoke(Invocation {
        libfunc,
        args: vars(p, std::slice::from_ref(parens))?,
        branches,
    }))
}

fn declaration(p: &mut SierraProgram, t: Tokens<'_>, is_type: bool) -> Parse<()> {
    let (lhs, rhs) = parts(t, "=")?;
    if is_type {
        let (rhs, info) = if let [body @ .., last] = rhs
            && last.starts('[')
        {
            (body, Some(type_info(&last.inner)?))
        } else {
            (rhs, None)
        };
        let id = identity(&mut p.type_names, TypeId, lhs)?;
        let long = long_id(p, rhs)?;
        p.types.push(TypeDeclaration { id, long, info });
    } else {
        let id = identity(&mut p.libfunc_names, LibfuncId, lhs)?;
        let long = long_id(p, rhs)?;
        p.libfuncs.push(LibfuncDeclaration { id, long });
    }
    Ok(())
}

/// Parse statements after resolving the labels. The lexer groups delimiters
/// first so a semicolon inside an array name never ends a declaration.
pub fn parse_text(source: &str) -> Parse<SierraProgram> {
    let tokens = Lexer { remaining: source, line: 1 }.scan(None, 0)?;
    if tokens.is_empty() {
        return Err("empty Sierra input".into());
    }
    let mut p = SierraProgram::default();
    let mut labels = Labels::new();
    let mut pending = Vec::new();
    let mut functions = Vec::new();
    let mut phase = 0;
    let mut rest = tokens.as_slice();
    while let Some(first) = rest.first() {
        let line = first.line;
        if let [label, colon, tail @ ..] = rest
            && colon.text == ":"
        {
            if !basic(label.text)
                || phase > 2
                || labels.insert(label.text.to_owned(), pending.len()).is_some()
            {
                return Err(format!("line {line}: invalid or duplicate label"));
            }
            phase = 2;
            rest = tail;
            continue;
        }
        let (row, tail) = parts(rest, ";").map_err(|e| format!("line {line}: {e}"))?;
        rest = tail;
        let kind = match first.text {
            "type" => 0,
            "libfunc" => 1,
            _ if row.iter().any(|w| w.text == "@") => 3,
            _ => 2,
        };
        if row.is_empty() || kind < phase {
            return Err(format!("line {line}: misplaced Sierra record"));
        }
        phase = kind;
        match kind {
            0 | 1 => declaration(&mut p, &row[1..], kind == 0)
                .map_err(|e| format!("line {line}: {e}"))?,
            2 => pending.push(row),
            _ => functions.push(row),
        }
    }
    for row in pending {
        let stmt =
            statement(&mut p, row, &labels).map_err(|e| format!("line {}: {e}", row[0].line))?;
        p.statements.push(stmt);
    }
    for row in functions {
        let f = function(&mut p, row, &labels).map_err(|e| format!("line {}: {e}", row[0].line))?;
        p.functions.push(f);
    }
    Ok(p)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::render;

    #[test]
    fn names_numbers_and_nested_groups() -> Result<(), String> {
        let source = "
            type [40] = felt252; type [felt252; 2] = Struct<ut@Tuple, [40], [40]>;
            libfunc [8] = felt252_const<-99999999999999999999999999999>;
            libfunc again = jump;
            start: [8]() -> (x); // source location
            loop: again() { loop() later() }; later: return(x);
            demo::f[123-242]{a, b, }@start() -> ([40]);";
        let p = parse_text(source)?;
        assert_eq!(p.types[0].id, TypeId(40));
        let GenericArg::UserType(n) = &p.types[1].long.args[0] else {
            panic!("expected user type")
        };
        assert_eq!(
            n.to_string(),
            "1325343513152088812341467750635149026053683136611136091911357178651207272643"
        );
        let printed = render(&p);
        assert!(printed.contains("F0_B0:\nagain() { F0_B0() F0_B1() };"));
        assert_eq!(parse_text(&printed)?, p);
        Ok(())
    }

    #[test]
    fn rejects_invalid_assembly() {
        for text in [
            "",
            "L: return(); L: return();",
            "jump() { missing() };",
            "f@bad() -> ();",
            "return([1]); f@0() -> (); }",
            "type bad = Array<felt252;",
            "type [18446744073709551616] = felt252;",
            "return(x,,y);",
            "type rc = RangeCheck [storable: yes];",
            "return()",
        ] {
            assert!(parse_text(text).is_err(), "unexpectedly parsed {text}");
        }
    }
}
