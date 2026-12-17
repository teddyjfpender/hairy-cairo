//! A reader for the textual Sierra format printed by upstream's `Display for Program`.

use std::collections::HashMap;
use std::fmt;

use crate::program::{FunctionDecl, LibfuncDecl, Program, TypeDecl};

/// A line that does not fit the section it appears in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    /// 1-based line number.
    pub line: usize,
    /// What was expected.
    pub expected: &'static str,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: expected {}", self.line, self.expected)
    }
}

impl std::error::Error for ParseError {}

fn strip_comment(line: &str) -> &str {
    line.split_once("//").map_or(line, |(code, _)| code).trim()
}

fn declaration(body: &str, line: usize) -> Result<(&str, &str), ParseError> {
    let body = body.strip_suffix(';').ok_or(ParseError { line, expected: "`;`" })?;
    let (id, rhs) = body.split_once(" = ").ok_or(ParseError { line, expected: "` = `" })?;
    Ok((id.trim(), rhs.trim()))
}

fn is_label_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// `F3:` or `F3_B1:` on its own line names the next statement.
fn label(body: &str) -> Option<&str> {
    let name = body.strip_suffix(':')?;
    (!name.is_empty() && name.chars().all(is_label_char)).then_some(name)
}

/// A function declaration is the only line containing `@<label>(`, where the label is a statement
/// index or a label name; the id precedes the `@`. Statements may contain `@` (as in
/// `function_call<user@a::b>`), but never followed by a bare label and `(`.
fn function(body: &str) -> Option<(String, String)> {
    body.match_indices('@').find_map(|(at, _)| {
        let rest = &body[at + 1..];
        let len = rest.chars().take_while(|c| is_label_char(*c)).count();
        (len > 0 && rest[len..].starts_with('('))
            .then(|| (body[..at].trim().to_owned(), rest[..len].to_owned()))
    })
}

/// Parses the textual Sierra format into its sections.
pub fn parse(source: &str) -> Result<Program, ParseError> {
    let mut program = Program::default();
    let mut labels = HashMap::new();
    let mut pending = Vec::new();
    for (index, raw) in source.lines().enumerate() {
        let line = index + 1;
        let body = strip_comment(raw);
        if body.is_empty() {
            continue;
        }
        if let Some(rest) = body.strip_prefix("type ") {
            let (id, long_id) = declaration(rest, line)?;
            program.types.push(TypeDecl { id: id.to_owned(), long_id: long_id.to_owned() });
        } else if let Some(rest) = body.strip_prefix("libfunc ") {
            let (id, rhs) = declaration(rest, line)?;
            let generic_id = rhs.split(['<', ' ']).next().unwrap_or(rhs).to_owned();
            program.libfuncs.push(LibfuncDecl { id: id.to_owned(), generic_id });
        } else if let Some(name) = label(body) {
            labels.insert(name.to_owned(), program.statements.len());
        } else if let Some((id, entry)) = function(body) {
            pending.push((line, id, entry));
        } else {
            program.statements.push(body.to_owned());
        }
    }
    for (line, id, entry) in pending {
        let entry = match labels.get(&entry) {
            Some(index) => *index,
            None => entry.parse().map_err(|_| ParseError { line, expected: "a known label" })?,
        };
        program.functions.push(FunctionDecl { id, entry });
    }
    Ok(program)
}

#[cfg(test)]
mod tests {
    use super::parse;

    const SAMPLE: &str = "\
type felt252 = felt252 [storable: true, drop: true, dup: true, zero_sized: false];

libfunc felt252_add = felt252_add;
libfunc store_temp<felt252> = store_temp<felt252>;
libfunc function_call<user@demo::id> = function_call<user@demo::id>;

felt252_add([0], [1]) -> ([2]); // 0
store_temp<felt252>([2]) -> ([2]); // 1
function_call<user@demo::id>([2]) -> ([2]); // 2
return([2]); // 3

demo::add@0([0]: felt252, [1]: felt252) -> (felt252);
demo::id<(u32, u32)>@4([0]: felt252) -> (felt252);
";

    const LABELLED: &str = "\
libfunc felt252_add = felt252_add;

F0:
felt252_add([0], [1]) -> ([2]);
return([2]);
F1:
return([0]);

demo::add@F0([0]: felt252, [1]: felt252) -> (felt252);
demo::id@F1([0]: felt252) -> (felt252);
";

    #[test]
    fn resolves_labels() {
        let program = parse(LABELLED).unwrap();
        assert_eq!(program.statements.len(), 3);
        assert_eq!(program.functions[1].entry, 2);
    }

    #[test]
    fn splits_sections() {
        let program = parse(SAMPLE).unwrap();
        assert_eq!(program.types.len(), 1);
        assert_eq!(program.libfuncs[1].generic_id, "store_temp");
        assert_eq!(program.statements.len(), 4);
        assert_eq!(program.functions[0].id, "demo::add");
        assert_eq!(program.functions[0].entry, 0);
        assert_eq!(program.functions[1].id, "demo::id<(u32, u32)>");
        assert_eq!(program.functions[1].entry, 4);
    }
}
