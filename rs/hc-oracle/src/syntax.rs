//! Syntax trees of Cairo source files (`hc-meta/syntax/v1`), for `hc advise`.
//!
//! The tree comes from the pinned upstream parser, and nothing is added to it. One node is
//! `[kind, start, end, children]`: `kind` indexes `kinds`, `start` and `end` are byte offsets
//! without the white space and comments around the node, and `children` is a number. Nodes come in
//! preorder. Nodes without text are left out.

use std::collections::BTreeMap;
use std::path::PathBuf;

use anyhow::{Context, Result};
use cairo_lang_parser::utils::SimpleParserDatabase;
use cairo_lang_syntax::node::SyntaxNode;
use cairo_lang_syntax::node::kind::SyntaxKind;
use serde::Serialize;
use serde_json::{Value, json};

/// Format tag of [`syntax`].
pub const SYNTAX_FORMAT: &str = "hc-meta/syntax/v1";

type Row = (usize, u32, u32, usize);

#[derive(Default)]
struct Kinds {
    index: BTreeMap<String, usize>,
    names: Vec<String>,
}

impl Kinds {
    fn add(&mut self, kind: SyntaxKind) -> usize {
        *self.index.entry(format!("{kind:?}")).or_insert_with_key(|name| {
            self.names.push(name.clone());
            self.names.len() - 1
        })
    }
}

#[derive(Debug, Serialize)]
struct File {
    /// The parser reported an error, so parts can be missing.
    broken: bool,
    nodes: Vec<Row>,
}

fn visit<'a>(
    db: &'a SimpleParserDatabase,
    node: SyntaxNode<'a>,
    kinds: &mut Kinds,
    out: &mut Vec<Row>,
) -> bool {
    let kind = node.kind(db);
    let span = node.span_without_trivia(db);
    if span.start >= span.end {
        return false;
    }
    let at = out.len();
    out.push((kinds.add(kind), span.start.as_u32(), span.end.as_u32(), 0));
    if !kind.is_terminal() {
        out[at].3 =
            node.get_children(db).iter().filter(|&&child| visit(db, child, kinds, out)).count();
    }
    true
}

fn file(source: &str, kinds: &mut Kinds) -> File {
    let db = SimpleParserDatabase::default();
    let (root, diagnostics) = db.parse_virtual_with_diagnostics(source);
    let mut nodes = Vec::new();
    visit(&db, root, kinds, &mut nodes);
    File { broken: diagnostics.check_error_free().is_err(), nodes }
}

/// The syntax trees of the files, in the order of `paths`.
pub fn syntax(paths: &[PathBuf]) -> Result<Value> {
    let mut kinds = Kinds::default();
    let files = paths
        .iter()
        .map(|path| {
            let source = std::fs::read_to_string(path)
                .with_context(|| format!("reading {}", path.display()))?;
            Ok(file(&source, &mut kinds))
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(json!({ "format": SYNTAX_FORMAT, "kinds": kinds.names, "files": files }))
}

#[cfg(test)]
mod tests {
    use super::{Kinds, file};

    #[test]
    fn writes_a_preorder_tree_without_trivia() {
        let source = "// note\nfn f() {\n    g(1) // call\n}\n";
        let mut kinds = Kinds::default();
        let out = file(source, &mut kinds);
        assert!(!out.broken);
        let call = out.nodes.iter().find(|row| kinds.names[row.0] == "ExprFunctionCall");
        let &(_, start, end, children) = call.expect("a call");
        assert_eq!((&source[start as usize..end as usize], children), ("g(1)", 2));
        // Every node but the root is the child of one node.
        assert_eq!(out.nodes.iter().map(|row| row.3).sum::<usize>(), out.nodes.len() - 1);
        assert!(file("fn (", &mut kinds).broken);
    }
}
