//! Syntax oracle for INV-SYN-3/4 (docs/spec/15-front-end.md §15.6).
//! Walk upstream's tree directly. The Haskell encoder consumes an independent AST.

use std::fmt::Write;
use std::io;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use cairo_lang_parser::utils::SimpleParserDatabase;
use cairo_lang_syntax::node::SyntaxNode;
use cairo_lang_syntax::node::kind::SyntaxKind as K;
use clap::Parser;

#[derive(Debug, Parser)]
#[command(version = hc_oracle::UPSTREAM_VERSION, about = "Print cairo-lang syntax trees for comparison with hc-front")]
struct Cli {
    /// Cairo sources, or - for stdin.
    #[arg(required = true)]
    sources: Vec<PathBuf>,
    /// Print one line per input, with ! in place of a rejected syntax tree.
    #[arg(long)]
    batch: bool,
}

// Keep the groupings the front end promises to preserve. In particular, a single
// parenthesized expression and a singleton tuple carry distinct node labels.
fn labelled(k: K) -> bool {
    matches!(
        k,
        K::SyntaxFile
            | K::Arg
            | K::ArgClauseNamed
            | K::ArgClauseUnnamed
            | K::ArgClauseFieldInitShorthand
            | K::ExprPath
            | K::ExprParenthesized
            | K::ExprUnary
            | K::ExprBinary
            | K::ExprListParenthesized
            | K::ExprFunctionCall
            | K::ExprStructCtorCall
            | K::ExprBlock
            | K::ExprMatch
            | K::MatchArm
            | K::ExprIf
            | K::ElseClause
            | K::ConditionLet
            | K::ConditionExpr
            | K::ExprLoop
            | K::ExprWhile
            | K::ExprFor
            | K::ExprErrorPropagate
            | K::ExprIndexed
            | K::ExprFixedSizeArray
            | K::FixedSizeArraySize
            | K::ExprClosure
            | K::StructArgSingle
            | K::StructArgTail
            | K::PatternIdentifier
            | K::PatternStruct
            | K::PatternTuple
            | K::PatternFixedSizeArray
            | K::PatternStructParamWithExpr
            | K::PatternEnum
            | K::StatementLet
            | K::StatementExpr
            | K::StatementContinue
            | K::StatementReturn
            | K::StatementBreak
            | K::StatementItem
            | K::Param
            | K::Member
            | K::Variant
            | K::Attribute
            | K::ItemModule
            | K::FunctionDeclaration
            | K::ItemConstant
            | K::FunctionWithBody
            | K::ItemExternFunction
            | K::ItemExternType
            | K::ItemTrait
            | K::TraitItemFunction
            | K::TraitItemType
            | K::TraitItemConstant
            | K::TraitItemImpl
            | K::ItemImpl
            | K::ItemImplAlias
            | K::ItemStruct
            | K::ItemEnum
            | K::ItemTypeAlias
            | K::ItemUse
            | K::UsePathLeaf
            | K::UsePathSingle
            | K::UsePathMulti
            | K::UsePathStar
            | K::GenericArgNamed
            | K::GenericArgUnnamed
            | K::GenericArgs
            | K::AssociatedItemConstraint
            | K::GenericParamType
            | K::GenericParamConst
            | K::GenericParamImplNamed
            | K::GenericParamImplAnonymous
            | K::GenericParamNegativeImpl
            | K::TokenTreeLeaf
            | K::ParenthesizedTokenTree
            | K::BracedTokenTree
            | K::BracketedTokenTree
            | K::ExprInlineMacro
            | K::ItemInlineMacro
            | K::ItemMacroDeclaration
            | K::MacroRule
            | K::MacroParam
            | K::MacroRepetition
            | K::ParenthesizedMacro
            | K::BracedMacro
            | K::BracketedMacro
    )
}

fn walk<'a>(
    db: &'a SimpleParserDatabase,
    node: SyntaxNode<'a>,
    operator: bool,
    out: &mut String,
) -> Result<()> {
    let k = node.kind(db);
    if k.is_terminal() {
        if operator
            || matches!(
                k,
                K::TerminalIdentifier
                    | K::TerminalLiteralNumber
                    | K::TerminalString
                    | K::TerminalShortString
                    | K::TerminalTrue
                    | K::TerminalFalse
                    | K::TerminalUnderscore
            )
        {
            let text = node.get_text_without_trivia(db).long(db);
            out.push(' ');
            out.push_str(&text.replace('\\', "\\\\").replace('\n', "\\n").replace('\r', "\\r"));
        }
        return Ok(());
    }

    let keep = labelled(k);
    if keep {
        if !out.is_empty() {
            out.push(' ');
        }
        write!(out, "({k:?}")?;
    }
    for child in node.get_children(db) {
        walk(db, *child, matches!(k, K::ExprUnary | K::ExprBinary), out)?;
    }
    if keep {
        out.push(')');
    }
    Ok(())
}

fn main() -> Result<()> {
    let cli = Cli::parse();
    for path in cli.sources {
        let source = if path == Path::new("-") {
            io::read_to_string(io::stdin())?
        } else {
            std::fs::read_to_string(&path).with_context(|| path.display().to_string())?
        };
        let db = SimpleParserDatabase::default();
        match db.parse_virtual(&source) {
            Ok(root) => {
                let mut dump = String::new();
                walk(&db, root, false, &mut dump)?;
                println!("{dump}");
            }
            Err(_) if cli.batch => println!("!"),
            Err(diags) => bail!("[INV-SYN-3] {}: {}", path.display(), diags.format(&db)),
        }
    }
    Ok(())
}
