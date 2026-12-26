//! Whether the errors of a source can touch the layout of its storage.

use cairo_lang_defs::db::DefsGroup;
use cairo_lang_defs::ids::ModuleId;
use cairo_lang_diagnostics::{DiagnosticEntry, Diagnostics, Severity};
use cairo_lang_filesystem::db::FilesGroup;
use cairo_lang_filesystem::ids::{CrateId, SpanInFile};
use cairo_lang_lowering::db::LoweringGroup;
use cairo_lang_parser::db::ParserGroup;
use cairo_lang_semantic::db::SemanticGroup;
use cairo_lang_syntax::node::kind::SyntaxKind;
use cairo_lang_utils::Intern;
use salsa::Database;

/// Whether each error is in the body of a function, or in a `use` that names one item.
///
/// No type has its members in such a place. A name that a broken `use` would bring stays unknown, and so does each
/// type that needs it. A `use` with a `*` is different, because the name can then come from another place.
pub(super) fn harmless(
    db: &dyn Database,
    crates: &[cairo_lang_filesystem::ids::CrateInput],
) -> bool {
    crates.iter().all(|input| {
        let id: CrateId<'_> = input.clone().into_crate_long_id(db).intern(db);
        let file = db.module_main_file(ModuleId::CrateRoot(id));
        file.is_ok_and(|file| db.file_content(file).is_some())
            && db.crate_modules(id).iter().all(|module| module_harmless(db, *module))
    })
}

fn module_harmless<'db>(db: &'db dyn Database, module: ModuleId<'db>) -> bool {
    let Ok(files) = db.module_files(module) else { return false };
    let Ok(semantic) = db.module_semantic_diagnostics(module) else { return false };
    let Ok(lowering) = db.module_lowering_diagnostics(module) else { return false };
    // After an error in the syntax, nobody knows where a body ends.
    files.iter().all(|file| !db.file_syntax_diagnostics(*file).has_errors())
        && all_inside(db, &semantic)
        && all_inside(db, &lowering)
}

fn all_inside<'db, T: DiagnosticEntry<'db> + salsa::SalsaValue>(
    db: &'db dyn Database,
    group: &Diagnostics<'db, T>,
) -> bool {
    let errors =
        group.get_all().into_iter().filter(|entry| matches!(entry.severity(), Severity::Error));
    errors.map(|entry| entry.location(db)).all(|place| inside(db, place))
}

fn inside<'db>(db: &'db dyn Database, place: SpanInFile<'db>) -> bool {
    let Ok(root) = db.file_syntax(place.file_id) else { return false };
    let mut below = root.lookup_offset(db, place.span.start);
    loop {
        let Some(node) = below.parent(db) else { return false };
        let covers =
            below.span(db).start <= place.span.start && place.span.end <= below.span(db).end;
        match node.kind(db) {
            SyntaxKind::FunctionWithBody | SyntaxKind::TraitItemFunction => {
                return covers && below.kind(db) == SyntaxKind::ExprBlock;
            }
            SyntaxKind::ItemUse => return covers && !has_star(db, node),
            _ => below = node,
        }
    }
}

fn has_star<'db>(db: &'db dyn Database, node: cairo_lang_syntax::node::SyntaxNode<'db>) -> bool {
    node.descendants(db).any(|node| node.kind(db) == SyntaxKind::UsePathStar)
}
