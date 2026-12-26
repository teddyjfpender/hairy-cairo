//! All contracts in the source of a unit, also those that it does not build.
//!
//! A contract can be in a dependency that no target names, or behind a condition such as a feature that is off. Somebody
//! can have deployed it from another build, so it is not new in the next version.

use std::collections::BTreeSet;

use cairo_lang_defs::db::DefsGroup;
use cairo_lang_defs::ids::{ModuleId, TopLevelLanguageElementId};
use cairo_lang_filesystem::db::FilesGroup;
use cairo_lang_filesystem::ids::{CrateId, CrateInput};
use cairo_lang_parser::db::ParserGroup;
use cairo_lang_starknet::contract::find_contracts;
use cairo_lang_syntax::node::ast::{MaybeModuleBody, ModuleItem};
use cairo_lang_syntax::node::helpers::QueryAttrs;
use cairo_lang_syntax::node::{TypedSyntaxNode, ast};
use salsa::Database;

/// The attribute of a contract, and its name in old editions.
const ATTRIBUTES: [&str; 2] = ["starknet::contract", "contract"];

/// The paths of the contracts in these crates. `a::b::*` stands for a module whose file the compiler does not read.
pub(super) fn contracts(db: &dyn Database, crates: &[CrateInput]) -> BTreeSet<String> {
    let ids = CrateInput::into_crate_ids(db, crates.to_vec());
    let built = find_contracts(db, &ids);
    let mut out: BTreeSet<String> = built.iter().map(|c| c.submodule_id.full_path(db)).collect();
    for id in ids {
        written(db, id, &mut out);
    }
    out
}

/// The contracts in the text of a crate, whatever their conditions say.
fn written(db: &dyn Database, id: CrateId<'_>, out: &mut BTreeSet<String>) {
    let mut files = vec![];
    for module in db.crate_modules(id) {
        // The body of another module is in the text of the one around it.
        let own = match module {
            ModuleId::CrateRoot(_) => true,
            ModuleId::Submodule(id) => !db.is_submodule_inline(*id),
            ModuleId::MacroCall { .. } => false,
        };
        let file = db.module_main_file(*module).ok().filter(|_| own);
        if let Some(file) = file.filter(|file| db.file_content(*file).is_some()) {
            files.push((module.full_path(db), file));
        }
    }
    let read: BTreeSet<&str> = files.iter().map(|(path, _)| path.as_str()).collect();
    for (path, file) in &files {
        match db.file_module_syntax(*file) {
            Ok(file) => items(db, path, file.items(db).elements(db), &read, out),
            Err(_) => {
                out.insert(format!("{path}::*"));
            }
        }
    }
}

fn items<'db>(
    db: &'db dyn Database,
    path: &str,
    list: impl Iterator<Item = ModuleItem<'db>>,
    read: &BTreeSet<&str>,
    out: &mut BTreeSet<String>,
) {
    for item in list {
        let ModuleItem::Module(module) = item else { continue };
        let module: ast::ItemModule<'db> = module;
        let name = module.name(db).as_syntax_node().get_text_without_trivia(db);
        let path = format!("{path}::{}", name.long(db));
        if ATTRIBUTES.iter().any(|name| module.has_attr(db, name)) {
            out.insert(path.clone());
        }
        match module.body(db) {
            MaybeModuleBody::Some(body) => {
                items(db, &path, body.items(db).elements(db), read, out);
            }
            MaybeModuleBody::None(_) if !read.contains(path.as_str()) => {
                out.insert(format!("{path}::*"));
            }
            MaybeModuleBody::None(_) => {}
        }
    }
}
