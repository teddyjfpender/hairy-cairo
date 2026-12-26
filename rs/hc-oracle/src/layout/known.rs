//! All contracts in the source of a unit, also those that it does not build.
//!
//! A contract can be in a dependency that no target names, or behind a condition such as a feature that is off. Somebody
//! can have deployed it from another build, so it is not new in the next version.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use cairo_lang_defs::db::DefsGroup;
use cairo_lang_defs::ids::{ModuleId, TopLevelLanguageElementId};
use cairo_lang_filesystem::db::FilesGroup;
use cairo_lang_filesystem::ids::{CrateId, CrateInput, Directory, FileId, FileLongId};
use cairo_lang_parser::db::ParserGroup;
use cairo_lang_starknet::contract::find_contracts;
use cairo_lang_syntax::attribute::structured::{AttributeArgVariant, AttributeStructurize};
use cairo_lang_syntax::node::ast::{MaybeModuleBody, ModuleItem};
use cairo_lang_syntax::node::helpers::QueryAttrs;
use cairo_lang_syntax::node::{TypedSyntaxNode, ast};
use cairo_lang_utils::Intern;
use salsa::Database;

/// The attribute of a contract, and its name in old editions.
const ATTRIBUTES: [&str; 2] = ["starknet::contract", "contract"];
/// Files can name each other with `#[path]`, and that never ends.
const DEPTH: usize = 40;

/// The paths of the contracts in these crates. `a::b::*` stands for a module whose file nobody
/// reads.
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
    let config = db.crate_config(id);
    let root = config.and_then(|config| match &config.root {
        Directory::Real(root) => Some(root.clone()),
        Directory::Virtual { .. } => None,
    });
    let on_disk = |file: &FileId<'_>| match file.long(db) {
        FileLongId::OnDisk(path) => Some(path.clone()),
        _ => None,
    };
    let read = files.iter().map(|(path, _)| path.clone()).collect();
    let paths = files.iter().filter_map(|(_, file)| on_disk(file)).collect();
    let mut walk = Walk { db, root, read, paths, out };
    for (path, file) in files {
        walk.file(&path, file);
    }
}

/// Goes through the text of a crate.
struct Walk<'a, 'db> {
    db: &'db dyn Database,
    /// The directory of the crate.
    root: Option<PathBuf>,
    /// The modules and the files that the compiler reads.
    read: BTreeSet<String>,
    paths: BTreeSet<PathBuf>,
    out: &'a mut BTreeSet<String>,
}

impl<'db> Walk<'_, 'db> {
    fn file(&mut self, path: &str, file: FileId<'db>) {
        // After an error in the text, a contract can be missing.
        if self.db.file_syntax_diagnostics(file).check_error_free().is_err() {
            self.out.insert(format!("{path}::*"));
        }
        if let Ok(text) = self.db.file_module_syntax(file) {
            self.items(path, text.items(self.db).elements(self.db));
        }
    }

    fn items(&mut self, path: &str, list: impl Iterator<Item = ModuleItem<'db>>) {
        let db = self.db;
        for item in list {
            let ModuleItem::Module(module) = item else { continue };
            let name = module.name(db).as_syntax_node().get_text_without_trivia(db);
            let path = format!("{path}::{}", name.long(db));
            if ATTRIBUTES.iter().any(|name| module.has_attr(db, name)) {
                self.out.insert(path.clone());
            }
            match module.body(db) {
                MaybeModuleBody::Some(body) => self.items(&path, body.items(db).elements(db)),
                MaybeModuleBody::None(_) => self.other_file(&path, &module),
            }
        }
    }

    /// A module in a file of its own. If its condition is off, the compiler has not read it.
    fn other_file(&mut self, path: &str, module: &ast::ItemModule<'db>) {
        let place = self.place(path, module);
        if place.as_ref().is_some_and(|place| self.paths.contains(place)) {
            return;
        }
        // Scarb never sets `test` for a class, so nobody deployed what is only in there.
        let test = module.has_attr_with_arg(self.db, "cfg", "test");
        let deep = path.split("::").count() > DEPTH;
        if let Some(place) = place.filter(|place| !deep && !test && place.is_file()) {
            let file = FileLongId::OnDisk(place).intern(self.db);
            self.file(path, file);
        } else if !self.read.contains(path) {
            self.out.insert(format!("{path}::*"));
        }
    }

    /// The file of a module, as the compiler finds it.
    fn place(&self, path: &str, module: &ast::ItemModule<'db>) -> Option<PathBuf> {
        let db = self.db;
        let root: &Path = self.root.as_deref()?;
        let names: Vec<&str> = path.split("::").skip(1).collect();
        let (name, around) = names.split_last()?;
        let directory = |names: &[&str]| names.iter().fold(root.to_path_buf(), |at, n| at.join(n));
        let Some(attribute) = module.query_attr(db, "path").next() else {
            return Some(directory(around).join(format!("{name}.cairo")));
        };
        let attribute = attribute.structurize(db);
        let [argument] = &attribute.args[..] else { return None };
        let AttributeArgVariant::Unnamed(ast::Expr::String(text)) = &argument.variant else {
            return None;
        };
        // It starts at the file with the module.
        let around = around.split_last().map_or(&[][..], |(_, rest)| rest);
        Some(directory(around).join(text.string_value(db)?))
    }
}
