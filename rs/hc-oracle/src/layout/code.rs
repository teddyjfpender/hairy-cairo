//! Fingerprints of code that decides how a value looks in storage.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use cairo_lang_defs::db::DefsGroup;
use cairo_lang_filesystem::db::FilesGroup;
use cairo_lang_filesystem::ids::{CrateId, CrateLongId, Directory, FileLongId, SmolStrId};
use cairo_lang_lowering::ids::ConcreteFunctionWithBodyId;
use cairo_lang_semantic::items::functions::{GenericFunctionId, ImplGenericFunctionId};
use cairo_lang_semantic::items::imp::ImplId;
use cairo_lang_semantic::items::trt::TraitSemantic;
use cairo_lang_semantic::{ConcreteTraitId, TypeId};
use cairo_lang_sierra::program::{GenericArg, Program};
use cairo_lang_sierra_generator::canonical_id_replacer::CanonicalReplacer;
use cairo_lang_sierra_generator::db::SierraGenGroup;
use cairo_lang_sierra_generator::replace_ids::SierraIdReplacer;
use cairo_lang_utils::Intern;
use cairo_lang_utils::ordered_hash_set::OrderedHashSet;
use hc_core::sha256_hex;
use salsa::Database;

use super::shape;

/// The Sierra of some functions of an impl with all that they call. Two impls with the same text do the same.
/// Names of types and functions are left out. `None` if the compiler has no Sierra for one of them.
pub(super) fn impl_code<'db>(
    db: &'db dyn Database,
    imp: ImplId<'db>,
    of: ConcreteTraitId<'db>,
    functions: &[&str],
) -> Option<String> {
    let mut bodies = vec![];
    for name in functions {
        let name = SmolStrId::from(db, *name);
        let function = db.trait_function_by_name(of.trait_id(db), name).ok()??;
        let function = GenericFunctionId::Impl(ImplGenericFunctionId { impl_id: imp, function });
        let concrete = function.concretize(db, vec![]);
        let body = concrete.get_concrete(db).body(db).ok()??;
        bodies.push(ConcreteFunctionWithBodyId::from_semantic(db, body));
    }
    let program = &db.get_sierra_program_for_functions(bodies).as_ref().ok()?.program;
    Some(sha256_hex(text(program).as_bytes()))
}

/// The program without any names.
fn text(program: &Program) -> String {
    let program = CanonicalReplacer::from_program(program).apply(program);
    let mut names: BTreeMap<String, usize> = BTreeMap::new();
    let mut out = String::new();
    let mut argument = |arg: &GenericArg, out: &mut String| {
        let _ = match arg {
            GenericArg::UserType(id) => {
                let next = names.len();
                write!(out, " name{}", names.entry(id.id.to_string()).or_insert(next))
            }
            GenericArg::Type(id) => write!(out, " type{}", id.id),
            GenericArg::Value(value) => write!(out, " {value}"),
            GenericArg::UserFunc(id) => write!(out, " function{}", id.id),
            GenericArg::Libfunc(id) => write!(out, " libfunc{}", id.id),
        };
    };
    for row in &program.type_declarations {
        let _ = write!(out, "\ntype {} {}", row.id.id, row.long_id.generic_id);
        row.long_id.generic_args.iter().for_each(|arg| argument(arg, &mut out));
    }
    for row in &program.libfunc_declarations {
        let _ = write!(out, "\nlibfunc {} {}", row.id.id, row.long_id.generic_id);
        row.long_id.generic_args.iter().for_each(|arg| argument(arg, &mut out));
    }
    for statement in &program.statements {
        let _ = write!(out, "\n{statement}");
    }
    for function in &program.funcs {
        let types = |list: &[cairo_lang_sierra::ids::ConcreteTypeId]| {
            list.iter().map(|id| id.id.to_string()).collect::<Vec<_>>().join(",")
        };
        let parameters: Vec<String> = function.params.iter().map(|p| p.id.id.to_string()).collect();
        let _ = write!(
            out,
            "\nfunction {} at {} ({}) ({}) -> {}",
            function.id.id,
            function.entry_point.0,
            parameters.join(","),
            types(&function.signature.param_types),
            types(&function.signature.ret_types),
        );
    }
    out
}

/// The packages of a type and of all types in it.
pub(super) fn packages<'db>(
    db: &'db dyn Database,
    ty: TypeId<'db>,
) -> OrderedHashSet<CrateId<'db>> {
    let types = shape::parts(db, ty, true).into_iter();
    types.filter_map(|ty| Some(ty.long(db).module_id(db)?.owning_crate(db))).collect()
}

/// The text of some packages and of all that they depend on. The core library is the same for all.
pub(super) fn package<'db>(
    db: &'db dyn Database,
    ids: impl IntoIterator<Item = CrateId<'db>>,
) -> Option<String> {
    let mut lines = BTreeSet::new();
    let (mut todo, mut seen): (Vec<_>, _) = (ids.into_iter().collect(), BTreeSet::new());
    while let Some(id) = todo.pop() {
        let name = id.long(db).name().long(db).to_string();
        let config = db.crate_config(id)?;
        if name == "core" || !seen.insert(format!("{:?}", id.long(db).clone().into_crate_input(db)))
        {
            continue;
        }
        lines.insert(format!("{name} {:?} {:?}", config.settings.edition, config.settings.cfg_set));
        for module in db.crate_modules(id) {
            let file = db.module_main_file(*module).ok()?;
            let FileLongId::OnDisk(path) = file.long(db) else { continue };
            let digest = sha256_hex(db.file_content(file)?.as_bytes());
            let Directory::Real(root) = &config.root else { return None };
            let path = path.strip_prefix(root).ok()?.display();
            lines.insert(format!("{name}/{path} {digest}"));
        }
        for (name, settings) in &config.settings.dependencies {
            let name = SmolStrId::from(db, name.as_str());
            let discriminator = settings.discriminator.clone();
            todo.push(CrateLongId::Real { name, discriminator }.intern(db));
        }
    }
    Some(sha256_hex(lines.into_iter().collect::<Vec<_>>().join("\n").as_bytes()))
}
