//! More than one impl of a trait for one type.
//!
//! An impl in a module of its own holds only where the code names it. So one part of a contract can pack a value in
//! one way and another part in another way, and the compiler has no objection.

use std::collections::{HashMap, HashSet};

use cairo_lang_defs::db::DefsGroup;
use cairo_lang_defs::ids::{
    GenericTypeId, ImplDefId, LanguageElementId, ModuleId, TopLevelLanguageElementId, TraitId,
};
use cairo_lang_filesystem::db::FilesGroup;
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::expr::inference::InferenceError;
use cairo_lang_semantic::items::imp::{ImplId, ImplLookupContext, ImplSemantic, UninferredImpl};
use cairo_lang_semantic::types::get_impl_at_context;
use cairo_lang_semantic::{ConcreteTraitId, GenericArgumentId, GenericParam, TypeId, TypeLongId};
use cairo_lang_starknet::contract::module_contract;
use salsa::Database;

use super::shape;

/// These have no code that matters for a value.
const MARKERS: [&str; 4] = [
    "core::traits::Copy",
    "core::traits::Drop",
    "core::traits::Destruct",
    "core::traits::PanicDestruct",
];

/// The impls of one trait, by the types in its arguments.
#[derive(Default)]
struct Impls<'db> {
    by_type: HashMap<GenericTypeId<'db>, Vec<ImplDefId<'db>>>,
    /// Those that name no type with a path, such as an impl for a parameter or a tuple.
    any: Vec<ImplDefId<'db>>,
    all: Vec<ImplDefId<'db>>,
}

/// All impls outside of the core library.
pub(super) struct Rivals<'db>(HashMap<TraitId<'db>, Impls<'db>>);

/// The types with a path in a type and its arguments.
fn heads<'db>(db: &'db dyn Database, ty: TypeId<'db>) -> HashSet<GenericTypeId<'db>> {
    let parts = shape::parts(db, ty, false).into_iter();
    let path = |ty: TypeId<'db>| match ty.long(db) {
        TypeLongId::Concrete(ty) => Some(ty.generic_type(db)),
        _ => None,
    };
    parts.filter_map(path).collect()
}

impl<'db> Rivals<'db> {
    /// `contract` is the one whose storage is read. What another contract has in its module is its own affair.
    pub(super) fn new(db: &'db dyn Database, contract: ModuleId<'db>) -> Self {
        let mut out: HashMap<TraitId<'db>, Impls<'db>> = HashMap::new();
        let foreign = |module: &ModuleId<'db>| {
            let mut at = *module;
            while let ModuleId::Submodule(id) = at {
                if at != contract && module_contract(db, at).is_some() {
                    return true;
                }
                at = id.parent_module(db);
            }
            false
        };
        let core = db.core_crate();
        let crates = db.crates().iter().filter(|id| **id != core);
        for module in crates.flat_map(|id| db.crate_modules(*id)).filter(|m| !foreign(m)) {
            for def in db.module_impls_ids(*module).into_iter().flatten() {
                // An impl with an error is an error of the project.
                let Ok(of) = db.impl_def_concrete_trait(*def) else { continue };
                let types = of.generic_args(db).iter().filter_map(|argument| match argument {
                    GenericArgumentId::Type(ty) => Some(*ty),
                    _ => None,
                });
                let heads: HashSet<_> = types.flat_map(|ty| heads(db, ty)).collect();
                let impls = out.entry(of.trait_id(db)).or_default();
                impls.all.push(*def);
                if heads.is_empty() {
                    impls.any.push(*def);
                }
                for head in heads {
                    impls.by_type.entry(head).or_default().push(*def);
                }
            }
        }
        Self(out)
    }

    /// The impls of a trait that can have to do with these types.
    fn near(&self, of: TraitId<'db>, heads: &HashSet<GenericTypeId<'db>>) -> Vec<ImplDefId<'db>> {
        let Some(impls) = self.0.get(&of) else { return vec![] };
        let own = heads.iter().filter_map(|head| impls.by_type.get(head)).flatten();
        own.chain(&impls.any).copied().collect()
    }

    /// An impl with all impls of the traits that its parameters need, and of those that these need. Any module can name
    /// each of them, and they can be for other types, such as the type of a member.
    fn with_helpers(&self, db: &'db dyn Database, first: ImplDefId<'db>) -> Vec<ImplDefId<'db>> {
        let (mut out, mut at) = (vec![first], 0);
        let mut seen: HashSet<TraitId<'db>> = HashSet::new();
        while let Some(def) = out.get(at).copied() {
            at += 1;
            for param in db.impl_def_generic_params(def).into_iter().flatten() {
                let GenericParam::Impl(param) = param else { continue };
                let Ok(of) = param.concrete_trait else { continue };
                let of = of.trait_id(db);
                if seen.insert(of) && !MARKERS.contains(&of.full_path(db).as_str()) {
                    let more = self.0.get(&of).into_iter().flat_map(|impls| &impls.all);
                    out.extend(more.copied().filter(|def| *def != first));
                }
            }
        }
        out
    }

    /// Another impl than `chosen` that some code can use for this type, or for a part of it. `traits` are the ones
    /// whose impls decide about it.
    pub(super) fn of(
        &self,
        db: &'db dyn Database,
        traits: &[TraitId<'db>],
        ty: TypeId<'db>,
        chosen: ImplId<'db>,
        wanted: ConcreteTraitId<'db>,
    ) -> Option<String> {
        let heads = heads(db, ty);
        let mut seen = HashSet::new();
        for def in traits.iter().flat_map(|of| self.near(*of, &heads)) {
            if !seen.insert(def) {
                continue;
            }
            // Only this impl and what it needs, as in a module that names it.
            let owner = def.parent_module(db).owning_crate(db);
            let mut context = ImplLookupContext::new_from_crate(owner);
            let needed = self.with_helpers(db, def);
            context.inner_impls.extend(needed.into_iter().map(UninferredImpl::Def));
            let other = match get_impl_at_context(db, context.intern(db), wanted, None) {
                Ok(found) => found != chosen,
                Err(InferenceError::NoImplsFound(_) | InferenceError::NoNegativeImplsFound(_)) => {
                    false
                }
                // Such as two impls that fit.
                Err(_) => true,
            };
            if other {
                return Some(def.full_path(db));
            }
        }
        None
    }
}
