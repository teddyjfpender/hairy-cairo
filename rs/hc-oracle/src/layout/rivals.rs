//! More than one impl of a trait for one type.
//!
//! An impl in a module of its own holds only where the code names it. So one part of a contract can pack a value in
//! one way and another part in another way, and the compiler has no objection.

use std::collections::HashMap;

use cairo_lang_defs::db::DefsGroup;
use cairo_lang_defs::ids::{
    GenericTypeId, ImplDefId, LanguageElementId, ModuleId, TopLevelLanguageElementId, TraitId,
};
use cairo_lang_filesystem::db::FilesGroup;
use cairo_lang_semantic::corelib::CorelibSemantic;
use cairo_lang_semantic::expr::inference::InferenceError;
use cairo_lang_semantic::items::imp::{ImplId, ImplLookupContext, ImplSemantic, UninferredImpl};
use cairo_lang_semantic::types::get_impl_at_context;
use cairo_lang_semantic::{ConcreteTraitId, GenericArgumentId, TypeId, TypeLongId};
use cairo_lang_starknet::contract::module_contract;
use salsa::Database;

use super::shape;

/// The impls of some traits outside of the core library, by the type that they are for.
pub(super) struct Rivals<'db> {
    by_type: HashMap<GenericTypeId<'db>, Vec<ImplDefId<'db>>>,
    /// Those for a parameter, a tuple or an array.
    any: Vec<ImplDefId<'db>>,
}

impl<'db> Rivals<'db> {
    /// `contract` is the one whose storage is read. What another contract has in its module is its own affair.
    pub(super) fn new(
        db: &'db dyn Database,
        contract: ModuleId<'db>,
        traits: &[TraitId<'db>],
    ) -> Self {
        let mut out = Self { by_type: HashMap::new(), any: vec![] };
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
                if !traits.contains(&of.trait_id(db)) {
                    continue;
                }
                let first = match of.generic_args(db).first() {
                    Some(GenericArgumentId::Type(ty)) => ty.long(db),
                    _ => continue,
                };
                match first {
                    TypeLongId::Concrete(ty) => {
                        out.by_type.entry(ty.generic_type(db)).or_default().push(*def);
                    }
                    _ => out.any.push(*def),
                }
            }
        }
        out
    }

    /// Another impl than `chosen` that some code can use for this type, or for a part of it.
    pub(super) fn of(
        &self,
        db: &'db dyn Database,
        ty: TypeId<'db>,
        chosen: ImplId<'db>,
        wanted: ConcreteTraitId<'db>,
    ) -> Option<String> {
        let parts = shape::parts(db, ty, false);
        let own = parts.iter().filter_map(|ty| match ty.long(db) {
            TypeLongId::Concrete(ty) => self.by_type.get(&ty.generic_type(db)),
            _ => None,
        });
        let mut seen = vec![];
        for def in own.flatten().chain(&self.any) {
            if seen.contains(&def) {
                continue;
            }
            seen.push(def);
            // Only this impl and what it needs, as in a module that names it.
            let owner = def.parent_module(db).owning_crate(db);
            let mut context = ImplLookupContext::new_from_crate(owner);
            context.inner_impls.insert(UninferredImpl::Def(*def));
            let other = match get_impl_at_context(db, context.intern(db), wanted, None) {
                Ok(found) => found != chosen,
                Err(InferenceError::Ambiguity(_)) => true,
                Err(_) => false,
            };
            if other {
                return Some(def.full_path(db));
            }
        }
        None
    }
}
