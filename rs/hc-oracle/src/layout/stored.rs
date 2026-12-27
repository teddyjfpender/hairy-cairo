//! How a value of a type looks in storage.
//!
//! The compiler finds the impl of `starknet::Store` for a type. For impls of the core library and for derived
//! ones this module knows the layout. For any other one it has only a fingerprint of the code.

use cairo_lang_defs::ids::{
    ImplDefId, LanguageElementId, ModuleId, NamedLanguageElementId, TopLevelLanguageElementId,
    TraitId,
};
use cairo_lang_filesystem::db::ext_as_virtual;
use cairo_lang_filesystem::ids::{FileLongId, SmolStrId};
use cairo_lang_semantic::corelib::{core_module, get_submodule};
use cairo_lang_semantic::items::enm::SemanticEnumEx;
use cairo_lang_semantic::items::imp::{ImplId, ImplLongId, ImplLookupContext, ImplLookupContextId};
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_semantic::items::structure::StructSemantic;
use cairo_lang_semantic::types::get_impl_at_context;
use cairo_lang_semantic::{
    ConcreteTraitId, ConcreteTraitLongId, ConcreteTypeId, GenericArgumentId, TypeId, TypeLongId,
};
use cairo_lang_syntax::node::TypedStablePtr;
use cairo_lang_syntax::node::helpers::QueryAttrs;
use cairo_lang_utils::Intern;
use salsa::Database;
use serde_json::{Value, json};

use super::rivals::Rivals;
use super::{code, shape};

/// Types that contain themselves would never end.
const DEPTH: usize = 40;

/// The item with this path in the core library.
fn core_trait<'db>(db: &'db dyn Database, path: &[&str]) -> Option<TraitId<'db>> {
    let (name, modules) = path.split_last()?;
    let mut at = core_module(db);
    for module in modules {
        at = get_submodule(db, at, SmolStrId::from(db, *module))?;
    }
    let item = db.module_item_by_name(at, SmolStrId::from(db, *name)).ok()??;
    let cairo_lang_defs::ids::ModuleItemId::Trait(id) = item else { return None };
    Some(id)
}

/// The numbers that a core type has in one felt, with the kind of number. A type with another kind of number
/// means something else, also if the numbers fit.
pub(super) fn number(path: &str) -> Option<(&'static str, String, String)> {
    let power = |n: u32| (num_bigint::BigInt::from(1) << n).to_string();
    let less = |n: u32| ((num_bigint::BigInt::from(1) << n) - 1u8).to_string();
    if let Some(name) = path.strip_prefix("core::integer::") {
        let bits: u32 = name.get(1..)?.parse().ok()?;
        return match name.get(..1)? {
            "u" if bits <= 128 => Some(("integer", "0".into(), less(bits))),
            "i" if bits <= 128 => {
                Some(("integer", format!("-{}", power(bits - 1)), less(bits - 1)))
            }
            _ => None,
        };
    }
    Some(match path {
        "core::felt252" => ("felt", String::new(), String::new()),
        "core::bool" => ("bool", "0".into(), "1".into()),
        "core::bytes_31::bytes31" => ("text", "0".into(), less(248)),
        "core::starknet::contract_address::ContractAddress" => {
            ("contract address", "0".into(), less(251))
        }
        "core::starknet::class_hash::ClassHash" => ("class hash", "0".into(), less(251)),
        "core::starknet::storage_access::StorageAddress" => {
            ("storage address", "0".into(), less(251))
        }
        "core::starknet::eth_address::EthAddress" => ("Ethereum address", "0".into(), less(160)),
        _ => return None,
    })
}

fn unknown(reason: impl Into<String>) -> Value {
    json!({ "kind": "unknown", "reason": reason.into() })
}

/// Finds impls as the code of one contract does.
pub(super) struct Types<'db> {
    pub(super) db: &'db dyn Database,
    contract: ModuleId<'db>,
    store: TraitId<'db>,
    packing: TraitId<'db>,
    hash: TraitId<'db>,
    hash_state: TraitId<'db>,
    /// The impls in all packages.
    rivals: Rivals<'db>,
}

impl<'db> Types<'db> {
    pub(super) fn new(db: &'db dyn Database, contract: ModuleId<'db>) -> Option<Self> {
        let access = |name| core_trait(db, &["starknet", "storage_access", name]);
        let (store, packing) = (access("Store")?, access("StorePacking")?);
        let hash = core_trait(db, &["hash", "Hash"])?;
        Some(Self {
            db,
            contract,
            store,
            packing,
            hash,
            rivals: Rivals::new(db, contract),
            hash_state: core_trait(db, &["hash", "HashStateTrait"])?,
        })
    }

    fn context(&self, module: ModuleId<'db>) -> ImplLookupContextId<'db> {
        ImplLookupContext::new(module, vec![], self.db).intern(self.db)
    }

    /// The impl that the code in `module` uses.
    fn find(
        &self,
        module: ModuleId<'db>,
        of: TraitId<'db>,
        args: Vec<GenericArgumentId<'db>>,
    ) -> Option<(ImplId<'db>, ConcreteTraitId<'db>)> {
        let wanted = ConcreteTraitLongId { trait_id: of, generic_args: args }.intern(self.db);
        let found = get_impl_at_context(self.db, self.context(module), wanted, None).ok()?;
        Some((found, wanted))
    }

    /// Another impl that any code can use to store this type.
    fn other_store(
        &self,
        ty: TypeId<'db>,
        chosen: ImplId<'db>,
        wanted: ConcreteTraitId<'db>,
    ) -> Option<String> {
        self.rivals.of(self.db, &[self.store, self.packing], ty, chosen, wanted)
    }

    /// The impl of `Store` for a type at a place in the code, if there is exactly one there and in the contract.
    fn store_impl(
        &self,
        module: ModuleId<'db>,
        ty: TypeId<'db>,
    ) -> Result<(ImplId<'db>, ConcreteTraitId<'db>), Value> {
        let find = |module| self.find(module, self.store, vec![GenericArgumentId::Type(ty)]);
        let found = match (find(module), find(self.contract)) {
            (Some(a), Some(b)) if a.0 == b.0 => Ok(a),
            (Some(_), Some(_)) => {
                Err(unknown("two modules use different impls of starknet::Store for it"))
            }
            (Some(one), None) | (None, Some(one)) => Ok(one),
            (None, None) => Err(unknown("the compiler finds no impl of starknet::Store for it")),
        };
        let (chosen, wanted) = found?;
        match self.other_store(ty, chosen, wanted) {
            Some(other) => Err(unknown(format!(
                "the source has a second impl of starknet::Store or StorePacking for it, {other}, and any code can use it"
            ))),
            None => Ok((chosen, wanted)),
        }
    }

    /// The layout of a type that the code in `module` puts into storage.
    pub(super) fn stored(&self, module: ModuleId<'db>, ty: TypeId<'db>, depth: usize) -> Value {
        let mut layout = if depth > DEPTH {
            unknown("the type is nested too deep")
        } else {
            match self.store_impl(module, ty) {
                Ok((imp, of)) => self.by_impl(ty, imp, of, depth + 1),
                Err(reason) => reason,
            }
        };
        layout["type"] = json!(ty.format(self.db));
        layout
    }

    fn by_impl(
        &self,
        ty: TypeId<'db>,
        imp: ImplId<'db>,
        of: ConcreteTraitId<'db>,
        depth: usize,
    ) -> Value {
        let db = self.db;
        let ImplLongId::Concrete(concrete) = imp.long(db) else {
            return unknown("the compiler made its impl of starknet::Store");
        };
        let def = concrete.impl_def_id(db);
        let path = def.full_path(db);
        let args = &concrete.long(db).generic_args;
        let own = |name: &str| path == format!("core::starknet::storage_access::{name}");
        let type_path = self.path(ty);
        if own("StoreFelt252") {
            return Self::value("core::felt252");
        }
        if own("ByteArrayStore") {
            return json!({ "kind": "byte_array" });
        }
        if own("TupleSize0Store") {
            return json!({ "kind": "struct", "members": [], "named": false });
        }
        if own("TupleNextStore") {
            return self.sequence(ty, depth);
        }
        if own("OptionStore") || own("ResultStore") {
            return self.variants(ty, depth, true);
        }
        if own("StoreUsingPacking") {
            return self.packed(ty, type_path.as_deref(), args, depth);
        }
        if self.derived(def, ty) {
            let mut layout = match ty.long(db) {
                TypeLongId::Concrete(ConcreteTypeId::Struct(_)) => self.members(ty, depth),
                _ => self.variants(ty, depth, false),
            };
            let spare = self.spare(ty, depth);
            if !spare.is_empty() {
                layout["spare"] = json!(spare);
            }
            return layout;
        }
        self.custom(ty, imp, of, def)
    }

    /// The type arguments that are in no member. Only the code around the type knows what it does with them: a buffer
    /// of felts can have values of this type.
    fn spare(&self, ty: TypeId<'db>, depth: usize) -> Vec<Value> {
        let db = self.db;
        let used = shape::inner(db, ty);
        let TypeLongId::Concrete(concrete) = ty.long(db) else { return vec![] };
        let args = concrete.generic_args(db);
        let spare = args.iter().filter_map(|argument| match argument {
            GenericArgumentId::Type(ty) if !used.contains(ty) => Some(*ty),
            _ => None,
        });
        spare
            .map(|ty| {
                let store = vec![GenericArgumentId::Type(ty)];
                let stored = self.find(self.contract, self.store, store).is_some();
                let layout = stored.then(|| self.stored(self.contract, ty, depth));
                json!({ "shape": shape::of(db, ty), "layout": layout })
            })
            .collect()
    }

    /// A type with an impl of its own.
    fn custom(
        &self,
        ty: TypeId<'db>,
        imp: ImplId<'db>,
        of: ConcreteTraitId<'db>,
        def: ImplDefId<'db>,
    ) -> Value {
        let functions = ["read", "write", "read_at_offset", "write_at_offset", "size"];
        // Code next to the type can use the cells too, if the value leads to them.
        let mut owners = code::packages(self.db, ty);
        owners.insert(def.parent_module(self.db).owning_crate(self.db));
        let shape = shape::of(self.db, ty);
        // The code has no names in it, so without the shape it says too little.
        let code = shape.as_ref().and_then(|_| code::impl_code(self.db, imp, of, &functions));
        json!({
            "kind": "custom", "impl": def.full_path(self.db), "code": code,
            "package": code::package(self.db, owners), "shape": shape,
        })
    }

    fn value(path: &str) -> Value {
        let Some((family, low, high)) = number(path) else { return unknown("no number type") };
        json!({ "kind": "value", "family": family, "low": low, "high": high })
    }

    fn path(&self, ty: TypeId<'db>) -> Option<String> {
        shape::path(self.db, ty)
    }

    fn packed(
        &self,
        ty: TypeId<'db>,
        path: Option<&str>,
        args: &[GenericArgumentId<'db>],
        depth: usize,
    ) -> Value {
        let db = self.db;
        let [
            GenericArgumentId::Type(_),
            GenericArgumentId::Type(inner),
            GenericArgumentId::Impl(packing),
            GenericArgumentId::Impl(store),
        ] = args
        else {
            return unknown("an unexpected form of StorePacking");
        };
        let ImplLongId::Concrete(concrete) = packing.long(db) else {
            return unknown("the compiler made its impl of StorePacking");
        };
        let def = concrete.impl_def_id(db);
        let packing_path = def.full_path(db);
        let core = packing_path.starts_with("core::");
        if let (true, Some(path)) = (core, path) {
            if number(path).is_some() {
                return Self::value(path);
            }
            if path == "core::integer::u256" {
                return json!({ "kind": "u256" });
            }
        }
        let of = |trait_id| {
            let args = vec![GenericArgumentId::Type(*inner)];
            ConcreteTraitLongId { trait_id, generic_args: args }.intern(db)
        };
        let mut below = match self.other_store(*inner, *store, of(self.store)) {
            Some(other) if !core => {
                unknown(format!("the source has a second impl of starknet::Store for it, {other}"))
            }
            _ => self.by_impl(*inner, *store, of(self.store), depth),
        };
        below["type"] = json!(inner.format(db));
        let same =
            ["StorePackingTuple1", "StorePackingFixedSizedArray0", "StorePackingFixedSizedArray1"];
        if core && same.iter().any(|name| packing_path.ends_with(name)) {
            let members = if packing_path.ends_with('0') { vec![] } else { vec![below] };
            let members: Vec<Value> =
                members.into_iter().map(|ty| json!({ "name": "0", "layout": ty })).collect();
            return json!({ "kind": "struct", "members": members, "named": false });
        }
        if core && packing_path.ends_with("StorePackingNonZero") {
            return json!({ "kind": "non_zero", "of": below });
        }
        let args = vec![GenericArgumentId::Type(ty), GenericArgumentId::Type(*inner)];
        let of = ConcreteTraitLongId { trait_id: self.packing, generic_args: args }.intern(db);
        let shape = shape::of(db, ty);
        let digest =
            shape.as_ref().and_then(|_| code::impl_code(db, *packing, of, &["pack", "unpack"]));
        json!({
            "kind": "packed", "impl": packing_path, "packed": below, "code": digest, "shape": shape,
        })
    }

    /// Whether `#[derive(starknet::Store)]` or `#[derive(Hash)]` on the type itself made this impl.
    fn derived(&self, def: ImplDefId<'db>, ty: TypeId<'db>) -> bool {
        let db = self.db;
        let file = def.stable_location(db).file_id(db);
        let parent = match file.long(db) {
            FileLongId::Virtual(file) => file.parent,
            FileLongId::External(id) => ext_as_virtual(db, *id).parent,
            FileLongId::OnDisk(_) => None,
        };
        let Some(origin) = parent else { return false };
        let place = match ty.long(db) {
            TypeLongId::Concrete(ConcreteTypeId::Struct(id)) => {
                id.struct_id(db).stable_location(db).span_in_file(db)
            }
            TypeLongId::Concrete(ConcreteTypeId::Enum(id)) => {
                id.enum_id(db).stable_location(db).span_in_file(db)
            }
            _ => return false,
        };
        // The file that a derive makes belongs to the text of the type.
        origin.file_id == place.file_id
            && origin.span.start <= place.span.start
            && place.span.end <= origin.span.end
    }

    fn members(&self, ty: TypeId<'db>, depth: usize) -> Value {
        let db = self.db;
        let TypeLongId::Concrete(ConcreteTypeId::Struct(id)) = ty.long(db) else {
            return unknown("not a struct");
        };
        let Ok(members) = db.concrete_struct_members(*id) else {
            return unknown("the compiler has no members for it");
        };
        let module = id.struct_id(db).parent_module(db);
        let members = members.iter().map(|(name, member)| {
            json!({ "name": name.long(db).to_string(), "layout": self.stored(module, member.ty, depth) })
        });
        json!({ "kind": "struct", "named": true, "members": members.collect::<Vec<_>>() })
    }

    /// A tuple or an array with a fixed size.
    fn sequence(&self, ty: TypeId<'db>, depth: usize) -> Value {
        let items = match ty.long(self.db) {
            TypeLongId::Tuple(items) => items.clone(),
            TypeLongId::FixedSizeArray { type_id, size } => {
                let count = size.to_int(self.db).and_then(|n| usize::try_from(n).ok());
                let Some(count) = count.filter(|n| *n <= 256) else {
                    return unknown("an array without a known size");
                };
                vec![*type_id; count]
            }
            _ => return unknown("not a tuple"),
        };
        let items = items.iter().enumerate().map(|(at, item)| {
            json!({ "name": at.to_string(), "layout": self.stored(self.contract, *item, depth) })
        });
        json!({ "kind": "struct", "named": false, "members": items.collect::<Vec<_>>() })
    }

    /// The variants with the number that stands for each of them in storage.
    fn variants(&self, ty: TypeId<'db>, depth: usize, core: bool) -> Value {
        let db = self.db;
        let TypeLongId::Concrete(ConcreteTypeId::Enum(id)) = ty.long(db) else {
            return unknown("not an enum");
        };
        let Ok(variants) = db.concrete_enum_variants(*id) else {
            return unknown("the compiler has no variants for it");
        };
        let module = if core { self.contract } else { id.enum_id(db).parent_module(db) };
        let mut default = false;
        let mut rows = vec![];
        for (at, variant) in variants.iter().enumerate() {
            let name = variant.id.name(db).long(db).to_string();
            // As `cairo-lang-starknet-2.22.0/src/plugin/derive/store.rs`: the default is 0, a variant before
            // it has one number more than its place, and one after it has its place.
            let number = if core {
                usize::from(name == "Some" || name == "Err")
            } else if variant.id.stable_ptr(db).lookup(db).has_attr(db, "default") {
                default = true;
                0
            } else {
                at + usize::from(!default)
            };
            let layout = self.stored(module, variant.ty, depth);
            rows.push(json!({ "name": name, "number": number, "layout": layout }));
        }
        json!({ "kind": "enum", "variants": rows })
    }

    /// The numbers that a key of a map adds to the hash, in their order.
    pub(super) fn key(&self, module: ModuleId<'db>, ty: TypeId<'db>) -> Value {
        let mut parts = vec![];
        self.key_parts(module, ty, "", &mut parts, 0);
        json!({ "type": ty.format(self.db), "parts": parts })
    }

    fn key_parts(
        &self,
        module: ModuleId<'db>,
        ty: TypeId<'db>,
        name: &str,
        out: &mut Vec<Value>,
        depth: usize,
    ) {
        let db = self.db;
        let mut add = |mut part: Value| {
            part["name"] = json!(name);
            part["type"] = json!(ty.format(db));
            out.push(part);
        };
        if depth > DEPTH {
            return add(unknown("the key is nested too deep"));
        }
        let state = TypeLongId::Concrete(ConcreteTypeId::Struct(match self.pedersen_state() {
            Some(id) => id,
            None => return add(unknown("no hash state in the core library")),
        }))
        .intern(db);
        let state = GenericArgumentId::Type(state);
        let Some((state_impl, _)) = self.find(module, self.hash_state, vec![state]) else {
            return add(unknown("no hash state in the core library"));
        };
        let args = || vec![GenericArgumentId::Type(ty), state, GenericArgumentId::Impl(state_impl)];
        let find = |module| self.find(module, self.hash, args());
        let (imp, of) = match (find(module), find(self.contract)) {
            (Some(a), Some(b)) if a.0 != b.0 => {
                return add(unknown("two modules use different impls of Hash for it"));
            }
            (Some(found), _) | (None, Some(found)) => found,
            (None, None) => return add(unknown("the compiler finds no impl of Hash for it")),
        };
        if let Some(other) = self.rivals.of(db, &[self.hash], ty, imp, of) {
            let why = format!(
                "the source has a second impl of Hash for it, {other}, and any code can use it"
            );
            return add(unknown(why));
        }
        let ImplLongId::Concrete(concrete) = imp.long(db) else {
            return add(unknown("the compiler made its impl of Hash"));
        };
        let def = concrete.impl_def_id(db);
        let path = def.full_path(db);
        let join = |inner: &str| {
            if name.is_empty() { inner.to_owned() } else { format!("{name}.{inner}") }
        };
        // A core type with a number type goes into the hash as this number.
        let known = self.path(ty).filter(|path| number(path).is_some());
        if let (true, Some(known)) = (path.starts_with("core::hash::"), known) {
            return add(Self::value(&known));
        }
        if path == "core::hash::TupleSize0Hash" || path == "core::hash::FixedSizedArray0Hash" {
            return;
        }
        if path == "core::hash::TupleNextHash" {
            let items = match ty.long(db) {
                TypeLongId::Tuple(items) => items.clone(),
                TypeLongId::FixedSizeArray { type_id, size } => {
                    let count =
                        size.to_int(db).and_then(|n| usize::try_from(n).ok()).unwrap_or(usize::MAX);
                    if count > 256 {
                        return add(unknown("an array without a known size"));
                    }
                    vec![*type_id; count]
                }
                _ => return add(unknown("not a tuple")),
            };
            for item in items {
                // A part of a tuple has no name of its own.
                self.key_parts(module, item, name, out, depth + 1);
            }
            return;
        }
        if self.derived(def, ty)
            && let TypeLongId::Concrete(ConcreteTypeId::Struct(id)) = ty.long(db)
            && let Ok(members) = db.concrete_struct_members(*id)
        {
            let module = id.struct_id(db).parent_module(db);
            for (inner, member) in members.iter() {
                self.key_parts(module, member.ty, &join(inner.long(db).as_str()), out, depth + 1);
            }
            return;
        }
        let shape = shape::of(db, ty);
        let code = shape.as_ref().and_then(|_| code::impl_code(db, imp, of, &["update_state"]));
        add(json!({ "kind": "custom", "impl": path, "shape": shape, "code": code }));
    }

    fn pedersen_state(&self) -> Option<cairo_lang_semantic::ConcreteStructId<'db>> {
        let db = self.db;
        let module = get_submodule(db, core_module(db), SmolStrId::from(db, "pedersen"))?;
        let item = db.module_item_by_name(module, SmolStrId::from(db, "HashState")).ok()??;
        let cairo_lang_defs::ids::ModuleItemId::Struct(struct_id) = item else { return None };
        let long =
            cairo_lang_semantic::types::ConcreteStructLongId { struct_id, generic_args: vec![] };
        Some(long.intern(db))
    }
}
