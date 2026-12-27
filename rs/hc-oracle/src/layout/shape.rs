//! The structure of a type with all names of its members, also where they do not matter for `Store`.
//!
//! The fingerprint of code has no names. So two versions of a type with equal code can mean different things: a member
//! `a` can be where `b` was. The shape has these names, also of the types inside of an `Array` or a `Box`.

use std::collections::{HashMap, HashSet};

use cairo_lang_defs::ids::{NamedLanguageElementId, TopLevelLanguageElementId};
use cairo_lang_semantic::items::constant::ConstValue;
use cairo_lang_semantic::items::enm::SemanticEnumEx;
use cairo_lang_semantic::items::structure::StructSemantic;
use cairo_lang_semantic::{ConcreteTypeId, GenericArgumentId, TypeId, TypeLongId};
use salsa::Database;
use serde_json::{Value, json};

use super::stored::number;

/// Types to look at in one type.
const MOST: usize = 1000;

/// The path of a type that has one.
pub(super) fn path<'db>(db: &'db dyn Database, ty: TypeId<'db>) -> Option<String> {
    let TypeLongId::Concrete(concrete) = ty.long(db) else { return None };
    Some(concrete.generic_type(db).full_path(db))
}

/// The shape of a type. `None` if a part of it has a form that this module does not know.
pub(super) fn of<'db>(db: &'db dyn Database, ty: TypeId<'db>) -> Option<Value> {
    Shapes { db, seen: HashMap::new() }.of(ty)
}

/// A type with all types in its arguments and items, and if `members` in its members and variants too.
pub(super) fn parts<'db>(
    db: &'db dyn Database,
    ty: TypeId<'db>,
    members: bool,
) -> Vec<TypeId<'db>> {
    let (mut out, mut at) = (vec![ty], 0);
    let mut seen = HashSet::from([ty]);
    while let Some(ty) = out.get(at).copied() {
        at += 1;
        let mut next = vec![];
        match ty.long(db) {
            TypeLongId::Concrete(concrete) => {
                next.extend(concrete.generic_args(db).iter().filter_map(
                    |argument| match argument {
                        GenericArgumentId::Type(ty) => Some(*ty),
                        _ => None,
                    },
                ));
                match concrete {
                    _ if !members => {}
                    ConcreteTypeId::Struct(id) => {
                        let members = db.concrete_struct_members(*id).into_iter();
                        next.extend(members.flat_map(|list| list.values()).map(|m| m.ty));
                    }
                    ConcreteTypeId::Enum(id) => {
                        let variants = db.concrete_enum_variants(*id).into_iter();
                        next.extend(variants.flatten().map(|variant| variant.ty));
                    }
                    ConcreteTypeId::Extern(_) => {}
                }
            }
            TypeLongId::Tuple(items) => next.extend(items),
            TypeLongId::FixedSizeArray { type_id: inner, .. } | TypeLongId::Snapshot(inner) => {
                next.push(*inner);
            }
            _ => {}
        }
        // A generic type can contain itself with other arguments, and that never ends.
        out.extend(next.into_iter().filter(|ty| seen.len() < MOST && seen.insert(*ty)));
    }
    out
}

/// All types in the members or variants of a type.
pub(super) fn inner<'db>(db: &'db dyn Database, ty: TypeId<'db>) -> HashSet<TypeId<'db>> {
    let TypeLongId::Concrete(concrete) = ty.long(db) else { return HashSet::new() };
    let direct: Vec<_> = match concrete {
        ConcreteTypeId::Struct(id) => {
            let members = db.concrete_struct_members(*id).into_iter();
            members.flat_map(|list| list.values()).map(|member| member.ty).collect()
        }
        ConcreteTypeId::Enum(id) => {
            let variants = db.concrete_enum_variants(*id).into_iter();
            variants.flatten().map(|variant| variant.ty).collect()
        }
        ConcreteTypeId::Extern(_) => vec![],
    };
    direct.into_iter().flat_map(|ty| parts(db, ty, true)).collect()
}

struct Shapes<'db> {
    db: &'db dyn Database,
    /// The number of each type that has its shape already. A type can contain itself in an `Array`.
    seen: HashMap<TypeId<'db>, usize>,
}

impl<'db> Shapes<'db> {
    fn of(&mut self, ty: TypeId<'db>) -> Option<Value> {
        let db = self.db;
        let path = path(db, ty);
        if let Some(path) = &path
            && (number(path).is_some()
                || path == "core::integer::u256"
                || path == "core::byte_array::ByteArray")
        {
            return Some(json!(path));
        }
        let next = self.seen.len();
        if let Some(first) = self.seen.get(&ty) {
            return Some(json!({ "again": first }));
        }
        self.seen.insert(ty, next);
        Some(match ty.long(db) {
            TypeLongId::Concrete(ConcreteTypeId::Struct(id)) => {
                let members = db.concrete_struct_members(*id).ok()?;
                let members = members
                    .iter()
                    .map(|(name, m)| Some(json!([name.long(db).to_string(), self.of(m.ty)?])));
                let members = members.collect::<Option<Vec<_>>>()?;
                json!({ "struct": members, "of": self.arguments(ty)? })
            }
            TypeLongId::Concrete(ConcreteTypeId::Enum(id)) => {
                let variants = db.concrete_enum_variants(*id).ok()?;
                let variants = variants
                    .iter()
                    .map(|v| Some(json!([v.id.name(db).long(db).to_string(), self.of(v.ty)?])));
                let variants = variants.collect::<Option<Vec<_>>>()?;
                json!({ "enum": variants, "of": self.arguments(ty)? })
            }
            // Such as `Array`, `Box` or `Nullable`. Only its arguments say what is inside.
            TypeLongId::Concrete(ConcreteTypeId::Extern(_)) => {
                json!({ "extern": path?, "of": self.arguments(ty)? })
            }
            TypeLongId::Tuple(items) => {
                let items = items.iter().map(|item| self.of(*item)).collect::<Option<Vec<_>>>()?;
                json!({ "tuple": items })
            }
            TypeLongId::FixedSizeArray { type_id, size } => {
                json!({ "array": self.of(*type_id)?, "size": size.to_int(db)?.to_string() })
            }
            TypeLongId::Snapshot(inner) => json!({ "snapshot": self.of(*inner)? }),
            _ => return None,
        })
    }

    /// The arguments of a generic type. They count also if no member has them.
    fn arguments(&mut self, ty: TypeId<'db>) -> Option<Vec<Value>> {
        let TypeLongId::Concrete(concrete) = ty.long(self.db) else { return Some(vec![]) };
        let mut out = vec![];
        for argument in concrete.generic_args(self.db) {
            out.push(match argument {
                GenericArgumentId::Type(ty) => self.of(ty)?,
                GenericArgumentId::Constant(value) => match value.long(self.db) {
                    ConstValue::Int(value, _) => json!(value.to_string()),
                    _ => return None,
                },
                // Code, which is in the fingerprint of the code.
                GenericArgumentId::Impl(_) | GenericArgumentId::NegImpl(_) => continue,
            });
        }
        Some(out)
    }
}
