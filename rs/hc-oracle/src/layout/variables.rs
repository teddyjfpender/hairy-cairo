//! The variables of a contract with their addresses.

use anyhow::{Context, Result, bail};
use cairo_lang_defs::ids::{
    LanguageElementId, MemberId, ModuleId, ModuleItemId, TopLevelLanguageElementId,
};
use cairo_lang_filesystem::ids::{FileLongId, SmolStrId};
use cairo_lang_semantic::items::module::ModuleSemantic;
use cairo_lang_semantic::items::structure::StructSemantic;
use cairo_lang_semantic::types::ConcreteStructLongId;
use cairo_lang_semantic::{
    ConcreteStructId, ConcreteTypeId, GenericArgumentId, TypeId, TypeLongId,
};
use cairo_lang_starknet::contract::ContractDeclaration;
use cairo_lang_starknet_classes::keccak::starknet_keccak;
use cairo_lang_syntax::attribute::structured::{AttributeArgVariant, AttributeStructurize};
use cairo_lang_syntax::node::helpers::QueryAttrs;
use cairo_lang_syntax::node::{TypedStablePtr, ast};
use cairo_lang_utils::Intern;
use salsa::Database;
use serde_json::{Value, json};

use super::stored::Types;

const DEPTH: usize = 40;
const NODE: &str = "starknet::storage_node";

/// Where a member of a storage struct lives.
enum Place {
    /// At an address of its own, made from this name.
    Name(String),
    /// Where the struct itself is.
    Here,
}

pub(super) struct Reader<'db> {
    types: Types<'db>,
    storage: ConcreteStructId<'db>,
}

fn unknown(reason: &str) -> Value {
    json!({ "kind": "unknown", "reason": reason })
}

impl<'db> Reader<'db> {
    pub(super) fn new(db: &'db dyn Database, contract: &ContractDeclaration<'db>) -> Result<Self> {
        let module = contract.module_id();
        let types = Types::new(db, module).context("the core library has no starknet::Store")?;
        let item = db.module_item_by_name(module, SmolStrId::from(db, "Storage")).ok().flatten();
        let Some(ModuleItemId::Struct(struct_id)) = item else {
            bail!("the contract has no struct Storage");
        };
        let storage = ConcreteStructLongId { struct_id, generic_args: vec![] }.intern(db);
        Ok(Self { types, storage })
    }

    fn db(&self) -> &'db dyn Database {
        self.types.db
    }

    fn place(&self, member: MemberId<'db>, name: &str) -> Result<Place> {
        let db = self.db();
        let member = member.stable_ptr(db).lookup(db);
        if member.has_attr(db, "flat") || member.has_attr(db, "substorage") {
            return Ok(Place::Here);
        }
        let Some(attribute) = member.query_attr(db, "rename").next() else {
            return Ok(Place::Name(name.to_owned()));
        };
        let attribute = attribute.structurize(db);
        let [argument] = &attribute.args[..] else { bail!("an unexpected form of #[rename]") };
        let AttributeArgVariant::Unnamed(ast::Expr::String(text)) = &argument.variant else {
            bail!("an unexpected form of #[rename]");
        };
        Ok(Place::Name(text.string_value(db).context("an unexpected text in #[rename]")?))
    }

    /// The file and the line of a member in the code of the user.
    fn line(&self, member: MemberId<'db>) -> Value {
        let db = self.db();
        let place = member.stable_location(db).span_in_file(db).user_location(db);
        let FileLongId::OnDisk(path) = place.file_id.long(db) else { return Value::Null };
        let line = place.span.start.position_in_file(db, place.file_id).map(|at| at.line + 1);
        json!({ "file": path, "line": line })
    }

    /// All variables. Two of them can have one address.
    pub(super) fn variables(&self) -> Result<Vec<Value>> {
        let mut rows = vec![];
        self.flat(self.storage, "", &mut rows, 0)?;
        Ok(rows)
    }

    /// The members of a struct that has no address of its own.
    fn flat(
        &self,
        id: ConcreteStructId<'db>,
        path: &str,
        rows: &mut Vec<Value>,
        depth: usize,
    ) -> Result<()> {
        let db = self.db();
        if depth > DEPTH {
            bail!("the storage is nested too deep");
        }
        let module = id.struct_id(db).parent_module(db);
        let members =
            db.concrete_struct_members(id).ok().context("a storage struct without members")?;
        for (name, member) in members.iter() {
            let name = name.long(db).to_string();
            let field = if path.is_empty() { name.clone() } else { format!("{path}.{name}") };
            match self.place(member.id, &name)? {
                Place::Here => {
                    let TypeLongId::Concrete(ConcreteTypeId::Struct(inner)) = member.ty.long(db)
                    else {
                        bail!("{field} is flat, and its type is no struct");
                    };
                    self.flat(*inner, &field, rows, depth + 1)?;
                }
                Place::Name(name) => rows.push(json!({
                    "field": field, "name": name,
                    "address": format!("{:#x}", starknet_keccak(name.as_bytes())),
                    "place": self.line(member.id), "layout": self.layout(module, member.ty, 0),
                })),
            }
        }
        Ok(())
    }

    /// The layout of what a path in storage leads to.
    fn layout(&self, module: ModuleId<'db>, ty: TypeId<'db>, depth: usize) -> Value {
        let db = self.db();
        if depth > DEPTH {
            return unknown("the type is nested too deep");
        }
        let TypeLongId::Concrete(ConcreteTypeId::Struct(id)) = ty.long(db) else {
            return self.types.stored(module, ty, 0);
        };
        let path = id.struct_id(db).full_path(db);
        let args = &id.long(db).generic_args;
        let mut layout = match (path.as_str(), &args[..]) {
            (
                "core::starknet::storage::map::Map",
                [GenericArgumentId::Type(key), GenericArgumentId::Type(value)],
            ) => json!({
                "kind": "map", "key": self.types.key(module, *key),
                "value": self.layout(module, *value, depth + 1),
            }),
            ("core::starknet::storage::vec::Vec", [GenericArgumentId::Type(element)]) => {
                json!({ "kind": "vec", "element": self.layout(module, *element, depth + 1) })
            }
            _ if self.is_node(*id) => {
                let mut members = vec![];
                match self.node(*id, "", &mut members, depth + 1) {
                    Ok(()) => json!({ "kind": "node", "members": members }),
                    Err(error) => unknown(&format!("{error:#}")),
                }
            }
            _ => return self.types.stored(module, ty, 0),
        };
        layout["type"] = json!(ty.format(db));
        layout
    }

    fn is_node(&self, id: ConcreteStructId<'db>) -> bool {
        let db = self.db();
        let attributes = db.struct_attributes(id.struct_id(db));
        attributes.is_ok_and(|list| list.iter().any(|attribute| attribute.id.long(db) == NODE))
    }

    /// The members of a storage node. The address of each depends on that of the node and on its name.
    fn node(
        &self,
        id: ConcreteStructId<'db>,
        path: &str,
        rows: &mut Vec<Value>,
        depth: usize,
    ) -> Result<()> {
        let db = self.db();
        let module = id.struct_id(db).parent_module(db);
        let members =
            db.concrete_struct_members(id).ok().context("a storage node without members")?;
        for (name, member) in members.iter() {
            let name = name.long(db).to_string();
            let field = if path.is_empty() { name.clone() } else { format!("{path}.{name}") };
            let place = self.place(member.id, &name)?;
            if let (Place::Here, TypeLongId::Concrete(ConcreteTypeId::Struct(inner))) =
                (&place, member.ty.long(db))
                && self.is_node(*inner)
            {
                if depth > DEPTH {
                    bail!("the storage node is nested too deep");
                }
                self.node(*inner, &field, rows, depth + 1)?;
                continue;
            }
            let name = match place {
                Place::Name(name) => Some(name),
                Place::Here => None,
            };
            rows.push(json!({
                "field": field, "name": name, "place": self.line(member.id),
                "layout": self.layout(module, member.ty, depth + 1),
            }));
        }
        Ok(())
    }
}
