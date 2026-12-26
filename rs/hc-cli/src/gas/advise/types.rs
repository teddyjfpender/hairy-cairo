//! Declared types, by name. A name with two different declarations is not known.

use std::collections::{HashMap, HashSet};

use super::effects::is_interface;
use super::tree::{Node, Tree};

/// A struct of the project.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Struct {
    pub(super) file: usize,
    pub(super) node: Node,
    pub(super) derives: Vec<String>,
    pub(super) members: Vec<(String, String)>,
    pub(super) generic: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Enum {
    derives: Vec<String>,
    /// Types of the variants that have one.
    variants: Vec<String>,
    generic: bool,
}

#[derive(Debug, Default)]
pub(super) struct Types {
    pub(super) structs: HashMap<String, Option<Struct>>,
    enums: HashMap<String, Option<Enum>>,
    /// Structs that the compiler makes for an interface. They hold one address or class hash.
    dispatchers: HashSet<String>,
    /// Types of storage variables.
    storage: HashMap<String, Option<String>>,
}

/// Bits of the small types.
pub(super) fn bits(ty: &str) -> Option<u32> {
    Some(match ty {
        "bool" => 1,
        "u8" => 8,
        "u16" => 16,
        "u32" | "usize" => 32,
        "u64" => 64,
        "u128" => 128,
        _ => return None,
    })
}

fn last(path: &str) -> &str {
    path.rsplit("::").next().unwrap_or(path)
}

/// `Name<a, b<c, d>>` as the name and its arguments.
fn generic(ty: &str) -> (&str, Vec<&str>) {
    let Some((name, rest)) = ty.split_once('<') else { return (last(ty), Vec::new()) };
    let rest = rest.strip_suffix('>').unwrap_or(rest);
    (last(name), split(rest))
}

fn split(list: &str) -> Vec<&str> {
    let (mut depth, mut start, mut parts) = (0_i32, 0, Vec::new());
    for (at, c) in list.char_indices() {
        match c {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(&list[start..at]);
                start = at + 1;
            }
            _ => {}
        }
    }
    parts.push(&list[start..]);
    parts.retain(|part| !part.is_empty());
    parts
}

pub(super) fn derives(tree: &Tree, node: Node) -> Vec<String> {
    let list = tree.child(node, "AttributeList").map(|list| tree.tokens(list)).unwrap_or_default();
    list.split("#[derive(")
        .skip(1)
        .filter_map(|rest| rest.split_once(')'))
        .flat_map(|(names, _)| names.split(','))
        .filter(|name| !name.is_empty())
        .map(str::to_owned)
        .collect()
}

fn members(tree: &Tree, node: Node) -> Vec<(String, String)> {
    let Some(list) = tree.child(node, "MemberList") else { return Vec::new() };
    tree.children(list)
        .iter()
        .filter(|&&member| tree.is(member, "Member"))
        .filter_map(|&member| {
            let name = tree.child(member, "TerminalIdentifier")?;
            let ty = *tree.children(tree.child(member, "TypeClause")?).last()?;
            Some((tree.text(name).to_owned(), tree.tokens(ty)))
        })
        .collect()
}

fn variants(tree: &Tree, node: Node) -> Vec<String> {
    let Some(list) = tree.child(node, "VariantList") else { return Vec::new() };
    tree.children(list)
        .iter()
        .filter_map(|&variant| {
            Some(tree.tokens(*tree.children(tree.child(variant, "TypeClause")?).last()?))
        })
        .collect()
}

fn has(derives: &[String], name: &str) -> bool {
    derives.iter().any(|derive| last(derive) == name)
}

fn add<T: PartialEq>(map: &mut HashMap<String, Option<T>>, name: String, value: T) {
    match map.entry(name) {
        std::collections::hash_map::Entry::Occupied(mut entry) => {
            if entry.get().as_ref() != Some(&value) {
                entry.insert(None);
            }
        }
        std::collections::hash_map::Entry::Vacant(entry) => {
            entry.insert(Some(value));
        }
    }
}

impl Types {
    pub(super) fn read(trees: &[Tree]) -> Self {
        let mut types = Self::default();
        for (file, tree) in trees.iter().enumerate() {
            for node in 0..tree.len() {
                if !matches!(tree.kind(node), "ItemStruct" | "ItemEnum" | "ItemTrait") {
                    continue;
                }
                let Some(name) = tree.child(node, "TerminalIdentifier") else { continue };
                let name = tree.text(name).to_owned();
                if tree.is(node, "ItemTrait") {
                    if is_interface(tree, node) {
                        let forms = ["", "Library", "Safe", "SafeLibrary"];
                        types
                            .dispatchers
                            .extend(forms.map(|form| format!("{name}{form}Dispatcher")));
                    }
                    continue;
                }
                let generic = tree.child(node, "WrappedGenericParamList").is_some();
                let derives = derives(tree, node);
                let attributes = tree.child(node, "AttributeList");
                if attributes.is_some_and(|list| tree.tokens(list).contains("#[storage]")) {
                    for (name, ty) in members(tree, node) {
                        add(&mut types.storage, name, ty);
                    }
                } else if tree.is(node, "ItemEnum") {
                    let variants = variants(tree, node);
                    add(&mut types.enums, name, Enum { derives, variants, generic });
                } else {
                    let members = members(tree, node);
                    add(&mut types.structs, name, Struct { file, node, derives, members, generic });
                }
            }
        }
        types
    }

    /// A value of this type can be used more than once.
    pub(super) fn is_copy(&self, ty: &str) -> bool {
        if ty.starts_with('@') || bits(ty).is_some() {
            return true;
        }
        if let Some(tuple) = ty.strip_prefix('(').and_then(|ty| ty.strip_suffix(')')) {
            return split(tuple).iter().all(|part| self.is_copy(part));
        }
        let (name, args) = generic(ty);
        match name {
            "felt252" | "u256" | "u512" | "ContractAddress" | "ClassHash" | "EthAddress"
            | "StorageAddress" | "StorageBaseAddress" | "bytes31" | "Span" | "i8" | "i16"
            | "i32" | "i64" | "i128" => true,
            "Option" | "Box" | "NonZero" => args.iter().all(|arg| self.is_copy(arg)),
            _ if !args.is_empty() => false,
            _ => {
                let one = self.structs.get(name).and_then(Option::as_ref);
                let other = self.enums.get(name).and_then(Option::as_ref);
                one.is_some_and(|known| has(&known.derives, "Copy"))
                    || other.is_some_and(|known| has(&known.derives, "Copy"))
                    || self.dispatchers.contains(name)
            }
        }
    }

    /// A value of this type comes back from storage as it was written. Not so for a type with its
    /// own `StorePacking` or `Store`: it can round a value, or leave a part of it out.
    pub(super) fn is_exact(&self, ty: &str) -> bool {
        self.exact(ty, &mut Vec::new())
    }

    fn exact(&self, ty: &str, open: &mut Vec<String>) -> bool {
        if let Some(tuple) = ty.strip_prefix('(').and_then(|ty| ty.strip_suffix(')')) {
            return split(tuple).iter().all(|part| self.exact(part, open));
        }
        if let Some(array) = ty.strip_prefix('[').and_then(|ty| ty.strip_suffix(']')) {
            return array.rsplit_once(';').is_some_and(|(part, _)| self.exact(part, open));
        }
        let (name, args) = generic(ty);
        // A type of the project comes first, also if it has the name of a core type.
        let parts: Vec<&str> = match (self.structs.get(name), self.enums.get(name)) {
            (None, None) => {
                return match name {
                    "felt252" | "u256" | "ContractAddress" | "ClassHash" | "EthAddress"
                    | "StorageAddress" | "bytes31" | "ByteArray" | "i8" | "i16" | "i32" | "i64"
                    | "i128" => true,
                    "Option" | "Result" | "NonZero" => {
                        !args.is_empty() && args.iter().all(|arg| self.exact(arg, open))
                    }
                    _ => bits(name).is_some() || self.dispatchers.contains(name),
                };
            }
            (Some(Some(one)), None) if !one.generic && has(&one.derives, "Store") => {
                one.members.iter().map(|(_, ty)| ty.as_str()).collect()
            }
            (None, Some(Some(one))) if !one.generic && has(&one.derives, "Store") => {
                one.variants.iter().map(String::as_str).collect()
            }
            _ => return false,
        };
        // A stored type cannot contain itself, so this only ends a walk through wrong code.
        if open.iter().any(|outer| outer == name) {
            return false;
        }
        open.push(name.to_owned());
        let exact = parts.iter().all(|part| self.exact(part, open));
        open.pop();
        exact
    }

    /// A read of this type can panic, because not every content of the slot is a value of it: an enum
    /// without a first variant for an empty slot, `NonZero`, or a type with its own form in storage.
    pub(super) fn can_refuse(&self, ty: &str) -> bool {
        let words = || ty.split(|c: char| !c.is_alphanumeric() && c != '_');
        let inner = |word: &str| {
            let known = self.structs.get(word).and_then(Option::as_ref);
            known.is_some_and(|one| one.members.iter().any(|(_, ty)| self.can_refuse(ty)))
        };
        !self.is_exact(ty)
            || words().any(|word| word == "NonZero" || self.enums.contains_key(word) || inner(word))
    }

    /// The type of a member of a struct without generic parameters.
    pub(super) fn member(&self, ty: &str, name: &str) -> Option<&str> {
        let found = self.structs.get(last(ty))?.as_ref().filter(|found| !found.generic)?;
        found.members.iter().find(|(member, _)| member == name).map(|(_, ty)| ty.as_str())
    }

    /// The type of a storage path from its members. Maps count as their values.
    pub(super) fn stored(&self, names: &[String]) -> Option<String> {
        let mut found: Option<String> = None;
        for name in names {
            // A member of a struct, or a variable of a component that is inside of another.
            let member = found.as_deref().and_then(|ty| {
                let members = &self.structs.get(last(ty))?.as_ref()?.members;
                members.iter().find(|(member, _)| member == name).map(|(_, ty)| ty.clone())
            });
            let mut ty = match member {
                Some(ty) => ty,
                None => self.storage.get(name)?.clone()?,
            };
            loop {
                let (name, args) = generic(&ty);
                if !matches!(name, "Map" | "LegacyMap" | "Vec") {
                    break;
                }
                args.last()?.to_string().clone_into(&mut ty);
            }
            found = Some(ty);
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_types_from_text() {
        let mut types = Types::default();
        types.storage.insert("pools".into(), Some("Map<(u8,felt252),Map<u32,Span<u8>>>".into()));
        assert_eq!(types.stored(&["pools".into()]).as_deref(), Some("Span<u8>"));
        assert_eq!(types.stored(&["other".into()]), None);
        assert!(types.is_copy("(u8,Option<starknet::ContractAddress>)"));
        for ty in ["ByteArray", "Array<u8>", "(u8,Array<u8>)", "Unheard"] {
            assert!(!types.is_copy(ty), "{ty}");
        }
    }

    #[test]
    fn only_a_derived_form_is_exact() {
        let mut types = Types::default();
        let one = |derives: &[&str], members: &[(&str, &str)]| {
            Some(Struct {
                file: 0,
                node: 0,
                derives: derives.iter().map(|&name| name.to_owned()).collect(),
                members: members.iter().map(|&(a, b)| (a.to_owned(), b.to_owned())).collect(),
                generic: false,
            })
        };
        let derived = ["Copy", "starknet::Store"];
        for (name, declared) in [
            ("Plain", one(&derived, &[("a", "u8"), ("b", "Option<(u256,starknet::EthAddress)>")])),
            ("Packed", one(&["Copy"], &[("a", "u8")])),
            ("Holds", one(&derived, &[("a", "Packed")])),
            ("Loop", one(&derived, &[("a", "Loop")])),
            ("Twice", None),
            // The project has a type with the name of a core type.
            ("EthAddress", one(&derived, &[("a", "felt252")])),
        ] {
            types.structs.insert(name.into(), declared);
        }
        let kind = |variants: &[&str]| {
            let variants = variants.iter().map(|&ty| ty.to_owned()).collect();
            Some(Enum { derives: vec!["starknet::Store".into()], variants, generic: false })
        };
        types.enums.insert("State".into(), kind(&["()", "u64"]));
        types.enums.insert("Wide".into(), kind(&["Packed"]));
        types.dispatchers.insert("IAskDispatcher".into());
        for ty in ["bool", "u256", "(felt252,Plain)", "[u8;4]", "State", "IAskDispatcher", "()"] {
            assert!(types.is_exact(ty), "{ty}");
        }
        for ty in ["Packed", "Holds", "Loop", "Twice", "Wide", "Unheard", "Option<Packed>"] {
            assert!(!types.is_exact(ty), "{ty}");
        }
    }
}
