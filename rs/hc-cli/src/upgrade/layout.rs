//! The layout of a value as `hc-oracle storage-layout` writes it (`hc-meta/storage/v1`).

use serde::Deserialize;
use serde_json::Value;

/// The numbers that one felt can have. Without bounds it is any felt.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
pub(super) struct Number {
    /// The kind of number, such as `integer` or `contract address`.
    pub(super) family: String,
    pub(super) low: String,
    pub(super) high: String,
}

/// Code of the user that decides how a value looks. Only a fingerprint of it is known.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
pub(super) struct Code {
    #[serde(rename = "impl")]
    pub(super) name: String,
    #[serde(rename = "code")]
    pub(super) digest: Option<String>,
    #[serde(default)]
    pub(super) package: Option<String>,
    pub(super) shape: Value,
}

#[derive(Clone, Debug, Deserialize)]
pub(super) struct Member {
    pub(super) name: String,
    pub(super) layout: Layout,
}

#[derive(Clone, Debug, Deserialize)]
pub(super) struct Variant {
    pub(super) name: String,
    /// The number in storage that stands for it.
    pub(super) number: u32,
    pub(super) layout: Layout,
}

/// A member of a storage node.
#[derive(Clone, Debug, Deserialize)]
pub(super) struct Branch {
    pub(super) field: String,
    /// The name in the address. Without it, the member is where the node is.
    pub(super) name: Option<String>,
    pub(super) place: Value,
    pub(super) layout: Layout,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(super) enum Part {
    Value(Number),
    Custom(Code),
    Unknown { reason: String },
}

/// A felt that a key of a map adds to the address.
#[derive(Clone, Debug, Deserialize)]
pub(super) struct KeyPart {
    /// The member of the key.
    pub(super) name: String,
    #[serde(flatten)]
    pub(super) part: Part,
}

#[derive(Clone, Debug, Deserialize)]
pub(super) struct Key {
    #[serde(rename = "type")]
    pub(super) ty: String,
    pub(super) parts: Vec<KeyPart>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(super) enum Kind {
    Value(Number),
    U256,
    ByteArray,
    NonZero {
        of: Box<Layout>,
    },
    /// Also a tuple or an array. Their members have no names.
    Struct {
        named: bool,
        members: Vec<Member>,
    },
    Enum {
        variants: Vec<Variant>,
    },
    Packed {
        packed: Box<Layout>,
        #[serde(flatten)]
        code: Code,
    },
    Custom(Code),
    Map {
        key: Key,
        value: Box<Layout>,
    },
    Vec {
        element: Box<Layout>,
    },
    Node {
        members: Vec<Branch>,
    },
    Unknown {
        reason: String,
    },
}

#[derive(Clone, Debug, Deserialize)]
pub(super) struct Layout {
    #[serde(rename = "type", default)]
    pub(super) ty: String,
    /// The type arguments that are in no member.
    #[serde(default)]
    pub(super) spare: Vec<Spare>,
    #[serde(flatten)]
    pub(super) kind: Kind,
}

/// A type argument that is in no member. The code around the type can still store such values in its cells.
#[derive(Clone, Debug, Deserialize)]
pub(super) struct Spare {
    /// `null` if a part of it is not known.
    pub(super) shape: Value,
    /// How it is stored, if it can be.
    pub(super) layout: Option<Layout>,
}

/// A variable of a contract.
#[derive(Clone, Debug, Deserialize)]
pub(super) struct Variable {
    /// Where the source has it, such as `erc20.ERC20_balances`.
    pub(super) field: String,
    /// The name in the address.
    pub(super) name: String,
    pub(super) address: String,
    pub(super) place: Value,
    pub(super) layout: Layout,
}

/// A value has at most this number of cells after its address, because the place of a cell is a `u8`.
pub(super) const WIDTH: u32 = 256;

/// The number of cells of a value. A type with code of its own can have any number, so its code stands for it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Cells {
    pub(super) count: u32,
    pub(super) customs: Vec<String>,
}

impl Cells {
    pub(super) const fn new(count: u32) -> Self {
        Self { count, customs: Vec::new() }
    }

    pub(super) fn plus(&self, other: &Self) -> Self {
        let customs = self.customs.iter().chain(&other.customs).cloned().collect();
        Self { count: self.count.saturating_add(other.count), customs }
    }

    /// The number, if it is known.
    pub(super) fn known(&self) -> Option<u32> {
        self.customs.is_empty().then_some(self.count)
    }
}

impl Layout {
    /// The cells of a stored value. `None`: nobody knows, or it is not a stored value.
    pub(super) fn cells(&self) -> Option<Cells> {
        match &self.kind {
            Kind::Value(_) | Kind::ByteArray => Some(Cells::new(1)),
            Kind::U256 => Some(Cells::new(2)),
            Kind::NonZero { of } => of.cells(),
            Kind::Packed { packed, .. } => packed.cells(),
            Kind::Struct { members, .. } => members
                .iter()
                .try_fold(Cells::default(), |sum, member| Some(sum.plus(&member.layout.cells()?))),
            // There is no value of it, so the derived code gives it no cell.
            Kind::Enum { variants } if variants.is_empty() => Some(Cells::default()),
            Kind::Enum { variants } => {
                let sizes = variants.iter().map(|variant| variant.layout.cells());
                let sizes = sizes.collect::<Option<Vec<_>>>()?;
                let first = sizes.first().cloned().unwrap_or_default();
                if sizes.iter().all(|size| *size == first) {
                    return Some(Cells::new(1).plus(&first));
                }
                let sizes = sizes.iter().map(Cells::known).collect::<Option<Vec<_>>>()?;
                Some(Cells::new(1 + sizes.into_iter().max().unwrap_or_default()))
            }
            Kind::Custom(code) => Some(Cells { count: 0, customs: vec![code.digest.clone()?] }),
            Kind::Map { .. } | Kind::Vec { .. } | Kind::Node { .. } | Kind::Unknown { .. } => None,
        }
    }

    /// The type arguments without a member, of all parts of the value.
    pub(super) fn spares(&self) -> Vec<&Spare> {
        let mut out: Vec<_> = self.spare.iter().collect();
        match &self.kind {
            Kind::NonZero { of } => out.extend(of.spares()),
            Kind::Packed { packed, .. } => out.extend(packed.spares()),
            Kind::Struct { members, .. } => {
                out.extend(members.iter().flat_map(|member| member.layout.spares()));
            }
            Kind::Enum { variants } => {
                out.extend(variants.iter().flat_map(|variant| variant.layout.spares()));
            }
            _ => {}
        }
        out
    }

    /// Whether it has more cells than a value can have. The code that reads it fails.
    pub(super) fn is_too_long(&self) -> bool {
        // Code of its own only adds cells.
        self.cells().is_some_and(|cells| cells.count > WIDTH)
    }

    /// Whether cells that nobody has written read as a value. `None` if that is not known.
    pub(super) fn reads_empty(&self) -> Option<bool> {
        match &self.kind {
            Kind::Value(_) | Kind::U256 | Kind::ByteArray => Some(true),
            Kind::NonZero { .. } => Some(false),
            Kind::Struct { members, .. } => {
                let parts: Vec<_> = members.iter().map(|m| m.layout.reads_empty()).collect();
                if parts.contains(&Some(false)) {
                    return Some(false);
                }
                parts.iter().all(Option::is_some).then_some(true)
            }
            Kind::Enum { variants } => variants
                .iter()
                .find(|variant| variant.number == 0)
                .map_or(Some(false), |variant| variant.layout.reads_empty()),
            _ => None,
        }
    }

    /// Whether this says all about how a value is stored. Code without a fingerprint can be any code.
    pub(super) fn is_clear(&self) -> bool {
        let known = |code: &Code| code.digest.is_some();
        match &self.kind {
            Kind::Value(_) | Kind::U256 | Kind::ByteArray => true,
            Kind::NonZero { of } => of.is_clear(),
            Kind::Struct { members, .. } => members.iter().all(|member| member.layout.is_clear()),
            Kind::Enum { variants } => variants.iter().all(|variant| variant.layout.is_clear()),
            Kind::Packed { packed, code } => known(code) && packed.is_clear(),
            Kind::Custom(code) => known(code) && code.package.is_some(),
            Kind::Map { .. } | Kind::Vec { .. } | Kind::Node { .. } | Kind::Unknown { .. } => false,
        }
    }

    /// The type without the paths of its parts.
    pub(super) fn title(&self) -> String {
        title(&self.ty)
    }
}

/// `core::integer::u256` as `u256`, also inside of `<..>`.
pub(super) fn title(ty: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let end = |word: &mut String, out: &mut String| {
        let name = word.trim_end_matches("::");
        out.push_str(name.rsplit("::").next().unwrap_or(name));
        word.clear();
    };
    for c in ty.chars() {
        if c.is_alphanumeric() || c == '_' || c == ':' {
            word.push(c);
        } else {
            end(&mut word, &mut out);
            out.push(c);
        }
    }
    end(&mut word, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_title_has_no_paths() {
        let long = "core::starknet::storage::map::Map::<core::integer::u8, (core::felt252, a::B)>";
        assert_eq!(title(long), "Map<u8, (felt252, B)>");
    }

    #[test]
    fn an_enum_has_the_cells_of_its_largest_variant() {
        let text = r#"{"kind":"enum","type":"E","variants":[
            {"name":"A","number":1,"layout":{"kind":"struct","named":false,"members":[]}},
            {"name":"B","number":2,"layout":{"kind":"u256"}}]}"#;
        let layout: Layout = serde_json::from_str(text).expect("a layout");
        assert_eq!(layout.cells(), Some(Cells::new(3)));
        assert_eq!(layout.reads_empty(), Some(false));
        let never: Layout =
            serde_json::from_str(r#"{"kind":"enum","type":"N","variants":[]}"#).expect("a layout");
        assert_eq!(never.cells(), Some(Cells::default()));
        assert_eq!(never.reads_empty(), Some(false));
    }
}
