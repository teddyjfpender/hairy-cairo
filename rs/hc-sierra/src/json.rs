//! A reader for upstream's versioned Sierra JSON (`VersionedProgram`, version 1), the format
//! `hc-oracle` pins as `program.sierra.json`. The layout follows
//! `cairo-lang-sierra-2.19.6/src/program.rs` (cited, not copied). Identifiers compare by number;
//! debug names are kept only for messages.

use std::collections::BTreeMap;
use std::fmt;

use num_bigint::{BigInt, BigUint};
use serde_json::{Map, Value};

/// A concrete type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeId(pub u64);

/// A concrete libfunc.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LibfuncId(pub u64);

/// A user function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FunctionId(pub u64);

/// A Sierra variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarId(pub u64);

/// A generic argument of a type or libfunc.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GenericArg {
    /// A concrete type.
    Type(TypeId),
    /// An integer value.
    Value(BigInt),
    /// A user type (struct or enum name hash).
    UserType(BigUint),
    /// A user function.
    UserFunc(FunctionId),
    /// A concrete libfunc.
    Libfunc(LibfuncId),
}

/// A generic id with its arguments, e.g. `Array<felt252>`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LongId {
    /// Generic id, e.g. `Array`.
    pub generic: String,
    /// Generic arguments.
    pub args: Vec<GenericArg>,
}

/// The properties a type declaration declares (four independent flags, as upstream declares them).
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TypeInfo {
    /// Can be stored on the stack.
    pub storable: bool,
    /// Can be dropped.
    pub droppable: bool,
    /// Can be duplicated.
    pub duplicatable: bool,
    /// Occupies no cells.
    pub zero_sized: bool,
}

/// `type id = long_id;`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDeclaration {
    /// Its id.
    pub id: TypeId,
    /// What it is.
    pub long: LongId,
    /// Declared properties (always present in programs upstream writes).
    pub info: Option<TypeInfo>,
}

/// `libfunc id = long_id;`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LibfuncDeclaration {
    /// Its id.
    pub id: LibfuncId,
    /// What it is.
    pub long: LongId,
}

/// Where a branch continues.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchTarget {
    /// The next statement.
    Fallthrough,
    /// A statement index.
    Statement(usize),
}

/// One branch of an invocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BranchInfo {
    /// Where it continues.
    pub target: BranchTarget,
    /// The variables it binds.
    pub results: Vec<VarId>,
}

/// `libfunc(args) { branches }`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invocation {
    /// The invoked libfunc.
    pub libfunc: LibfuncId,
    /// Its arguments.
    pub args: Vec<VarId>,
    /// Its branches.
    pub branches: Vec<BranchInfo>,
}

/// A statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Statement {
    /// A libfunc invocation.
    Invoke(Invocation),
    /// `return(vars)`.
    Return(Vec<VarId>),
}

/// A user function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    /// Its id.
    pub id: FunctionId,
    /// Signature parameter types.
    pub param_types: Vec<TypeId>,
    /// Signature return types.
    pub ret_types: Vec<TypeId>,
    /// Parameter variables with their types.
    pub params: Vec<(VarId, TypeId)>,
    /// Entry statement.
    pub entry: usize,
}

/// A whole program.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SierraProgram {
    /// Type declarations, in order.
    pub types: Vec<TypeDeclaration>,
    /// Libfunc declarations, in order.
    pub libfuncs: Vec<LibfuncDeclaration>,
    /// Statements; index = statement id.
    pub statements: Vec<Statement>,
    /// Functions, in order.
    pub functions: Vec<Function>,
    /// Debug names of types.
    pub type_names: BTreeMap<TypeId, String>,
    /// Debug names of libfuncs.
    pub libfunc_names: BTreeMap<LibfuncId, String>,
    /// Debug names of functions.
    pub function_names: BTreeMap<FunctionId, String>,
    /// Names of structs and enums (their numeric ID alone cannot be inverted).
    pub user_type_names: BTreeMap<BigUint, String>,
    /// Variable names, when present in textual or hand-written Sierra.
    pub var_names: BTreeMap<VarId, String>,
}

impl SierraProgram {
    /// A type's debug name, or `#<id>`.
    pub fn type_name(&self, id: TypeId) -> String {
        self.type_names.get(&id).cloned().unwrap_or_else(|| format!("#{}", id.0))
    }

    /// A libfunc's debug name, or `#<id>`.
    pub fn libfunc_name(&self, id: LibfuncId) -> String {
        self.libfunc_names.get(&id).cloned().unwrap_or_else(|| format!("#{}", id.0))
    }

    /// A function's debug name, or `#<id>`.
    pub fn function_name(&self, id: FunctionId) -> String {
        self.function_names.get(&id).cloned().unwrap_or_else(|| format!("#{}", id.0))
    }

    /// The declaration of a libfunc.
    pub fn libfunc(&self, id: LibfuncId) -> Option<&LongId> {
        self.libfuncs.iter().find(|d| d.id == id).map(|d| &d.long)
    }
}

/// Where a branch of the statement at `idx` goes.
pub fn next_statement(idx: usize, target: BranchTarget) -> usize {
    match target {
        BranchTarget::Fallthrough => idx + 1,
        BranchTarget::Statement(n) => n,
    }
}

/// Why the JSON is not a version-1 Sierra program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JsonError(pub String);

impl fmt::Display for JsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for JsonError {}

type Parsed<T> = Result<T, JsonError>;

fn err<T>(what: impl Into<String>) -> Parsed<T> {
    Err(JsonError(what.into()))
}

fn object<'a>(v: &'a Value, what: &str) -> Parsed<&'a Map<String, Value>> {
    v.as_object().ok_or_else(|| JsonError(format!("{what}: expected an object")))
}

fn field<'a>(o: &'a Map<String, Value>, key: &str) -> Parsed<&'a Value> {
    o.get(key).ok_or_else(|| JsonError(format!("missing field `{key}`")))
}

fn array<'a>(v: &'a Value, what: &str) -> Parsed<&'a Vec<Value>> {
    v.as_array().ok_or_else(|| JsonError(format!("{what}: expected an array")))
}

fn uint(v: &Value, what: &str) -> Parsed<u64> {
    v.as_u64().ok_or_else(|| JsonError(format!("{what}: expected an unsigned integer")))
}

fn boolean(o: &Map<String, Value>, key: &str) -> Parsed<bool> {
    field(o, key)?.as_bool().ok_or_else(|| JsonError(format!("`{key}`: expected a boolean")))
}

/// `{"id": n, "debug_name": s?}`
fn raw_id(v: &Value) -> Parsed<(u64, Option<String>)> {
    let o = object(v, "id")?;
    let id = uint(field(o, "id")?, "id")?;
    let name = o.get("debug_name").and_then(Value::as_str).map(str::to_owned);
    Ok((id, name))
}

fn single(o: &Map<String, Value>) -> Parsed<(&str, &Value)> {
    let mut it = o.iter();
    match (it.next(), it.next()) {
        (Some((k, v)), None) => Ok((k.as_str(), v)),
        _ => err("expected an object with exactly one key"),
    }
}

fn from_digits(digits: &[Value]) -> Parsed<BigUint> {
    let words: Parsed<Vec<u32>> = digits
        .iter()
        .map(|d| {
            d.as_u64()
                .and_then(|x| u32::try_from(x).ok())
                .ok_or_else(|| JsonError("digit is not a u32".into()))
        })
        .collect();
    let words = words?;
    if words.last() == Some(&0) {
        return err("redundant high limb");
    }
    Ok(BigUint::from_slice(&words))
}

/// Upstream serialises `BigInt` as `[sign, [u32 digits, little endian]]`.
fn big_int(v: &Value) -> Parsed<BigInt> {
    let parts = array(v, "BigInt")?;
    let [sign, digits] = parts.as_slice() else { return err("BigInt must be [sign, digits]") };
    let digits = array(digits, "BigInt digits")?;
    let magnitude = BigInt::from(from_digits(digits)?);
    match (sign.as_i64(), digits.is_empty()) {
        (Some(-1), false) => Ok(-magnitude),
        (Some(0), true) | (Some(1), false) => Ok(magnitude),
        _ => err("noncanonical BigInt sign"),
    }
}

fn generic_arg(v: &Value) -> Parsed<GenericArg> {
    let (k, v) = single(object(v, "GenericArg")?)?;
    Ok(match k {
        "Type" => GenericArg::Type(TypeId(raw_id(v)?.0)),
        "Value" => GenericArg::Value(big_int(v)?),
        "UserType" => {
            let o = object(v, "UserTypeId")?;
            GenericArg::UserType(from_digits(array(field(o, "id")?, "UserTypeId")?)?)
        }
        "UserFunc" => GenericArg::UserFunc(FunctionId(raw_id(v)?.0)),
        "Libfunc" => GenericArg::Libfunc(LibfuncId(raw_id(v)?.0)),
        other => return err(format!("unknown generic argument {other}")),
    })
}

/// Decodes a generic id with its arguments.
pub fn long_id(v: &Value) -> Parsed<LongId> {
    let o = object(v, "LongId")?;
    let generic = field(o, "generic_id")?
        .as_str()
        .ok_or_else(|| JsonError("generic_id: expected a string".into()))?
        .to_owned();
    let args = array(field(o, "generic_args")?, "generic_args")?
        .iter()
        .map(generic_arg)
        .collect::<Parsed<_>>()?;
    Ok(LongId { generic, args })
}

fn var(v: &Value) -> Parsed<VarId> {
    Ok(VarId(raw_id(v)?.0))
}

fn vars(v: &Value) -> Parsed<Vec<VarId>> {
    array(v, "variables")?.iter().map(var).collect()
}

fn branch(v: &Value) -> Parsed<BranchInfo> {
    let o = object(v, "BranchInfo")?;
    let target = match field(o, "target")? {
        Value::String(s) if s == "Fallthrough" => BranchTarget::Fallthrough,
        Value::Object(t) => match single(t)? {
            ("Statement", n) => BranchTarget::Statement(
                usize::try_from(uint(n, "statement")?)
                    .map_err(|_| JsonError("statement".into()))?,
            ),
            (k, _) => return err(format!("unknown branch target {k}")),
        },
        _ => return err("unknown branch target"),
    };
    Ok(BranchInfo { target, results: vars(field(o, "results")?)? })
}

fn statement(v: &Value) -> Parsed<Statement> {
    match single(object(v, "Statement")?)? {
        ("Invocation", v) => {
            let o = object(v, "Invocation")?;
            Ok(Statement::Invoke(Invocation {
                libfunc: LibfuncId(raw_id(field(o, "libfunc_id")?)?.0),
                args: vars(field(o, "args")?)?,
                branches: array(field(o, "branches")?, "branches")?
                    .iter()
                    .map(branch)
                    .collect::<Parsed<_>>()?,
            }))
        }
        ("Return", v) => Ok(Statement::Return(vars(v)?)),
        (k, _) => err(format!("unknown statement kind {k}")),
    }
}

fn type_ids(v: &Value) -> Parsed<Vec<TypeId>> {
    array(v, "types")?.iter().map(|t| Ok(TypeId(raw_id(t)?.0))).collect()
}

/// Decodes versioned Sierra JSON.
pub fn parse_json(bytes: &[u8]) -> Result<SierraProgram, JsonError> {
    let root: Value = serde_json::from_slice(bytes).map_err(|e| JsonError(e.to_string()))?;
    let o = object(&root, "VersionedProgram")?;
    let version = uint(field(o, "version")?, "version")?;
    if version != 1 {
        return err(format!("unsupported Sierra JSON version {version}"));
    }
    let mut program = SierraProgram::default();
    for d in array(field(o, "type_declarations")?, "type_declarations")? {
        let d = object(d, "TypeDeclaration")?;
        let (id, name) = raw_id(field(d, "id")?)?;
        let info = match d.get("declared_type_info") {
            None | Some(Value::Null) => None,
            Some(i) => {
                let i = object(i, "DeclaredTypeInfo")?;
                Some(TypeInfo {
                    storable: boolean(i, "storable")?,
                    droppable: boolean(i, "droppable")?,
                    duplicatable: boolean(i, "duplicatable")?,
                    zero_sized: boolean(i, "zero_sized")?,
                })
            }
        };
        if let Some(name) = name {
            program.type_names.insert(TypeId(id), name);
        }
        program.types.push(TypeDeclaration {
            id: TypeId(id),
            long: long_id(field(d, "long_id")?)?,
            info,
        });
    }
    for d in array(field(o, "libfunc_declarations")?, "libfunc_declarations")? {
        let d = object(d, "LibfuncDeclaration")?;
        let (id, name) = raw_id(field(d, "id")?)?;
        if let Some(name) = name {
            program.libfunc_names.insert(LibfuncId(id), name);
        }
        program
            .libfuncs
            .push(LibfuncDeclaration { id: LibfuncId(id), long: long_id(field(d, "long_id")?)? });
    }
    program.statements = array(field(o, "statements")?, "statements")?
        .iter()
        .map(statement)
        .collect::<Parsed<_>>()?;
    for f in array(field(o, "funcs")?, "funcs")? {
        let f = object(f, "Function")?;
        let (id, name) = raw_id(field(f, "id")?)?;
        let sig = object(field(f, "signature")?, "signature")?;
        let params = array(field(f, "params")?, "params")?
            .iter()
            .map(|p| {
                let p = object(p, "Param")?;
                Ok((var(field(p, "id")?)?, TypeId(raw_id(field(p, "ty")?)?.0)))
            })
            .collect::<Parsed<_>>()?;
        let entry = usize::try_from(uint(field(f, "entry_point")?, "entry_point")?)
            .map_err(|_| JsonError("entry_point".into()))?;
        if let Some(name) = name {
            program.function_names.insert(FunctionId(id), name);
        }
        program.functions.push(Function {
            id: FunctionId(id),
            param_types: type_ids(field(sig, "param_types")?)?,
            ret_types: type_ids(field(sig, "ret_types")?)?,
            params,
            entry,
        });
    }
    collect_names(&root, &mut program)?;
    Ok(program)
}

// Numeric identity drives the compiler. Retain the remaining display names for
// round trips without making them part of equality on any of the ID types.
fn collect_names(v: &Value, p: &mut SierraProgram) -> Parsed<()> {
    match v {
        Value::Array(a) => {
            for v in a {
                collect_names(v, p)?;
            }
        }
        Value::Object(o) => {
            if let Some(u) = o.get("UserType")
                && let Some(s) = u.get("debug_name").and_then(Value::as_str)
            {
                p.user_type_names
                    .insert(from_digits(array(&u["id"], "UserTypeId")?)?, s.to_owned());
            }
            let mut remember = |v: &Value| -> Parsed<()> {
                let (n, name) = raw_id(v)?;
                if let Some(s) = name {
                    p.var_names.insert(VarId(n), s);
                }
                Ok(())
            };
            for key in ["args", "results", "Return"] {
                if let Some(a) = o.get(key).and_then(Value::as_array) {
                    for elem in a {
                        remember(elem)?;
                    }
                }
            }
            if let Some(a) = o.get("params").and_then(Value::as_array) {
                for param in a {
                    remember(&param["id"])?;
                }
            }
            for (key, child) in o {
                if key != "debug_info" {
                    collect_names(child, p)?;
                }
            }
        }
        _ => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::parse_json;

    #[test]
    fn reads_a_corpus_program() {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../conformance/corpus/u32_math/program.sierra.json"
        );
        let program = parse_json(&std::fs::read(path).unwrap()).unwrap();
        assert!(!program.statements.is_empty());
        assert!(!program.functions.is_empty());
        assert!(program.types.iter().all(|t| t.info.is_some()));
    }
}
