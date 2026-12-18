//! Upstream's final lowered IR (`LoweringStage::Final`), dumped as `hc-lir/v1` JSON: the input
//! the upstream Sierra generator consumes (`cairo-lang-sierra-generator-2.19.6/src/
//! function_generator.rs`, `db.lowered_body(function_id, LoweringStage::Final)`).
//!
//! hairy-cairo's Haskell Sierra generator (`hs/hc-front/src/HairyCairo/Front/SierraGen.hs`)
//! consumes this format, so it can be measured against upstream's Sierra on every corpus program
//! before its own lowering (`HairyCairo.Front.Lower`) produces the same IR. Everything here is
//! information the front end has after lowering: variable types (as Sierra type names), the
//! Sierra signature of each function, and calls resolved to an extern libfunc or a user function.
//! What the Sierra generator decides (dup/drop/store_temp placement, locals, ap tracking, branch
//! alignment, labels, declaration order) is not in the dump.
//!
//! The extern-call resolution mirrors upstream's private `get_concrete_libfunc_id`
//! (`cairo-lang-sierra-generator-2.19.6/src/utils.rs`), cited, not copied.

use std::collections::{BTreeMap, VecDeque};
use std::path::Path;

use anyhow::{Context, Result, anyhow};
use cairo_lang_compiler::db::{RootDatabase, validate_corelib};
use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
use cairo_lang_filesystem::db::init_dev_corelib;
use cairo_lang_filesystem::ids::CrateInput;
use cairo_lang_lowering::db::LoweringGroup;
use cairo_lang_lowering::ids::{ConcreteFunctionWithBodyId, FunctionLongId};
use cairo_lang_lowering::{BlockEnd, Lowered, LoweringStage, MatchInfo, Statement, VarUsage};
use cairo_lang_semantic::GenericArgumentId;
use cairo_lang_semantic::items::constant::{ConstValue, ConstValueId};
use cairo_lang_semantic::items::functions::GenericFunctionId;
use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::GenericArg;
use cairo_lang_sierra_generator::db::SierraGenGroup;
use cairo_lang_sierra_generator::program_generator::find_all_free_function_ids;
use cairo_lang_sierra_generator::replace_ids::{DebugReplacer, SierraIdReplacer};
use salsa::Database;
use serde_json::{Value, json};

use crate::compile::mount_single_file;

/// The format tag of the dump.
pub const FORMAT: &str = "hc-lir/v1";

/// Dumps the final lowered IR of every function the Sierra program of `path` contains.
pub fn dump(path: &Path, corelib_src: &Path) -> Result<Value> {
    let mut db = RootDatabase::builder().build()?;
    init_dev_corelib(&mut db, corelib_src.to_path_buf());
    validate_corelib(&db)?;
    let krate = mount_single_file(&mut db, path)?;
    let mut diagnostics = String::new();
    let ensured = DiagnosticsReporter::write_to_string(&mut diagnostics).ensure(&db).map(|_| ());
    ensured.map_err(|err| anyhow!("{err}\n{diagnostics}"))?;
    dump_db(&db, krate)
}

fn dump_db(db: &dyn Database, krate: CrateInput) -> Result<Value> {
    let crate_ids = CrateInput::into_crate_ids(db, vec![krate]);
    let roots = find_all_free_function_ids(db, crate_ids)
        .map_err(|_| anyhow!("finding free functions failed"))?;
    let mut ctx = Ctx { db, types: BTreeMap::new() };
    let mut functions = BTreeMap::new();
    let mut root_names = vec![];
    let mut queue: VecDeque<ConcreteFunctionWithBodyId<'_>> = roots.iter().copied().collect();
    for root in &roots {
        root_names.push(Value::String(ctx.function_name(*root)?));
    }
    while let Some(function) = queue.pop_front() {
        let name = ctx.function_name(function)?;
        if functions.contains_key(&name) {
            continue;
        }
        let lowered = db
            .lowered_body(function, LoweringStage::Final)
            .map_err(|_| anyhow!("lowering {name} failed"))?;
        let (value, callees) = ctx.function(function, lowered)?;
        functions.insert(name, value);
        queue.extend(callees);
    }
    let types: Vec<Value> = std::mem::take(&mut ctx.types).into_values().collect();
    Ok(json!({
        "format": FORMAT,
        "roots": root_names,
        "functions": functions,
        "types": types,
    }))
}

struct Ctx<'db> {
    db: &'db dyn Database,
    /// Every Sierra type the dump mentions, by debug name.
    types: BTreeMap<String, Value>,
}

impl<'db> Ctx<'db> {
    fn function_name(&self, function: ConcreteFunctionWithBodyId<'db>) -> Result<String> {
        let id = function.function_id(self.db).map_err(|_| anyhow!("function id"))?;
        let sierra = self.db.intern_sierra_function(id);
        Ok(DebugReplacer { db: self.db }.replace_function_id(&sierra).to_string())
    }

    /// The debug name of a Sierra type, recording it (and its generic arguments) in the table.
    fn type_name(&mut self, ty: &ConcreteTypeId) -> Result<String> {
        let name = DebugReplacer { db: self.db }.replace_type_id(ty).to_string();
        if self.types.contains_key(&name) {
            return Ok(name);
        }
        let info = self
            .db
            .get_type_info(ty.clone())
            .map_err(|_| anyhow!("type info of {name}"))?
            .clone();
        // Reserve the entry before recursing (types can be recursive through Box/Nullable).
        self.types.insert(name.clone(), Value::Null);
        let args = info
            .long_id
            .generic_args
            .iter()
            .map(|arg| self.generic_arg(arg))
            .collect::<Result<Vec<_>>>()?;
        self.types.insert(
            name.clone(),
            json!({
                "name": name,
                "generic": info.long_id.generic_id.to_string(),
                "args": args,
                "storable": info.storable,
                "droppable": info.droppable,
                "duplicatable": info.duplicatable,
                "zero_sized": info.zero_sized,
            }),
        );
        Ok(name)
    }

    fn semantic_type(&mut self, ty: cairo_lang_semantic::TypeId<'db>) -> Result<String> {
        let id = self.db.get_concrete_type_id(ty).map_err(|_| anyhow!("concrete type"))?.clone();
        self.type_name(&id)
    }

    fn generic_arg(&mut self, arg: &GenericArg) -> Result<Value> {
        Ok(match arg {
            GenericArg::Type(ty) => json!({ "type": self.type_name(ty)? }),
            GenericArg::Value(v) => json!({ "value": v.to_string() }),
            GenericArg::UserType(ut) => json!({
                "user_type": ut.debug_name.as_ref().map(|s| s.to_string()).unwrap_or_default(),
                "id": ut.id.to_string(),
            }),
            GenericArg::UserFunc(f) => {
                json!({ "user_func": DebugReplacer { db: self.db }.replace_function_id(f).to_string() })
            }
            GenericArg::Libfunc(l) => {
                json!({ "libfunc": DebugReplacer { db: self.db }.replace_libfunc_id(l).to_string() })
            }
        })
    }

    fn function(
        &mut self,
        function: ConcreteFunctionWithBodyId<'db>,
        lowered: &Lowered<'db>,
    ) -> Result<(Value, Vec<ConcreteFunctionWithBodyId<'db>>)> {
        let db = self.db;
        let id = function.function_id(db).map_err(|_| anyhow!("function id"))?;
        let sierra = db.intern_sierra_function(id);
        let signature =
            db.get_function_signature(sierra).map_err(|_| anyhow!("signature"))?.clone();
        let param_types = signature
            .param_types
            .iter()
            .map(|t| self.type_name(t))
            .collect::<Result<Vec<_>>>()?;
        let ret_types =
            signature.ret_types.iter().map(|t| self.type_name(t)).collect::<Result<Vec<_>>>()?;
        let mut variables = vec![];
        for (_, var) in lowered.variables.iter() {
            variables.push(json!({ "ty": self.semantic_type(var.ty)? }));
        }
        let mut callees = vec![];
        let mut blocks = vec![];
        for (_, block) in lowered.blocks.iter() {
            let mut stmts = vec![];
            for stmt in &block.statements {
                stmts.push(self.statement(stmt, &mut callees)?);
            }
            let end = self.block_end(&block.end)?;
            blocks.push(json!({ "statements": stmts, "end": end }));
        }
        let params: Vec<usize> = lowered.parameters.iter().map(|v| v.index()).collect();
        Ok((
            json!({
                "param_types": param_types,
                "ret_types": ret_types,
                "params": params,
                "variables": variables,
                "blocks": blocks,
            }),
            callees,
        ))
    }

    /// Resolves a lowering function to a user function (with a body) or an extern libfunc.
    fn callee(
        &mut self,
        function: cairo_lang_lowering::ids::FunctionId<'db>,
        with_coupon: bool,
        callees: &mut Vec<ConcreteFunctionWithBodyId<'db>>,
    ) -> Result<Value> {
        let db = self.db;
        if let Some(body) = function.body(db).map_err(|_| anyhow!("function body"))? {
            callees.push(body);
            return Ok(json!({
                "user": self.function_name(body)?,
                "coupon": with_coupon,
            }));
        }
        let FunctionLongId::Semantic(semantic) = function.long(db) else {
            return Err(anyhow!("extern call to a non-semantic function"));
        };
        let concrete = semantic.long(db).function.clone();
        let GenericFunctionId::Extern(extern_id) = concrete.generic_function else {
            return Err(anyhow!("expected an extern function"));
        };
        let mut args = vec![];
        for arg in &concrete.generic_args {
            match arg {
                GenericArgumentId::Type(ty) => args.push(json!({ "type": self.semantic_type(*ty)? })),
                GenericArgumentId::Constant(value) => {
                    let v = value.to_int(db).ok_or_else(|| anyhow!("non-int const arg"))?;
                    args.push(json!({ "value": v.to_string() }));
                }
                GenericArgumentId::Impl(_) | GenericArgumentId::NegImpl(_) => break,
            }
        }
        use cairo_lang_defs::ids::NamedLanguageElementId;
        Ok(json!({ "extern": extern_id.name(db).long(db).to_string(), "args": args }))
    }

    fn const_value(&mut self, value: ConstValueId<'db>) -> Result<Value> {
        let db = self.db;
        let ty = self.semantic_type(value.ty(db).map_err(|_| anyhow!("const type"))?)?;
        Ok(match value.long(db) {
            ConstValue::Int(v, _) => json!({ "ty": ty, "int": v.to_string() }),
            ConstValue::Struct(members, _) => {
                let members =
                    members.iter().map(|m| self.const_value(*m)).collect::<Result<Vec<_>>>()?;
                json!({ "ty": ty, "struct": members })
            }
            ConstValue::Enum(variant, inner) => {
                json!({ "ty": ty, "variant": variant.idx, "inner": self.const_value(*inner)? })
            }
            ConstValue::NonZero(inner) => json!({ "ty": ty, "nonzero": self.const_value(*inner)? }),
            ConstValue::Generic(_)
            | ConstValue::ImplConstant(_)
            | ConstValue::Var(..)
            | ConstValue::Missing(_) => return Err(anyhow!("non-concrete constant")),
        })
    }

    fn statement(
        &mut self,
        stmt: &Statement<'db>,
        callees: &mut Vec<ConcreteFunctionWithBodyId<'db>>,
    ) -> Result<Value> {
        let ins = |vs: &[VarUsage<'_>]| vs.iter().map(|v| v.var_id.index()).collect::<Vec<_>>();
        let outs = |vs: &[cairo_lang_lowering::VariableId]| {
            vs.iter().map(|v| v.index()).collect::<Vec<_>>()
        };
        Ok(match stmt {
            Statement::Const(s) => json!({
                "const": { "value": self.const_value(s.value)?, "boxed": s.boxed, "out": s.output.index() }
            }),
            Statement::Call(s) => json!({
                "call": {
                    "callee": self.callee(s.function, s.with_coupon, callees)?,
                    "in": ins(&s.inputs), "out": outs(&s.outputs),
                }
            }),
            Statement::StructConstruct(s) => {
                json!({ "struct_construct": { "in": ins(&s.inputs), "out": s.output.index() } })
            }
            Statement::StructDestructure(s) => json!({
                "struct_destructure": { "in": s.input.var_id.index(), "out": outs(&s.outputs) }
            }),
            Statement::EnumConstruct(s) => json!({
                "enum_construct": {
                    "in": s.input.var_id.index(), "out": s.output.index(), "variant": s.variant.idx,
                }
            }),
            Statement::Snapshot(s) => json!({
                "snapshot": { "in": s.input.var_id.index(), "out": outs(&s.outputs) }
            }),
            Statement::Desnap(s) => {
                json!({ "desnap": { "in": s.input.var_id.index(), "out": s.output.index() } })
            }
            Statement::IntoBox(s) => {
                json!({ "into_box": { "in": s.input.var_id.index(), "out": s.output.index() } })
            }
            Statement::Unbox(s) => {
                json!({ "unbox": { "in": s.input.var_id.index(), "out": s.output.index() } })
            }
        })
    }

    fn block_end(&mut self, end: &BlockEnd<'db>) -> Result<Value> {
        let arms = |arms: &[cairo_lang_lowering::MatchArm<'_>]| {
            arms.iter()
                .map(|a| {
                    json!({
                        "block": a.block_id.0,
                        "vars": a.var_ids.iter().map(|v| v.index()).collect::<Vec<_>>(),
                    })
                })
                .collect::<Vec<_>>()
        };
        Ok(match end {
            BlockEnd::Return(vars, _) => {
                json!({ "return": vars.iter().map(|v| v.var_id.index()).collect::<Vec<_>>() })
            }
            BlockEnd::Goto(target, remapping) => json!({
                "goto": {
                    "target": target.0,
                    "remap": remapping
                        .iter()
                        .map(|(dst, src)| [dst.index(), src.var_id.index()])
                        .collect::<Vec<_>>(),
                }
            }),
            BlockEnd::Match { info } => match info {
                MatchInfo::Extern(m) => {
                    let mut ignored = vec![];
                    json!({
                        "match_extern": {
                            "callee": self.callee(m.function, false, &mut ignored)?,
                            "in": m.inputs.iter().map(|v| v.var_id.index()).collect::<Vec<_>>(),
                            "arms": arms(&m.arms),
                        }
                    })
                }
                MatchInfo::Enum(m) => json!({
                    "match_enum": { "in": m.input.var_id.index(), "arms": arms(&m.arms) }
                }),
                MatchInfo::Value(m) => json!({
                    "match_value": {
                        "in": m.input.var_id.index(), "num_arms": m.num_of_arms, "arms": arms(&m.arms),
                    }
                }),
            },
            BlockEnd::Panic(_) => return Err(anyhow!("panic block end at the final stage")),
            BlockEnd::NotSet => return Err(anyhow!("unset block end")),
        })
    }
}

/// Writes the dump of `path` to `output`.
pub fn write_dump(path: &Path, corelib_src: &Path, output: &Path) -> Result<()> {
    let value = dump(path, corelib_src)?;
    std::fs::write(output, serde_json::to_string_pretty(&value)? + "\n")
        .with_context(|| format!("writing {}", output.display()))
}
