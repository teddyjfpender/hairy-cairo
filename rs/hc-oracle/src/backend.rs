//! In-memory metered compilation for paired backend measurements.
//! Upstream program decoding and class packaging stay outside the timer.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context, Result, bail, ensure};
use cairo_lang_casm::assembler::AssembledCairoProgram;
use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::{Function, GenericArg, LibfuncDeclaration, Program};
use cairo_lang_sierra_generator::canonical_id_replacer::CanonicalReplacer;
use cairo_lang_sierra_generator::replace_ids::SierraIdReplacer;
use cairo_lang_sierra_to_casm::{
    compiler::{SierraToCasmConfig, compile},
    metadata::{MetadataComputationConfig, calc_metadata},
};
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use cairo_lang_starknet_classes::{
    allowed_libfuncs::ListSelector,
    casm_contract_class::{CasmContractClass, ENTRY_POINT_COST},
    compiler_version::VersionId,
    contract_class::{
        ContractClass, ContractEntryPoint, ContractEntryPoints, ExtractedSierraProgram,
    },
    keccak::starknet_keccak,
};
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use num_bigint::BigInt;

/// Read a class for its program and entry points. The network gives the ABI as text, which the official
/// type does not take, so the result has no ABI. That type also ignores an unknown kind of entry point.
pub(crate) fn read_class(source: &[u8]) -> Result<ContractClass> {
    let mut class: serde_json::Value =
        serde_json::from_slice(source).context("not a contract class")?;
    known_kinds(&class)?;
    if let Some(abi) = class.get_mut("abi") {
        abi.take();
    }
    serde_json::from_value(class).context("not a contract class")
}

/// Refuse a class with a list of entry points that Starknet does not know. Nobody would hear that they are left out.
fn known_kinds(class: &serde_json::Value) -> Result<()> {
    let table = class["entry_points_by_type"].as_object();
    let known = |name: &str| ["EXTERNAL", "L1_HANDLER", "CONSTRUCTOR"].contains(&name);
    if let Some(name) = table.and_then(|table| table.keys().find(|name| !known(name))) {
        bail!("entry_points_by_type has the unknown kind {name:?}");
    }
    Ok(())
}

/// Compile one serialized Starknet Sierra class with this oracle's pinned wrapper.
/// This does not consult the independent backend or any pre-existing CASM output.
pub fn recompile_class(source: &[u8]) -> Result<String> {
    let class = read_class(source)?;
    let extracted = class.extract_sierra_program(false)?;
    let casm = CasmContractClass::from_contract_class(class, extracted, false, usize::MAX)?;
    Ok(serde_json::to_string(&casm)? + "\n")
}

/// Make a contract class from a Sierra program. Each entry point is a kind and the name of a
/// function, whose last part gives the selector. The functions need the signature of an entry
/// point: a span of felts in and out. This serves tests of tools that read classes.
pub fn pack_class(
    program: &Program,
    entries: &[(String, String)],
    abi: Option<serde_json::Value>,
) -> Result<Vec<u8>> {
    let mut points = ContractEntryPoints::default();
    for (kind, name) in entries {
        let index = program.funcs.iter().position(|f| f.id.debug_name.as_deref() == Some(name));
        let function_idx = index.with_context(|| format!("no function {name}"))?;
        let list = match kind.as_str() {
            "external" => &mut points.external,
            "constructor" => &mut points.constructor,
            "l1_handler" => &mut points.l1_handler,
            _ => bail!("unknown kind {kind}"),
        };
        let short = name.rsplit("::").next().unwrap_or(name);
        list.push(ContractEntryPoint { selector: starknet_keccak(short.as_bytes()), function_idx });
    }
    // The official compiler refuses a class with another order.
    for list in [&mut points.external, &mut points.constructor, &mut points.l1_handler] {
        list.sort_by(|a, b| a.selector.cmp(&b.selector));
    }
    // A class numbers its declarations in order.
    let program = CanonicalReplacer::from_program(program).apply(program);
    let class = ContractClass::new(&program, points, None, OrderedHashMap::default())?;
    let mut json = serde_json::to_value(class)?;
    json["abi"] = abi.unwrap_or_default();
    Ok(serde_json::to_vec(&json)?)
}

fn is_gas(program: &Program, ty: &ConcreteTypeId) -> bool {
    program.type_declarations.iter().any(|d| {
        d.id == *ty && d.long_id.generic_id.0 == "GasBuiltin" && d.long_id.generic_args.is_empty()
    })
}

/// A declaration that stores or tops up the gas counter.
fn moves_gas(program: &Program, d: &LibfuncDeclaration) -> bool {
    match (d.long_id.generic_id.0.as_str(), d.long_id.generic_args.as_slice()) {
        ("redeposit_gas", []) => true,
        ("store_temp", [GenericArg::Type(ty)]) => is_gas(program, ty),
        _ => false,
    }
}

/// A declaration that only makes, moves or computes values. It cannot call, observe gas or reach
/// the host.
fn computes(d: &LibfuncDeclaration) -> bool {
    matches!(
        d.long_id.generic_id.0.as_str(),
        "alloc_local"
            | "bounded_int_add"
            | "bounded_int_div_rem"
            | "bounded_int_mul"
            | "const_as_immediate"
            | "drop"
            | "dup"
            | "enum_init"
            | "felt252_add"
            | "felt252_mul"
            | "finalize_locals"
            | "rename"
            | "store_local"
            | "store_temp"
            | "struct_construct"
            | "struct_deconstruct"
            | "u128_guarantee_mul"
            | "u128_is_zero"
            | "u128_mul_guarantee_verify"
            | "u128_to_felt252"
            | "u128s_from_felt252"
            | "upcast"
    )
}

/// From this Sierra version on, upstream lowers every class with the settings of the current one:
/// linear solvers, and bytecode segments.
const SAME_LOWERING: VersionId = VersionId { major: 1, minor: 5, patch: 0 };

/// Felts at the start of a class: three each for the Sierra and the compiler version.
const VERSIONS: usize = 6;

/// What a class may gain beyond helpers with old signatures.
#[derive(Clone, Copy, Debug, Default)]
pub struct Additions {
    /// A function that no selector addresses may take and return the gas counter as its last
    /// parameter and result.
    pub pass_gas: bool,
    /// New types, and new declarations that only compute values.
    pub compute: bool,
}

/// `after` is `before` with the gas counter as one more parameter and result, both last.
fn takes_gas(program: &Program, before: &Function, after: &Function) -> bool {
    let grows = |old: &[ConcreteTypeId], new: &[ConcreteTypeId]| {
        new.split_last().is_some_and(|(last, rest)| {
            rest == old && is_gas(program, last) && !old.iter().any(|t| is_gas(program, t))
        })
    };
    grows(&before.signature.param_types, &after.signature.param_types)
        && grows(&before.signature.ret_types, &after.signature.ret_types)
        && after.params.split_last().is_some_and(|(last, rest)| {
            rest == before.params && Some(&last.ty) == after.signature.param_types.last()
        })
}

/// Package edited Sierra statements with the source class's ABI and entry table.
/// This checks format and lowerability. The caller must separately establish
/// execution equivalence and account for any change in gas costs.
/// Apart from `allowed`, everything about the original functions stays fixed.
pub fn repack_class(source: &[u8], program: &Program, allowed: Additions) -> Result<Vec<u8>> {
    let Additions { pass_gas, compute } = allowed;
    known_kinds(&serde_json::from_slice(source)?)?;
    let original: ContractClass = serde_json::from_slice(source)?;
    let old = original.extract_sierra_program(false)?;
    ensure!(
        old.sierra_version.supports(SAME_LOWERING),
        "the class has Sierra {} from Cairo {}. A class before Sierra {} is lowered with other \
         settings than hc-oracle uses. Build it again with a newer Scarb",
        old.sierra_version,
        old.compiler_version,
        SAME_LOWERING
    );
    ensure!(
        (old.program.type_declarations == program.type_declarations
            || (compute && program.type_declarations.starts_with(&old.program.type_declarations)))
            && program.libfunc_declarations.starts_with(&old.program.libfunc_declarations)
            && program.funcs.len() >= old.program.funcs.len(),
        "changed or removed original Sierra declarations"
    );
    let extra = &program.funcs[old.program.funcs.len()..];
    let first = old.program.libfunc_declarations.len();
    let added = &program.libfunc_declarations[first..];
    for (i, d) in added.iter().enumerate() {
        ensure!(d.id.id == u64::try_from(first + i)?, "invalid new declaration {i}");
    }
    let (declarations, others): (Vec<_>, Vec<_>) =
        added.iter().partition(|d| d.long_id.generic_id.0 == "function_call");
    ensure!(
        declarations.len() == extra.len()
            && others
                .iter()
                .all(|d| { (pass_gas && moves_gas(&old.program, d)) || (compute && computes(d)) }),
        "expected one new direct call declaration per helper"
    );
    // Existing selectors address only original function indices. Fresh functions
    // have new IDs, internal entries and exactly the signature of an old body.
    let mut last = program
        .funcs
        .iter()
        .take(old.program.funcs.len())
        .map(|f| f.entry_point.0)
        .max()
        .unwrap_or_default();
    for (i, (op, helper)) in declarations.iter().zip(extra).enumerate() {
        ensure!(
            helper.id.id == u64::try_from(old.program.funcs.len() + i)?
                && op.long_id.generic_args == [GenericArg::UserFunc(helper.id.clone())],
            "invalid internal helper declaration {i}"
        );
        ensure!(
            helper.entry_point.0 > last
                && helper.entry_point.0 < program.statements.len()
                && old
                    .program
                    .funcs
                    .iter()
                    .any(|f| f.signature == helper.signature && f.params == helper.params),
            "invalid internal helper entry or signature {i}"
        );
        last = helper.entry_point.0;
    }
    let points = &original.entry_points_by_type;
    let public: BTreeSet<_> = [&points.external, &points.l1_handler, &points.constructor]
        .into_iter()
        .flatten()
        .map(|e| e.function_idx)
        .collect();
    for (index, (before, after)) in old.program.funcs.iter().zip(&program.funcs).enumerate() {
        ensure!(
            before.id == after.id
                && ((before.signature == after.signature && before.params == after.params)
                    || (pass_gas
                        && !public.contains(&index)
                        && takes_gas(&old.program, before, after))),
            "changed function identity, signature or parameters at index {index}"
        );
        ensure!(
            after.entry_point.0 < program.statements.len(),
            "invalid function entry at index {index}"
        );
    }

    pack(original, &old, program)
}

/// The class `original` with another program, and with the versions of `old`.
fn pack(
    original: ContractClass,
    old: &ExtractedSierraProgram,
    program: &Program,
) -> Result<Vec<u8>> {
    let mut class = ContractClass::new(
        program,
        original.entry_points_by_type,
        original.abi,
        OrderedHashMap::default(),
    )?;
    // The class says which compiler made it, and the network lowers it by the rules of that version.
    // Upstream writes its own version, so the old one goes back. The checks below decode it again.
    let versions = original.sierra_program.get(..VERSIONS).context("a class without versions")?;
    class.sierra_program[..VERSIONS].clone_from_slice(versions);
    // A moved statement would invalidate the original debug locations.
    class.sierra_program_debug_info = None;
    ensure!(
        class.contract_class_version == original.contract_class_version,
        "repacking would change the contract class version"
    );
    let decoded = class.extract_sierra_program(false)?;
    ensure!(
        decoded.sierra_version == old.sierra_version
            && decoded.compiler_version == old.compiler_version,
        "repacking would change the Sierra or compiler version"
    );
    // Sierra ID equality ignores debug names. Compare the full serialized
    // program so that even those differences cannot escape the round trip.
    ensure!(
        serde_json::to_vec(&decoded.program)? == serde_json::to_vec(program)?,
        "repacked class did not round-trip the supplied Sierra program"
    );
    decoded.validate_version_compatible(ListSelector::DefaultList)?;
    let mut bytes = serde_json::to_vec(&class)?;
    CasmContractClass::from_contract_class(class, decoded, false, usize::MAX)?;
    bytes.push(b'\n');
    Ok(bytes)
}

/// A decoded program and its requested entry charges. An optional class
/// carries the independent Starknet wrapper's result for a parity check.
pub struct Trial {
    program: Program,
    config: MetadataComputationConfig,
    class: Option<CasmContractClass>,
    /// Versioned Sierra consumed by both backends.
    pub sierra: Vec<u8>,
    /// Fixed Const costs keyed by function entry statement.
    pub entries: BTreeMap<usize, i64>,
}

impl std::fmt::Debug for Trial {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Trial")
            .field("statements", &self.program.statements.len())
            .field("entries", &self.entries)
            .finish_non_exhaustive()
    }
}

impl Trial {
    /// Prepare metered, versioned Sierra with no entry constraints.
    pub fn ordinary(sierra: Vec<u8>) -> Result<Self> {
        let program = crate::sierra::from_json_str(std::str::from_utf8(&sierra)?)?;
        Ok(Self {
            program,
            config: MetadataComputationConfig::default(),
            class: None,
            entries: BTreeMap::new(),
            sierra,
        })
    }

    /// Extract both backend inputs before calling either compiler. This also
    /// permits a rejection comparison if the reference wrapper cannot lower.
    pub fn extract_class(source: &[u8]) -> Result<Self> {
        let class = read_class(source)?;
        let extracted = class.extract_sierra_program(false)?;
        Self::from_entries(&class, &extracted.program)
    }

    fn from_entries(class: &ContractClass, program: &Program) -> Result<Self> {
        let sierra = serde_json::to_vec(&program.clone().into_artifact())?;
        let mut trial = Self::ordinary(sierra)?;
        ensure!(&trial.program == program, "Sierra round trip changed the program");
        let points = &class.entry_points_by_type;
        for point in points.constructor.iter().chain(&points.external).chain(&points.l1_handler) {
            let func =
                trial.program.funcs.get(point.function_idx).context("invalid entry index")?;
            trial.entries.insert(func.entry_point.0, i64::from(ENTRY_POINT_COST));
        }
        trial.config = crate::casm::entry_config(&trial.program, &trial.entries)?;
        Ok(trial)
    }

    /// Decode a Starknet class and obtain the entry indices from its ABI
    /// table. The packaged class must agree with the provided Scarb output.
    pub fn starknet(source: &[u8], scarb: &[u8]) -> Result<Self> {
        let class: ContractClass = serde_json::from_slice(source)?;
        let extracted = class.extract_sierra_program(false)?;
        let mut trial = Self::from_entries(&class, &extracted.program)?;
        let packaged = CasmContractClass::from_contract_class(class, extracted, false, usize::MAX)?;
        let reference: CasmContractClass = serde_json::from_slice(scarb)?;
        ensure!(packaged.bytecode == reference.bytecode, "Scarb and oracle bytecode differ");
        ensure!(packaged.hints == reference.hints, "Scarb and oracle hints differ");
        ensure!(
            packaged.entry_points_by_type == reference.entry_points_by_type,
            "Scarb and oracle entries differ"
        );
        trial.class = Some(packaged);
        Ok(trial)
    }

    /// Timed path. Construct fresh state on every invocation.
    pub fn lower(&self) -> Result<AssembledCairoProgram> {
        let info = ProgramRegistryInfo::new(&self.program)?;
        let metadata = calc_metadata(&self.program, &info, self.config.clone())?;
        let options = SierraToCasmConfig { gas_usage_check: true, max_bytecode_size: usize::MAX };
        Ok(compile(&self.program, &info, &metadata, options)?.assemble())
    }

    /// Verify signed words modulo the class prime and all hint payloads.
    /// Hash the concatenation of 32-byte big-endian field words.
    pub fn check_class(&self, code: &AssembledCairoProgram) -> Result<Option<String>> {
        let Some(class) = &self.class else { return Ok(None) };
        ensure!(class.bytecode.len() == code.bytecode.len(), "class word count changed");
        ensure!(class.hints == code.hints, "class hint payloads changed");
        let prime = BigInt::from(class.prime.clone());
        let mut bytes = Vec::with_capacity(code.bytecode.len() * 32);
        for (pc, (word, expected)) in code.bytecode.iter().zip(&class.bytecode).enumerate() {
            let reduced = (word % &prime + &prime) % &prime;
            ensure!(reduced == BigInt::from(expected.value.clone()), "class differs at word {pc}");
            let field = expected.value.to_bytes_be();
            ensure!(field.len() <= 32, "oversized class word");
            bytes.resize(bytes.len() + 32 - field.len(), 0);
            bytes.extend_from_slice(&field);
        }
        Ok(Some(hc_core::sha256_hex(&bytes)))
    }

    /// Upstream artifact for additional compiler and gas metadata comparisons.
    pub fn class_json(&self) -> Result<Option<Vec<u8>>> {
        Ok(self.class.as_ref().map(serde_json::to_vec).transpose()?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn program(params: &str, results: &str) -> Program {
        let text = format!(
            "type felt252 = felt252; type GasBuiltin = GasBuiltin; type u8 = u8;
             libfunc redeposit_gas = redeposit_gas; libfunc withdraw_gas = withdraw_gas;
             libfunc store_gas = store_temp<GasBuiltin>; libfunc store = store_temp<felt252>;
             return(); f@0({params}) -> ({results});"
        );
        cairo_lang_sierra::ProgramParser::new().parse(&text).expect("a Sierra program")
    }

    #[test]
    fn a_class_of_an_older_compiler_keeps_its_version() -> Result<()> {
        let text = "type [0] = felt252; libfunc [0] = store_temp<[0]>;
             [0]([0]) -> ([0]); return([0]); [0]@0([0]: [0]) -> ([0]);";
        let program =
            cairo_lang_sierra::ProgramParser::new().parse(text).expect("a Sierra program");
        let mut class = ContractClass::new(
            &program,
            ContractEntryPoints::default(),
            None,
            OrderedHashMap::default(),
        )?;
        let program = class.extract_sierra_program(false)?.program;
        let versions = |class: &[u8]| -> Result<_> {
            let class: ContractClass = serde_json::from_slice(class)?;
            let found = class.extract_sierra_program(false)?;
            assert!(found.program == program);
            Ok((found.sierra_version.to_string(), found.compiler_version.to_string()))
        };
        let mut repack = |sierra_minor: u32, minor: u32| {
            class.sierra_program[1].value = sierra_minor.into();
            class.sierra_program[4].value = minor.into();
            repack_class(&serde_json::to_vec(&class)?, &program, Additions::default())
        };
        assert_eq!(versions(&repack(7, 18)?)?, ("1.7.0".into(), "2.18.0".into()));
        let why = repack(4, 5).expect_err("other settings").to_string();
        assert!(why.contains("Sierra 1.4.0 from Cairo 2.5.0"), "{why}");
        Ok(())
    }

    #[test]
    fn only_the_counter_may_join_a_signature() {
        let old = program("[0]: felt252", "felt252");
        let grows =
            |params, results| takes_gas(&old, &old.funcs[0], &program(params, results).funcs[0]);
        assert!(grows("[0]: felt252, [1]: GasBuiltin", "felt252, GasBuiltin"));
        for (params, results) in [
            ("[0]: felt252", "felt252"),
            ("[0]: felt252, [1]: GasBuiltin", "felt252"),
            ("[0]: felt252", "felt252, GasBuiltin"),
            ("[1]: GasBuiltin, [0]: felt252", "GasBuiltin, felt252"),
            ("[0]: felt252, [1]: u8", "felt252, u8"),
            ("[2]: felt252, [1]: GasBuiltin", "felt252, GasBuiltin"),
            ("[0]: felt252, [1]: GasBuiltin, [2]: GasBuiltin", "felt252, GasBuiltin, GasBuiltin"),
        ] {
            assert!(!grows(params, results), "{params} -> {results}");
        }
        let held = program("[0]: GasBuiltin", "GasBuiltin");
        let twice = program("[0]: GasBuiltin, [1]: GasBuiltin", "GasBuiltin, GasBuiltin");
        assert!(!takes_gas(&held, &held.funcs[0], &twice.funcs[0]));
    }

    #[test]
    fn only_gas_moves_may_be_declared() {
        let old = program("[0]: felt252", "felt252");
        let allowed: Vec<_> = old.libfunc_declarations.iter().map(|d| moves_gas(&old, d)).collect();
        assert_eq!(allowed, [true, false, true, false]);
    }

    #[test]
    fn computing_declarations_cannot_act() {
        let text = "type felt252 = felt252; type System = System;
             libfunc a = redeposit_gas; libfunc b = withdraw_gas; libfunc c = get_builtin_costs;
             libfunc d = storage_read_syscall; libfunc e = call_contract_syscall;
             libfunc f = function_call<user@g>; libfunc h = pedersen;
             libfunc i = dup<felt252>; libfunc j = felt252_mul; libfunc k = store_local<felt252>;
             return(); g@0() -> ();";
        let p = cairo_lang_sierra::ProgramParser::new().parse(text).expect("a Sierra program");
        let allowed: Vec<_> = p.libfunc_declarations.iter().map(computes).collect();
        assert_eq!(allowed, [[false; 7].as_slice(), &[true; 3]].concat());
    }
}
