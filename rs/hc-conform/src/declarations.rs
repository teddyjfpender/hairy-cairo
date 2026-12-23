//! Which declarations the backends accept, against upstream.
//!
//! Correct programs do not show a missing requirement on a generic argument. So this module
//! writes small programs that each declare one operation or one type, over a pool of types and
//! integers at the edges of the ranges, and asks upstream and both backends whether the
//! declarations are accepted. Only specialisation is compared: no operation is invoked.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result, bail, ensure};
use hc_compile::describe::Descriptions;
use hc_compile::registry::{Registry, RegistryError};
use hc_oracle::declarations::{Verdict, last_type, verdict};
use hc_oracle::sierra;
use hc_sierra::{
    Function, FunctionId, GenericArg, LibfuncDeclaration, LibfuncId, LongId, SierraProgram,
    Statement, TypeDeclaration, TypeId, TypeInfo, VarId,
};
use num_bigint::{BigInt, BigUint};
use serde_json::{Value, json};

/// Operations that the backends refuse in some cases that upstream accepts. The other direction is
/// always a failure.
const STRICTER: [&str; 2] = [
    // Upstream reads as many types as there are and ignores what follows them.
    "dummy_function_call",
    // Structs of circuit gates have no size here. No operation produces such a value.
    "struct_deconstruct",
];

/// A program with one declaration of interest.
struct Candidate {
    program: SierraProgram,
    /// Upstream's answer.
    accepted: bool,
    /// The answer of the backends. It is upstream's, unless the operation is in [`STRICTER`].
    expected: bool,
}

/// The programs by generic id.
pub struct Declarations {
    operations: BTreeMap<String, Vec<Candidate>>,
    types: Vec<Candidate>,
}

/// The types that exist, in an order in which each only mentions earlier ones.
#[derive(Default)]
struct Pool {
    ids: BTreeMap<LongId, TypeId>,
    types: Vec<TypeDeclaration>,
}

fn long(generic: &str, args: Vec<GenericArg>) -> LongId {
    LongId { generic: generic.into(), args }
}

fn int(n: impl Into<BigInt>) -> GenericArg {
    GenericArg::Value(n.into())
}

fn power(n: u32) -> BigInt {
    BigInt::from(1) << n
}

fn prime() -> BigInt {
    power(251) + 17 * power(192) + 1
}

// JSON --------------------------------------------------------------------------------------------

fn arg_json(arg: &GenericArg) -> Value {
    match arg {
        GenericArg::Type(t) => json!({"Type": {"id": t.0}}),
        GenericArg::Value(v) => {
            let (sign, digits) = v.to_u32_digits();
            let sign = match sign {
                num_bigint::Sign::Minus => -1,
                num_bigint::Sign::NoSign => 0,
                num_bigint::Sign::Plus => 1,
            };
            json!({"Value": [sign, digits]})
        }
        GenericArg::UserType(u) => json!({"UserType": {"id": u.to_u32_digits()}}),
        GenericArg::UserFunc(f) => json!({"UserFunc": {"id": f.0}}),
        GenericArg::Libfunc(l) => json!({"Libfunc": {"id": l.0}}),
    }
}

fn long_json(long: &LongId) -> Value {
    let args: Vec<_> = long.args.iter().map(arg_json).collect();
    json!({"generic_id": long.generic, "generic_args": args})
}

fn program_json(p: &SierraProgram) -> String {
    let types: Vec<_> = p
        .types
        .iter()
        .map(|d| {
            let info = d.info.map(|i| {
                json!({"storable": i.storable, "droppable": i.droppable,
                       "duplicatable": i.duplicatable, "zero_sized": i.zero_sized})
            });
            json!({"id": {"id": d.id.0}, "long_id": long_json(&d.long), "declared_type_info": info})
        })
        .collect();
    let libfuncs: Vec<_> = p
        .libfuncs
        .iter()
        .map(|d| json!({"id": {"id": d.id.0}, "long_id": long_json(&d.long)}))
        .collect();
    let statements: Vec<_> = p.statements.iter().map(|_| json!({"Return": []})).collect();
    let ids = |ts: &[TypeId]| ts.iter().map(|t| json!({"id": t.0})).collect::<Vec<_>>();
    let functions: Vec<_> = p
        .functions
        .iter()
        .map(|f| {
            let params = f.params.iter();
            json!({"id": {"id": f.id.0}, "entry_point": f.entry,
                   "signature": {"param_types": ids(&f.param_types), "ret_types": ids(&f.ret_types)},
                   "params": params.map(|(v, t)| json!({"id": {"id": v.0}, "ty": {"id": t.0}}))
                       .collect::<Vec<_>>()})
        })
        .collect();
    json!({"version": 1, "type_declarations": types, "libfunc_declarations": libfuncs,
           "statements": statements, "funcs": functions})
    .to_string()
}

// The pool ----------------------------------------------------------------------------------------

impl Pool {
    fn declaration(&self, t: TypeId) -> Option<&TypeDeclaration> {
        self.types.get(usize::try_from(t.0).ok()?)
    }

    fn close(&self, long: &LongId, needed: &mut BTreeSet<TypeId>) {
        for arg in &long.args {
            if let GenericArg::Type(t) = arg
                && needed.insert(*t)
                && let Some(d) = self.declaration(*t)
            {
                self.close(&d.long, needed);
            }
        }
    }

    /// The program that declares what these long ids mention.
    fn around<'a>(&self, longs: impl IntoIterator<Item = &'a LongId>) -> SierraProgram {
        let mut needed = BTreeSet::new();
        let mut functions = Vec::new();
        for long in longs {
            self.close(long, &mut needed);
            if long.args.iter().any(|a| matches!(a, GenericArg::UserFunc(_)))
                || self.needs_function(&needed)
            {
                // The one function: felt252 -> felt252.
                let felt = TypeId(0);
                needed.insert(felt);
                functions = vec![Function {
                    id: FunctionId(0),
                    param_types: vec![felt],
                    ret_types: vec![felt],
                    params: vec![(VarId(0), felt)],
                    entry: 0,
                }];
            }
        }
        SierraProgram {
            types: needed.iter().filter_map(|t| self.declaration(*t)).cloned().collect(),
            statements: functions.iter().map(|_| Statement::Return(vec![])).collect(),
            functions,
            ..SierraProgram::default()
        }
    }

    fn needs_function(&self, needed: &BTreeSet<TypeId>) -> bool {
        needed.iter().filter_map(|t| self.declaration(*t)).any(|d| d.long.generic == "Coupon")
    }

    /// The type with this long id, or `None` if upstream has no such type.
    fn intern(&mut self, long: &LongId) -> Result<Option<TypeId>> {
        if let Some(id) = self.ids.get(long) {
            return Ok(Some(*id));
        }
        let id = TypeId(self.types.len() as u64);
        let mut program = self.around([long]);
        let mut declaration = TypeDeclaration { id, long: long.clone(), info: None };
        program.types.push(declaration.clone());
        let Some([storable, droppable, duplicatable, zero_sized]) =
            last_type(&sierra::from_json_str(&program_json(&program))?)?
        else {
            return Ok(None);
        };
        declaration.info = Some(TypeInfo { storable, droppable, duplicatable, zero_sized });
        self.types.push(declaration);
        self.ids.insert(long.clone(), id);
        Ok(Some(id))
    }

    fn get(&mut self, generic: &str, args: Vec<GenericArg>) -> Result<GenericArg> {
        let long = long(generic, args);
        let id = self.intern(&long)?.with_context(|| format!("upstream has no type {long:?}"))?;
        Ok(GenericArg::Type(id))
    }

    /// As [`Pool::get`], and lists the type.
    fn add(
        &mut self,
        list: &mut Vec<GenericArg>,
        generic: &str,
        args: &[&GenericArg],
    ) -> Result<GenericArg> {
        let t = self.get(generic, args.iter().map(|a| (*a).clone()).collect())?;
        list.push(t.clone());
        Ok(t)
    }
}

/// Numeric types whose bounds decide a requirement, inclusive.
fn intervals() -> Vec<(BigInt, BigInt)> {
    let one = || BigInt::from(1);
    let (p, rc) = (prime(), power(128));
    // The largest factor whose product with 2^128 cannot wrap, and the target of `downcast`.
    let factor = &p / &rc;
    let gap = &p % (&rc - 1);
    let square = &factor * &factor;
    let mut out: Vec<(BigInt, BigInt)> = [
        (0_i64, 0_i64),
        (0, 1),
        (0, 2),
        (0, 4),
        (0, 5),
        (1, 1),
        (1, 2),
        (2, 9),
        (-1, 0),
        (-1, 1),
        (-5, -1),
        (-5, 5),
        (0, 2_147_483_646),
        (0, 2_147_483_647),
        (0, 4_294_967_295),
    ]
    .into_iter()
    .map(|(lo, hi)| (lo.into(), hi.into()))
    .collect();
    for low in [0, 1, 5] {
        for width in [&rc - 1, rc.clone(), &rc + 1] {
            out.push((low.into(), width + low - 1));
        }
        for edge in [&factor, &gap] {
            for change in -2..=1 {
                out.push((low.into(), edge + change));
            }
        }
    }
    for change in -2..=1 {
        out.push((0.into(), &square + change));
    }
    out.extend([
        (0.into(), power(96) - 1),
        (0.into(), power(96)),
        (factor.clone(), &rc - 1),
        (-&rc, -one()),
        (-&rc, 0.into()),
        (-one(), &rc - 2),
        (-one(), &rc - 1),
        (0.into(), &p - 1),
        (0.into(), &p - 2),
        (0.into(), &p - 3),
        (1.into(), &p - 1),
        (1 - &p, -one()),
        (1 - &p, 0.into()),
        (BigInt::from(-1000), &p - 1001),
    ]);
    out.sort();
    out.dedup();
    out
}

struct Types {
    numbers: Vec<GenericArg>,
    others: Vec<GenericArg>,
}

/// The user type ids of the descriptions.
fn tag(ds: &Descriptions, name: &str) -> Result<GenericArg> {
    let id: BigUint = ds.tag(name).with_context(|| format!("no tag {name}"))?.clone();
    Ok(GenericArg::UserType(id))
}

fn populate(pool: &mut Pool, ds: &Descriptions) -> Result<Types> {
    let mut numbers = vec![pool.get("felt252", vec![])?];
    let felt = numbers[0].clone();
    for name in ["u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128", "bytes31"] {
        numbers.push(pool.get(name, vec![])?);
    }
    let (byte, wide) = (numbers[1].clone(), numbers[5].clone());
    for (lo, hi) in intervals() {
        numbers.push(pool.get("BoundedInt", vec![int(lo), int(hi)])?);
    }
    let mut others = Vec::new();
    for name in [
        "RangeCheck",
        "RangeCheck96",
        "GasBuiltin",
        "GasReserve",
        "BuiltinCosts",
        "System",
        "SegmentArena",
        "Bitwise",
        "EcPoint",
        "EcState",
        "ContractAddress",
        "ClassHash",
        "StorageAddress",
        "StorageBaseAddress",
        "U128MulGuarantee",
        "Sha256StateHandle",
        "qm31",
        "CircuitModulus",
        "U96Guarantee",
        "CircuitFailureGuarantee",
    ] {
        others.push(pool.get(name, vec![])?);
    }
    others.push(pool.get("BoundedIntGuarantee", vec![int(0), int(u32::MAX)])?);
    others.push(pool.get("Coupon", vec![GenericArg::UserFunc(FunctionId(0))])?);
    composites(pool, ds, &numbers, [&byte, &wide], &mut others)?;
    circuits(pool, &tag(ds, "tuple")?, &mut others)?;
    for constant in constants(pool, ds, &felt, &wide, &byte)? {
        if let Some(t) = pool.intern(&constant)? {
            others.push(GenericArg::Type(t));
        }
    }
    others.sort();
    others.dedup();
    Ok(Types { numbers, others })
}

/// Containers, structs and enums over a few types.
fn composites(
    pool: &mut Pool,
    ds: &Descriptions,
    numbers: &[GenericArg],
    [byte, wide]: [&GenericArg; 2],
    out: &mut Vec<GenericArg>,
) -> Result<()> {
    let (felt, tuple) = (&numbers[0], tag(ds, "tuple")?);
    let unit = pool.add(out, "Struct", &[&tuple])?;
    let array = pool.add(out, "Array", &[felt])?;
    let nested = pool.add(out, "Array", &[&array])?;
    let shot = pool.add(out, "Snapshot", &[&array])?;
    pool.add(out, "Snapshot", &[&nested])?;
    for t in [byte, wide, &shot] {
        pool.add(out, "Array", &[t])?;
    }
    for t in [felt, &unit, &array, wide] {
        let boxed = pool.add(out, "Box", &[t])?;
        pool.add(out, "Box", &[&boxed])?;
        pool.add(out, "Nullable", &[t])?;
        pool.add(out, "Uninitialized", &[t])?;
        pool.add(out, "NonZero", &[t])?;
    }
    let mut structs = Vec::new();
    for members in [
        vec![felt],
        vec![felt; 2],
        vec![felt; 8],
        vec![felt, byte],
        vec![byte, &array],
        vec![&array; 2],
        vec![&shot; 2],
        vec![&unit; 2],
        vec![wide; 2],
    ] {
        let mut args = vec![&tuple];
        args.extend(members);
        structs.push(pool.add(out, "Struct", &args)?);
    }
    for (name, n) in [("u256", 2), ("u512", 4)] {
        let name = tag(ds, name)?;
        let mut args = vec![&name];
        args.extend(vec![wide; n]);
        structs.push(pool.add(out, "Struct", &args)?);
    }
    let (boolean, custom) = (tag(ds, "bool")?, GenericArg::UserType(BigUint::from(7_u32)));
    let mut enums = Vec::new();
    for (name, variants) in [
        (&boolean, vec![&unit; 2]),
        (&custom, vec![]),
        (&custom, vec![&unit]),
        (&custom, vec![felt]),
        (&custom, vec![felt, &unit]),
        (&custom, vec![&unit; 3]),
        (&custom, vec![&array, &unit, wide]),
    ] {
        let mut args = vec![name];
        args.extend(variants);
        enums.push(pool.add(out, "Enum", &args)?);
    }
    for t in structs.iter().chain(&enums) {
        pool.add(out, "Box", &[t])?;
    }
    for t in [&structs[4], &enums[6]] {
        let shot = pool.add(out, "Snapshot", &[t])?;
        pool.add(out, "Box", &[&shot])?;
        pool.add(out, "Array", &[&shot])?;
    }
    for t in [&structs[9], &structs[10]] {
        pool.add(out, "NonZero", &[t])?;
    }
    for t in numbers.iter().filter(|t| **t != *felt).step_by(3) {
        pool.add(out, "NonZero", &[t])?;
    }
    for t in [felt, byte, &enums[0]] {
        for generic in ["Felt252Dict", "Felt252DictEntry", "SquashedFelt252Dict"] {
            pool.add(out, generic, &[t])?;
        }
    }
    pool.add(out, "IntRange", &[byte])?;
    Ok(())
}

/// A small circuit and its values.
fn circuits(pool: &mut Pool, tuple: &GenericArg, out: &mut Vec<GenericArg>) -> Result<()> {
    let input = pool.add(out, "CircuitInput", &[&int(0)])?;
    let second = pool.add(out, "CircuitInput", &[&int(1)])?;
    let gate = pool.add(out, "MulModGate", &[&input, &second])?;
    let inverse = pool.add(out, "InverseGate", &[&gate])?;
    let outputs = pool.add(out, "Struct", &[tuple, &gate, &inverse])?;
    let circuit = pool.add(out, "Circuit", &[&outputs])?;
    for generic in [
        "CircuitData",
        "CircuitInputAccumulator",
        "CircuitOutputs",
        "CircuitPartialOutputs",
        "CircuitDescriptor",
    ] {
        pool.add(out, generic, &[&circuit])?;
    }
    for n in 1..=4 {
        pool.add(out, "U96LimbsLtGuarantee", &[&int(n)])?;
    }
    Ok(())
}

/// Constants, some of them invalid.
fn constants(
    pool: &mut Pool,
    ds: &Descriptions,
    felt: &GenericArg,
    wide: &GenericArg,
    byte: &GenericArg,
) -> Result<Vec<LongId>> {
    let constant = |t: &GenericArg, data: Vec<GenericArg>| {
        let mut args = vec![t.clone()];
        args.extend(data);
        long("Const", args)
    };
    let mut out = Vec::new();
    let p = prime();
    for (t, values) in [
        (felt.clone(), vec![0.into(), 1.into(), -&p, 1 - &p, &p - 1, p.clone()]),
        (wide.clone(), vec![(-1).into(), 0.into(), 1.into(), power(128) - 1, power(128)]),
        (byte.clone(), vec![0.into(), 1.into(), 255.into(), 256.into()]),
        (pool.get("i8", vec![])?, vec![(-129).into(), (-128).into(), 127.into(), 128.into()]),
        (pool.get("bytes31", vec![])?, vec![(-1).into(), 0.into(), power(248) - 1, power(248)]),
        (pool.get("ContractAddress", vec![])?, vec![(-1).into(), power(251) - 1, power(251)]),
        (pool.get("ClassHash", vec![])?, vec![(-1).into(), 1.into(), power(251) - 1, power(251)]),
        (pool.get("StorageAddress", vec![])?, vec![0.into()]),
        (pool.get("RangeCheck", vec![])?, vec![0.into()]),
        (
            pool.get("BoundedInt", vec![int(1), int(2)])?,
            vec![0.into(), 1.into(), 2.into(), 3.into()],
        ),
    ] {
        out.push(constant(&t, vec![]));
        out.push(constant(&t, vec![int(1), int(1)]));
        out.push(constant(&t, vec![t.clone()]));
        out.extend(values.into_iter().map(|v| constant(&t, vec![int(v)])));
    }
    let leaf = |pool: &mut Pool, t: &GenericArg, v: i32| pool.get("Const", vec![t.clone(), int(v)]);
    let (zero, one, small) = (leaf(pool, wide, 0)?, leaf(pool, wide, 1)?, leaf(pool, byte, 1)?);
    let (nought, unity) = (leaf(pool, felt, 0)?, leaf(pool, felt, 1)?);
    let tuple = tag(ds, "tuple")?;
    let pair = pool.get("Struct", vec![tuple.clone(), wide.clone(), wide.clone()])?;
    let u256 = pool.get("Struct", vec![tag(ds, "u256")?, wide.clone(), wide.clone()])?;
    let mixed = pool.get("Struct", vec![tag(ds, "u256")?, wide.clone(), byte.clone()])?;
    for t in [&pair, &u256, &mixed] {
        let nz = pool.get("NonZero", vec![t.clone()])?;
        for data in [
            vec![],
            vec![zero.clone()],
            vec![zero.clone(); 2],
            vec![zero.clone(), one.clone()],
            vec![one.clone(), zero.clone()],
            vec![zero.clone(), small.clone()],
            vec![one.clone(); 3],
            vec![int(1), int(1)],
        ] {
            let whole = constant(t, data);
            out.push(whole.clone());
            if let Some(whole) = pool.intern(&whole)? {
                out.push(constant(&nz, vec![GenericArg::Type(whole)]));
            }
        }
    }
    for (t, values) in [(felt, [&nought, &unity, &one]), (wide, [&zero, &one, &small])] {
        let nz = pool.get("NonZero", vec![t.clone()])?;
        out.extend(values.map(|v| constant(&nz, vec![v.clone()])));
        out.push(constant(&nz, vec![]));
        out.push(constant(&nz, vec![int(1)]));
        out.push(constant(&nz, vec![t.clone()]));
    }
    let sum = pool.get(
        "Enum",
        vec![GenericArg::UserType(BigUint::from(7_u32)), wide.clone(), byte.clone()],
    )?;
    for i in -1..=2 {
        for v in [&one, &small, wide] {
            out.push(constant(&sum, vec![int(i), v.clone()]));
        }
    }
    out.push(constant(&sum, vec![int(0)]));
    let point = pool.get("EcPoint", vec![])?;
    let nz = pool.get("NonZero", vec![point.clone()])?;
    // The generator of the STARK curve.
    let decimal = |s: &str| BigInt::parse_bytes(s.as_bytes(), 16).context("a hexadecimal number");
    let x = decimal("1ef15c18599971b7beced415a40f0c7deacfd9b0d1819e03d723d8bc943cfca")?;
    let y = decimal("5668060aa49730b7be4801df46ec62de53ecd11abe43a32873000c36e8dc1f")?;
    for (x, y) in [
        (0.into(), 0.into()),
        (x.clone(), y.clone()),
        (x.clone(), &y + 1),
        (&x + &p, y.clone()),
        (x, y - &p),
        (0.into(), 1.into()),
    ] {
        let value = constant(&point, vec![int(x), int(y)]);
        out.push(value.clone());
        if let Some(value) = pool.intern(&value)? {
            out.push(constant(&nz, vec![GenericArg::Type(value)]));
        }
    }
    out.push(constant(&point, vec![int(0)]));
    out.push(long("Const", vec![]));
    out.push(long("Const", vec![int(1)]));
    Ok(out)
}

/// Integers at the edges of what the descriptions require.
fn integers() -> Vec<BigInt> {
    let mut out: Vec<BigInt> = (-1..=5).map(BigInt::from).collect();
    for edge in [
        power(7),
        power(8),
        power(15),
        power(16),
        power(31),
        power(32),
        power(63),
        power(64),
        power(127),
        power(128),
        power(248),
        power(251) - 256,
        power(251),
        prime(),
    ] {
        for change in -2..=1 {
            out.push(&edge + change);
            out.push(-&edge - change);
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Argument lists of this shape: `T` a type, `n` an integer, `f` a function, `*` the rest.
fn arguments(shape: &str, pool: &mut Pool, types: &Types) -> Result<Vec<Vec<GenericArg>>> {
    let function = |n| GenericArg::UserFunc(FunctionId(n));
    let felt = types.numbers[0].clone();
    let all = || types.numbers.iter().chain(&types.others);
    let ints = || integers().into_iter().map(GenericArg::Value);
    let mut out: Vec<Vec<GenericArg>> = match shape {
        "" => vec![vec![]],
        "T" => all().map(|t| vec![t.clone()]).collect(),
        "n" => ints().map(|n| vec![n]).collect(),
        "f" => vec![vec![function(0)], vec![function(1)]],
        "nn" => {
            let few = [-1, 0, 1, 2, i64::from(u32::MAX) - 1, i64::from(u32::MAX), 1 << 32];
            few.iter().flat_map(|a| few.map(|b| vec![int(*a), int(b)])).collect()
        }
        "nnnn" => {
            let edges = [-1_i64, 0, 1, (1 << 31) - 2, (1 << 31) - 1, 1 << 31];
            (0..4)
                .flat_map(|i| {
                    edges.map(|v| {
                        let mut four = vec![int(1); 4];
                        four[i] = int(v);
                        four
                    })
                })
                .collect()
        }
        "TT" => {
            let mut out = Vec::new();
            let few = [&types.numbers[0], &types.numbers[1], &types.others[0]];
            for a in all() {
                let number = types.numbers.contains(a);
                for b in if number { types.numbers.iter().collect() } else { few.to_vec() } {
                    out.push(vec![a.clone(), b.clone()]);
                    if !number {
                        out.push(vec![b.clone(), a.clone()]);
                    }
                }
            }
            // `NonZero` operands occur in pairs.
            let nonzero: Vec<_> = types.others.iter().filter(|t| pool.is(t, "NonZero")).collect();
            for a in &nonzero {
                out.extend(nonzero.iter().map(|b| vec![(*a).clone(), (*b).clone()]));
            }
            // Gates of a circuit.
            for a in types.others.iter().filter(|t| pool.is(t, "Circuit")) {
                out.extend(types.others.iter().map(|b| vec![a.clone(), b.clone()]));
            }
            out
        }
        "Tn" => {
            let mut out = Vec::new();
            for t in all() {
                let mut values = integers();
                if let Some((lo, hi)) = pool.interval(t) {
                    for change in -1..=1 {
                        values.push(&lo + change);
                        values.push(&hi + change);
                        values.push(&lo + power(128) + change);
                        values.push(&hi + 1 - power(128) + change);
                    }
                    values.sort();
                    values.dedup();
                }
                out.extend(values.into_iter().map(|n| vec![t.clone(), GenericArg::Value(n)]));
            }
            out
        }
        "fn*" => {
            let head = |rest: &[GenericArg]| [&[function(0), int(0)], rest].concat();
            vec![
                head(&[int(0), int(0)]),
                head(&[int(1), felt.clone(), int(1), felt.clone()]),
                head(&[int(1), felt.clone(), int(2), felt.clone()]),
                head(&[int(1), int(1), int(1), felt.clone()]),
                head(&[int(1), felt.clone(), int(1), int(1)]),
                head(&[int(-1), int(0)]),
                head(&[int(0)]),
                head(&[]),
            ]
        }
        _ => bail!("no declarations for the generic arguments `{shape}`"),
    };
    // Too few, too many, and arguments of another kind.
    let first = out[0].clone();
    if let Some((_, short)) = first.split_last() {
        out.push(short.to_vec());
        for other in [int(1), felt.clone(), function(0), GenericArg::UserType(1_u32.into())] {
            let mut changed = first.clone();
            changed[0] = other;
            out.push(changed);
        }
    }
    out.push([first, vec![felt]].concat());
    Ok(out)
}

impl Pool {
    fn long(&self, arg: &GenericArg) -> Option<&LongId> {
        let GenericArg::Type(t) = arg else { return None };
        self.declaration(*t).map(|d| &d.long)
    }

    fn is(&self, arg: &GenericArg, generic: &str) -> bool {
        self.long(arg).is_some_and(|l| l.generic == generic)
    }

    /// The bounds of a `BoundedInt`, or of one inside `NonZero`.
    fn interval(&self, arg: &GenericArg) -> Option<(BigInt, BigInt)> {
        let long = self.long(arg)?;
        match (long.generic.as_str(), long.args.as_slice()) {
            ("NonZero", [inner]) => self.interval(inner),
            ("BoundedInt", [GenericArg::Value(lo), GenericArg::Value(hi)]) => {
                Some((lo.clone(), hi.clone()))
            }
            _ => None,
        }
    }
}

// Comparison --------------------------------------------------------------------------------------

fn upstream(program: &SierraProgram) -> Result<Verdict> {
    verdict(&sierra::from_json_str(&program_json(program))?)
}

/// The program that declares this operation, with every type that upstream or the description
/// asks for, and upstream's verdict. `lax` is the descriptions without their requirements, so that
/// no refusal by the shipped ones is due to a type that is only absent.
fn candidate(
    pool: &mut Pool,
    operation: &LongId,
    [shipped, lax]: [&Descriptions; 2],
) -> Result<Candidate> {
    let mut extra: Vec<LongId> = Vec::new();
    loop {
        let mut program = pool.around(extra.iter().chain([operation]));
        let declared: BTreeSet<_> = program.types.iter().map(|d| d.id).collect();
        for t in &extra {
            let id = pool.ids[t];
            if !declared.contains(&id) {
                program.types.extend(pool.declaration(id).cloned());
            }
        }
        program.libfuncs = vec![LibfuncDeclaration { id: LibfuncId(0), long: operation.clone() }];
        let verdict = upstream(&program)?;
        let mut missing = Vec::new();
        if let Verdict::Undeclared(long) = &verdict {
            missing.push(hc_sierra::json::long_id(long)?);
        }
        if let Err(RegistryError::MissingDeclaration(_, long)) = Registry::described(&program, lax)
        {
            missing.push(long);
        }
        let mut progress = false;
        for long in missing {
            let named = long.args.iter().all(|a| match a {
                GenericArg::Type(t) => pool.declaration(*t).is_some(),
                _ => true,
            });
            if named && !extra.contains(&long) && pool.intern(&long)?.is_some() {
                extra.push(long);
                progress = true;
            }
        }
        if !progress {
            let accepted = verdict == Verdict::Accepted;
            let stricter = STRICTER.contains(&operation.generic.as_str());
            let expected = accepted && (!stricter || accepts(&program, shipped));
            return Ok(Candidate { program, accepted, expected });
        }
    }
}

/// Valid types with their properties or one of them changed, and types that may not exist.
fn type_candidates(pool: &mut Pool, ds: &Descriptions, types: &Types) -> Result<Vec<Candidate>> {
    let flags = |bits: u8| TypeInfo {
        storable: bits & 1 != 0,
        droppable: bits & 2 != 0,
        duplicatable: bits & 4 != 0,
        zero_sized: bits & 8 != 0,
    };
    let mut wanted: BTreeSet<LongId> = pool.ids.keys().cloned().collect();
    let all: Vec<_> = types.numbers.iter().chain(&types.others).cloned().collect();
    let (felt, wide, byte) = (&types.numbers[0], &types.numbers[5], &types.numbers[1]);
    wanted.extend(constants(pool, ds, felt, wide, byte)?);
    let tuple = tag(ds, "tuple")?;
    let input = all.iter().find(|t| pool.is(t, "CircuitInput")).context("no circuit input")?;
    for t in &all {
        for generic in [
            "Box",
            "Nullable",
            "Array",
            "Snapshot",
            "NonZero",
            "Uninitialized",
            "IntRange",
            "Felt252Dict",
            "Felt252DictEntry",
            "SquashedFelt252Dict",
            "CircuitData",
            "CircuitInputAccumulator",
            "CircuitOutputs",
            "CircuitPartialOutputs",
            "CircuitDescriptor",
            "InverseGate",
            "Circuit",
        ] {
            wanted.insert(long(generic, vec![t.clone()]));
        }
        for generic in ["AddModGate", "SubModGate", "MulModGate"] {
            wanted.insert(long(generic, vec![t.clone(), input.clone()]));
            wanted.insert(long(generic, vec![input.clone(), t.clone()]));
        }
        for generic in ["Struct", "Enum"] {
            wanted.insert(long(generic, vec![tuple.clone(), t.clone(), felt.clone()]));
            wanted.insert(long(generic, vec![tuple.clone(), t.clone(), t.clone()]));
        }
    }
    let p = prime();
    for (lo, hi) in [
        (5.into(), 3.into()),
        (0.into(), p.clone()),
        (-&p, 0.into()),
        (-&p, -&p + 5),
        (-BigInt::from(1), &p - 1),
        (1 - &p, 1.into()),
        (&p + 1, &p + 5),
    ] {
        wanted.insert(long("BoundedInt", vec![int(lo), int(hi)]));
    }
    for (lo, hi) in [(0, 1), (1, i64::from(u32::MAX)), (0, i64::from(u32::MAX) + 1)] {
        wanted.insert(long("BoundedIntGuarantee", vec![int(lo), int(hi)]));
    }
    for n in [-1, 0, 5] {
        wanted.insert(long("U96LimbsLtGuarantee", vec![int(n)]));
    }
    wanted.insert(long("CircuitInput", vec![int(-1)]));
    let mut out = Vec::new();
    for long in wanted {
        let around = pool.around([&long]);
        let actual = pool.intern(&long)?.and_then(|t| pool.declaration(t)?.info);
        let infos = match actual {
            Some(info) => {
                let bits = (0..16).find(|b| flags(*b) == info).context("properties")?;
                (0..4).map(|i| flags(bits ^ (1 << i))).chain([info]).collect()
            }
            // What such a type would declare.
            None => [7, 3, 1, 2, 0, 8, 10, 15].map(flags).to_vec(),
        };
        for info in infos {
            let mut program = around.clone();
            let id = TypeId(u64::from(u32::MAX));
            program.types.push(TypeDeclaration { id, long: long.clone(), info: Some(info) });
            let accepted = upstream(&program)? == Verdict::Accepted;
            ensure!(accepted == (actual == Some(info)), "upstream disagrees with itself: {long:?}");
            out.push(Candidate { program, accepted, expected: accepted });
        }
    }
    // The same type twice, with two ids and with one.
    let felt = pool.types[0].clone();
    for id in [TypeId(1), felt.id] {
        let types = vec![felt.clone(), TypeDeclaration { id, ..felt.clone() }];
        let program = SierraProgram { types, ..SierraProgram::default() };
        let accepted = upstream(&program)? == Verdict::Accepted;
        out.push(Candidate { program, accepted, expected: accepted });
    }
    Ok(out)
}

fn accepts(program: &SierraProgram, ds: &Descriptions) -> bool {
    Registry::described(program, ds).is_ok()
}

fn show(candidate: &Candidate) -> String {
    let p = &candidate.program;
    let text = hc_sierra::render(p);
    let kind = if p.libfuncs.is_empty() { "type " } else { "libfunc " };
    let last = text.lines().rfind(|l| l.starts_with(kind)).unwrap_or_default().to_owned();
    format!("{last} (upstream accepts: {})\n{text}", candidate.accepted)
}

impl Declarations {
    /// Writes the programs and asks upstream about each.
    pub fn generate(ds: &Descriptions) -> Result<Self> {
        let mut pool = Pool::default();
        let types = populate(&mut pool, ds)?;
        let lax = ds.without_requirements();
        let mut operations = BTreeMap::new();
        for (id, _) in ds.ids() {
            let shape = ds.shape(id).context("missing operation")?;
            let candidates = arguments(&shape, &mut pool, &types)?
                .into_iter()
                .map(|args| candidate(&mut pool, &long(id, args), [ds, &lax]))
                .collect::<Result<_>>()?;
            operations.insert(id.to_owned(), candidates);
        }
        let types = type_candidates(&mut pool, ds, &types)?;
        Ok(Self { operations, types })
    }

    fn all(&self) -> impl Iterator<Item = &Candidate> {
        self.operations.values().flatten().chain(&self.types)
    }

    /// Whether these descriptions accept other declarations of the operation than upstream.
    pub fn exposes(&self, ds: &Descriptions, operation: &str) -> bool {
        let candidates = self.operations.get(operation).into_iter().flatten();
        candidates.into_iter().any(|c| accepts(&c.program, ds) != c.expected)
    }

    /// Compares both backends with upstream. Returns the number of differences.
    pub fn compare(&self, ds: &Descriptions, haskell: Option<(&Path, &Path)>) -> Result<usize> {
        let mut failures = 0;
        // Two examples of each kind.
        let mut shown: BTreeMap<_, usize> = BTreeMap::new();
        let mut report = |backend: &str, candidate: &Candidate| {
            failures += 1;
            let p = &candidate.program;
            let generic = match (p.libfuncs.last(), p.types.last()) {
                (Some(d), _) => d.long.generic.clone(),
                (None, d) => d.map(|d| d.long.generic.clone()).unwrap_or_default(),
            };
            let count = shown.entry((backend.to_owned(), generic, candidate.accepted)).or_default();
            *count += 1;
            if *count <= 2 {
                println!("FAIL {backend}: {}", show(candidate));
            }
        };
        for candidate in self.all().filter(|c| accepts(&c.program, ds) != c.expected) {
            report("rust", candidate);
        }
        if let Some((binary, scratch)) = haskell {
            fs::create_dir_all(scratch)?;
            let path = scratch.join("declarations.jsonl");
            let lines: Vec<_> = self.all().map(|c| program_json(&c.program)).collect();
            fs::write(&path, lines.join("\n") + "\n")?;
            let output = Command::new(binary).arg("declarations").arg(&path).output()?;
            ensure!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            let text = String::from_utf8(output.stdout)?;
            ensure!(text.lines().count() == lines.len(), "the Haskell backend skipped a program");
            for (candidate, line) in self.all().zip(text.lines()) {
                if (line == "accepted") != candidate.expected {
                    report("haskell", candidate);
                }
            }
            fs::remove_file(path)?;
        }
        let stricter = self.all().filter(|c| c.accepted && !c.expected).count();
        let accepted = self.all().filter(|c| c.accepted).count();
        println!(
            "declarations: {} of operations and {} of types, {accepted} accepted upstream, \
             {stricter} of them refused on purpose, {} backends, {failures} differences",
            self.operations.values().map(Vec::len).sum::<usize>(),
            self.types.len(),
            1 + usize::from(haskell.is_some()),
        );
        Ok(failures)
    }
}
