//! Sierra arithmetic circuit layout and specialisation (2.19.6,
//! extensions/modules/circuit.rs and sierra-type-size/src/lib.rs).
//! The graph is a DAG of type declarations. Work on IDs alone so neither
//! debug names nor declaration order can affect the offset table.

use std::collections::{BTreeMap, BTreeSet};

use super::{
    BigInt, BranchSig, CoreType, GenericArg, Kind, Libfunc, LongId, One, RefInfo, RegistryError,
    SierraApChange::Known, SierraProgram, Signature, Signed, Spec, Specializer, TypeId, Zero,
    cast_sig, non_branch, out, tuple_user_type, user_type,
};

#[derive(Clone, Debug)]
pub(super) struct Layout {
    inputs: usize,
    positions: BTreeMap<TypeId, usize>,
    adds: Vec<[usize; 3]>,
    muls: Vec<[usize; 3]>,
}

impl Layout {
    fn input_end(&self) -> usize {
        (self.inputs + 1) * 4
    }
    fn cells(&self) -> usize {
        self.input_end() + 4 * self.positions.len()
    }
    fn descriptor(&self) -> Vec<BigInt> {
        self.adds.iter().chain(&self.muls).flatten().map(|n| BigInt::from(n * 4)).collect()
    }
}

fn error(msg: &str) -> RegistryError {
    RegistryError::Specialization("Circuit".into(), msg.into())
}

pub(super) fn circuit_type(id: &LongId) -> Option<CoreType> {
    use GenericArg::{Type, Value};
    let cells = match (id.generic.as_str(), id.args.as_slice()) {
        ("Circuit" | "InverseGate", [Type(_)])
        | ("AddModGate" | "SubModGate" | "MulModGate", [Type(_), Type(_)]) => None,
        ("CircuitInput", [Value(i)]) if !i.is_negative() => None,
        ("CircuitInputAccumulator", [Type(_)]) => Some(2),
        ("CircuitData", [Type(_)]) | ("U96Guarantee", []) => Some(1),
        ("CircuitDescriptor", [Type(_)]) | ("CircuitModulus", []) => Some(4),
        ("CircuitOutputs", [Type(_)]) => Some(5),
        ("CircuitPartialOutputs", [Type(_)]) => Some(6),
        ("CircuitFailureGuarantee", []) => Some(8),
        ("U96LimbsLtGuarantee", [Value(k)]) => {
            let n = usize::try_from(k).ok()?;
            if !(1..=4).contains(&n) {
                return None;
            }
            Some(2 * n)
        }
        _ => return None,
    };
    Some(CoreType::Circuit(cells))
}

pub(super) fn layouts(program: &SierraProgram) -> Spec<BTreeMap<TypeId, Layout>> {
    let types: BTreeMap<_, _> = program.types.iter().map(|t| (t.id, &t.long)).collect();
    let mut layouts = BTreeMap::new();
    for d in &program.types {
        if d.long.generic != "Circuit" {
            continue;
        }
        let [GenericArg::Type(tuple)] = d.long.args.as_slice() else {
            return Err(error("expected output tuple"));
        };
        let ty = types.get(tuple).ok_or_else(|| error("missing output tuple"))?;
        if ty.generic != "Struct" || ty.args.first() != Some(&tuple_user_type()) {
            return Err(error("expected circuit output tuple"));
        }
        let roots = ty
            .args
            .iter()
            .skip(1)
            .map(|a| {
                if let GenericArg::Type(t) = a {
                    Ok(*t)
                } else {
                    Err(error("invalid circuit output"))
                }
            })
            .collect::<Spec<Vec<_>>>()?;
        layouts.insert(d.id, layout(&types, &roots)?);
    }
    Ok(layouts)
}

fn layout(types: &BTreeMap<TypeId, &LongId>, roots: &[TypeId]) -> Spec<Layout> {
    use GenericArg::{Type, Value};
    // Postorder traversal from the rightmost result. Keep the active and
    // completed sets separate so a shared subgraph is emitted exactly once.
    let mut active = BTreeSet::new();
    let mut done = BTreeSet::new();
    let mut stack: Vec<_> = roots.iter().map(|&t| (t, false)).collect();
    let mut inputs = BTreeMap::new();
    let mut order = vec![];
    while let Some((t, leaving)) = stack.pop() {
        if done.contains(&t) {
            continue;
        }
        if leaving {
            active.remove(&t);
            done.insert(t);
            order.push(t);
            continue;
        }
        if !active.insert(t) {
            return Err(error("cycle in circuit gates"));
        }
        let node = types.get(&t).ok_or_else(|| error("missing gate"))?;
        stack.push((t, true));
        match (node.generic.as_str(), node.args.as_slice()) {
            ("CircuitInput", [Value(n)]) => {
                let i = usize::try_from(n).map_err(|_| error("bad input index"))?;
                if inputs.insert(i, t).is_some() {
                    return Err(error("duplicate circuit input"));
                }
            }
            ("AddModGate" | "SubModGate" | "MulModGate", [Type(x), Type(y)]) => {
                stack.push((*x, false));
                stack.push((*y, false));
            }
            ("InverseGate", [Type(x)]) => stack.push((*x, false)),
            _ => return Err(error("invalid circuit gate")),
        }
    }
    let count = inputs.len();
    if count == 0 || inputs.keys().copied().ne(0..count) {
        return Err(error("inputs must be numbered from zero without gaps"));
    }
    // Value 0 is the multiplicative identity. Raw inputs precede reduced inputs.
    let mut result =
        Layout { inputs: count, positions: BTreeMap::new(), adds: vec![], muls: vec![] };
    for (i, t) in inputs {
        let offset = 1 + count + i;
        result.positions.insert(t, offset);
        result.muls.push([0, 1 + i, offset]);
    }
    for t in order {
        let gate = types[&t];
        let out = 1 + count + result.positions.len();
        let pos = |id: &TypeId| result.positions[id];
        match (gate.generic.as_str(), gate.args.as_slice()) {
            ("CircuitInput", _) => continue,
            ("AddModGate", [Type(x), Type(y)]) => result.adds.push([pos(x), pos(y), out]),
            ("SubModGate", [Type(x), Type(y)]) => result.adds.push([out, pos(y), pos(x)]),
            ("MulModGate", [Type(x), Type(y)]) => result.muls.push([pos(x), pos(y), out]),
            ("InverseGate", [Type(x)]) => result.muls.push([out, pos(x), 0]),
            _ => return Err(error("invalid circuit gate")),
        }
        result.positions.insert(t, out);
    }
    Ok(result)
}

/// Circuit instructions carry their resolved sizes, never producer-provided counts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CircuitOp {
    /// Validate a modulus greater than one.
    Modulus,
    /// Reserve the values buffer (input end and total cells).
    Init(usize, usize),
    /// Feed one four-limb input.
    Input,
    /// Relocatable descriptor, add gate count, mul gate count and offsets.
    Descriptor(TypeId, usize, usize, Vec<BigInt>),
    /// Evaluate (input end, add count, mul count).
    Eval(usize, usize, usize),
    /// Fetch a value at the given cell offset.
    Output(usize),
    /// Verify a failed inverse witness.
    Failure,
    /// One range-check96 write.
    Verify,
    /// Compare high limbs or discharge a single limb.
    Compare(usize),
    /// Direct comparison of all limbs with a range-check96 write.
    CompareAll(usize),
}

pub(super) const IDS: &[&str] = &[
    "try_into_circuit_modulus",
    "init_circuit_data",
    "into_u96_guarantee",
    "add_circuit_input",
    "get_circuit_descriptor",
    "eval_circuit",
    "get_circuit_output",
    "circuit_failure_guarantee_verify",
    "u96_guarantee_verify",
    "u96_limbs_less_than_guarantee_verify",
    "u96_limbs_less_than_guarantee_verify_v2",
    "u96_single_limb_less_than_guarantee_verify",
];

impl Specializer<'_> {
    fn layout(&self, t: TypeId) -> Spec<&Layout> {
        self.r.circuits.get(&t).ok_or_else(|| error("unknown circuit type"))
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn circuit(&self) -> Spec<Libfunc> {
        use CircuitOp as C;
        use RefInfo::{Deferred, NewTempVar, PartialParam, SameAsParam, SimpleDerefs};
        let scalar = |name| self.concrete(name, vec![]);
        let wrapped = |name, t| self.concrete(name, vec![GenericArg::Type(t)]);
        let limb = || self.bounded_int(BigInt::zero(), (BigInt::one() << 96) - 1);
        let lt = |n: usize| self.concrete("U96LimbsLtGuarantee", vec![GenericArg::Value(n.into())]);
        let four = |tag, ty| {
            let mut args = vec![tag];
            args.extend(std::iter::repeat_n(GenericArg::Type(ty), 4));
            self.concrete("Struct", args)
        };
        let branch = |vars| BranchSig { vars, ap_change: Known(false) };
        let pair = |params, a, b| Signature {
            params,
            branches: vec![branch(a), branch(b)],
            fallthrough: Some(0),
        };
        let input = |ty| out(ty, SimpleDerefs);
        let zero = || self.bounded_int(0.into(), 0.into());
        let one = || self.bounded_int(1.into(), 1.into());
        let guarantee = || scalar("U96Guarantee");
        let rc96 = || scalar("RangeCheck96");
        let g = self.generic();
        let (op, sig) = match g {
            "init_circuit_data" => {
                let t = self.single()?;
                let info = self.layout(t)?;
                let rc = rc96()?;
                (
                    C::Init(info.input_end(), info.cells()),
                    non_branch(
                        vec![rc],
                        vec![
                            out(rc, Deferred),
                            out(wrapped("CircuitInputAccumulator", t)?, Deferred),
                        ],
                        Known(true),
                    ),
                )
            }
            "add_circuit_input" => {
                let t = self.single()?;
                self.layout(t)?;
                let acc = wrapped("CircuitInputAccumulator", t)?;
                (
                    C::Input,
                    pair(
                        vec![acc, four(tuple_user_type(), guarantee()?)?],
                        vec![input(wrapped("CircuitData", t)?)],
                        vec![input(acc)],
                    ),
                )
            }
            "get_circuit_descriptor" => {
                let t = self.single()?;
                let info = self.layout(t)?;
                let desc = wrapped("CircuitDescriptor", t)?;
                (
                    C::Descriptor(t, info.adds.len(), info.muls.len(), info.descriptor()),
                    non_branch(vec![], vec![out(desc, NewTempVar(0))], Known(false)),
                )
            }
            "eval_circuit" => {
                let t = self.single()?;
                let info = self.layout(t)?;
                let add = scalar("AddMod")?;
                let mul = scalar("MulMod")?;
                let args = vec![
                    add,
                    mul,
                    wrapped("CircuitDescriptor", t)?,
                    wrapped("CircuitData", t)?,
                    scalar("CircuitModulus")?,
                    zero()?,
                    one()?,
                ];
                let ok = vec![
                    out(add, Deferred),
                    out(mul, Deferred),
                    input(wrapped("CircuitOutputs", t)?),
                ];
                let err = vec![
                    out(add, Deferred),
                    out(mul, Deferred),
                    input(wrapped("CircuitPartialOutputs", t)?),
                    input(scalar("CircuitFailureGuarantee")?),
                ];
                (C::Eval(info.input_end(), info.adds.len(), info.muls.len()), pair(args, ok, err))
            }
            "get_circuit_output" => {
                let (t, gate) = self.two()?;
                let Some(pos) = self.layout(t)?.positions.get(&gate) else {
                    return self.bad("gate is not in the circuit");
                };
                let u384 = user_type([
                    3_482_695_867,
                    3_335_550_585,
                    335_746_935,
                    247_416_870,
                    4_036_788_311,
                    2_831_610_486,
                    1_100_625_393,
                    56_484_342,
                ]);
                (
                    C::Output(4 * pos),
                    non_branch(
                        vec![wrapped("CircuitOutputs", t)?],
                        vec![input(four(u384, limb()?)?), input(lt(4)?)],
                        Known(false),
                    ),
                )
            }
            "try_into_circuit_modulus" => {
                self.no_args()?;
                (
                    C::Modulus,
                    pair(
                        vec![four(tuple_user_type(), limb()?)?],
                        vec![out(scalar("CircuitModulus")?, SameAsParam(0))],
                        vec![],
                    ),
                )
            }
            "circuit_failure_guarantee_verify" => {
                self.no_args()?;
                let rc = rc96()?;
                let mul = scalar("MulMod")?;
                (
                    C::Failure,
                    non_branch(
                        vec![rc, mul, scalar("CircuitFailureGuarantee")?, zero()?, one()?],
                        vec![out(rc, Deferred), out(mul, Deferred), input(lt(4)?)],
                        Known(false),
                    ),
                )
            }
            "into_u96_guarantee" => {
                let t = self.single()?;
                let range = self.range_of_type(t)?;
                if range.lower.is_negative() || range.upper > BigInt::one() << 96 {
                    return self.bad("u96 range exceeded");
                }
                return Ok(Libfunc {
                    generic: g.into(),
                    kind: Kind::Rename,
                    sig: cast_sig(t, guarantee()?),
                });
            }
            "u96_guarantee_verify" => {
                self.no_args()?;
                let rc = rc96()?;
                (
                    C::Verify,
                    non_branch(vec![rc, guarantee()?], vec![out(rc, Deferred)], Known(true)),
                )
            }
            "u96_single_limb_less_than_guarantee_verify" => {
                self.no_args()?;
                (
                    C::Compare(1),
                    non_branch(vec![lt(1)?], vec![out(guarantee()?, Deferred)], Known(true)),
                )
            }
            "u96_limbs_less_than_guarantee_verify" | "u96_limbs_less_than_guarantee_verify_v2" => {
                let n = usize::try_from(self.value()?).map_err(|_| error("invalid limb count"))?;
                if !(1..=4).contains(&n) {
                    return self.bad("invalid limb count");
                }
                if g.ends_with("_v2") {
                    let rc = rc96()?;
                    (
                        C::CompareAll(n),
                        non_branch(vec![rc, lt(n)?], vec![out(rc, Deferred)], Known(false)),
                    )
                } else {
                    if n < 2 {
                        return self.bad("at least two limbs required");
                    }
                    (
                        C::Compare(n),
                        Signature {
                            params: vec![lt(n)?],
                            branches: vec![
                                branch(vec![out(lt(n - 1)?, PartialParam(0))]),
                                BranchSig {
                                    vars: vec![out(guarantee()?, NewTempVar(0))],
                                    ap_change: Known(true),
                                },
                            ],
                            fallthrough: Some(0),
                        },
                    )
                }
            }
            _ => return self.unsupported(),
        };
        Ok(Libfunc { generic: g.into(), kind: Kind::Circuit(op), sig })
    }
}
