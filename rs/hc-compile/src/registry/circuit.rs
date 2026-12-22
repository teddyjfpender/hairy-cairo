//! Sierra arithmetic circuit layout and sizes (2.22.0,
//! extensions/modules/circuit.rs and sierra-type-size/src/lib.rs).
//! The graph is a DAG of type declarations. Work on IDs alone so neither
//! debug names nor declaration order can affect the offset table.

use std::collections::{BTreeMap, BTreeSet};

use super::{BigUint, CoreType, GenericArg, LongId, RegistryError, SierraProgram, Signed, TypeId};

type Spec<T> = Result<T, RegistryError>;

#[derive(Clone, Debug)]
pub(crate) struct Layout {
    inputs: usize,
    pub(crate) positions: BTreeMap<TypeId, usize>,
    pub(crate) adds: Vec<[usize; 3]>,
    pub(crate) muls: Vec<[usize; 3]>,
}

impl Layout {
    pub(crate) fn input_end(&self) -> usize {
        (self.inputs + 1) * 4
    }
    pub(crate) fn cells(&self) -> usize {
        self.input_end() + 4 * self.positions.len()
    }
    /// The words of the offset table.
    pub(crate) fn descriptor(&self) -> impl Iterator<Item = usize> + '_ {
        self.adds.iter().chain(&self.muls).flatten().map(|n| n * 4)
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

pub(super) fn layouts(
    program: &SierraProgram,
    tuple_tag: Option<&BigUint>,
) -> Spec<BTreeMap<TypeId, Layout>> {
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
        if ty.generic != "Struct"
            || !matches!(ty.args.first(), Some(GenericArg::UserType(u)) if Some(u) == tuple_tag)
        {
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
