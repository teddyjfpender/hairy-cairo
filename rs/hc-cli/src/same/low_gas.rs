//! Entry points that go on with something else when little gas is left.
//!
//! A proof leaves gas out. For most code that means: at the same gas one version can panic where the
//! other does not. But `withdraw_gas` tells a program when the gas is too low, and a program can use that to
//! return other data in place of a panic. Two versions with other costs then return other data at the same
//! gas, both with success. The code shows where that can be, so the report names these entry points.

use std::collections::{BTreeSet, HashMap};

use hc_sierra::json::{
    GenericArg, LongId, SierraProgram, Statement, TypeId, VarId, next_statement,
};
use serde_json::Value;

use super::calls::Calls;
use super::report::{list, text_of};

/// Operations that tell a program that its gas is too low. The second branch is for that.
const WITHDRAW: [&str; 2] = ["withdraw_gas", "withdraw_gas_all"];

/// The positions of the functions that can go on after a failed withdrawal of gas, by themselves or by
/// a call. A failure is harmless if each way from there ends in a panic.
pub(super) fn lenient(calls: &Calls) -> BTreeSet<usize> {
    let program = calls.program;
    let types: HashMap<TypeId, &LongId> =
        program.types.iter().map(|declared| (declared.id, &declared.long)).collect();
    let panicking: Vec<bool> = program
        .functions
        .iter()
        .map(|function| function.ret_types.last().is_some_and(|ty| is_panic_result(&types, *ty)))
        .collect();
    calls.reaching(|function, at| {
        let withdraws = calls.op(at).is_some_and(|op| WITHDRAW.contains(&op.generic.as_str()));
        let failure = calls.call(at).filter(|_| withdraws).and_then(|call| call.branches.get(1));
        failure.is_some_and(|branch| {
            !panicking[function] || !panics(calls, next_statement(at, branch.target))
        })
    })
}

/// `PanicResult<T>` is an enum. Its second variant is the pair of `Panic` and the data of the panic.
fn is_panic_result(types: &HashMap<TypeId, &LongId>, ty: TypeId) -> bool {
    let parts = |ty: TypeId, kind: &str| -> Option<Vec<TypeId>> {
        let long = types.get(&ty).filter(|long| long.generic == kind)?;
        let inner = long.args.iter().filter_map(|arg| match arg {
            GenericArg::Type(ty) => Some(*ty),
            _ => None,
        });
        Some(inner.collect())
    };
    let pair = |ty: TypeId| {
        let [panic, data] = parts(ty, "Struct")?.try_into().ok()?;
        let felts = parts(data, "Array")?;
        let felt = felts.first().and_then(|ty| types.get(ty))?;
        Some(parts(panic, "Struct")?.is_empty() && felt.generic == "felt252")
    };
    let variants = parts(ty, "Enum").unwrap_or_default();
    variants.len() == 2 && pair(variants[1]) == Some(true)
}

/// Every way from this statement on returns the second variant of a panic result, or does not return.
fn panics(calls: &Calls, from: usize) -> bool {
    let body = calls.reach(from);
    // Where the variables get their values on these ways. A value from before is not known here.
    let mut bound: HashMap<VarId, Vec<usize>> = HashMap::new();
    for &at in &body {
        for branch in calls.call(at).into_iter().flat_map(|call| &call.branches) {
            for &result in &branch.results {
                bound.entry(result).or_default().push(at);
            }
        }
    }
    let is_panic = |value: VarId| {
        let (mut seen, mut todo) = (BTreeSet::from([value]), vec![value]);
        while let Some(value) = todo.pop() {
            let Some(places) = bound.get(&value) else { return false };
            for &at in places {
                let (Some(op), Some(call)) = (calls.op(at), calls.call(at)) else { return false };
                match (op.generic.as_str(), op.args.as_slice(), call.args.as_slice()) {
                    ("enum_init", [_, GenericArg::Value(variant)], _) if *variant == 1.into() => {}
                    ("store_temp" | "rename", _, &[from]) | ("store_local", _, &[_, from]) => {
                        if seen.insert(from) {
                            todo.push(from);
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    };
    body.iter().all(|&at| match &calls.program.statements[at] {
        Statement::Return(values) => values.last().is_some_and(|&value| is_panic(value)),
        Statement::Invoke(_) => true,
    })
}

/// The set for a program on its own.
pub(super) fn of(program: &SierraProgram) -> BTreeSet<usize> {
    lenient(&Calls::of(program))
}

/// The entry points of a class that are the same without gas and can do this.
pub(super) fn warning(class: &Value) -> Option<String> {
    let rows = list(&class["entry_points"]).filter(|row| row["low_gas"] == true);
    let names: Vec<&str> = rows.map(|row| text_of(&row["name"])).collect();
    (!names.is_empty()).then(|| {
        format!(
            "without gas these are the same, but they can go on with something else, and do not panic, when \
             little gas is left: {}. At the same gas the two versions can then do different things, both with success",
            names.join(", ")
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The failure branch of a withdrawal that ends with this code.
    fn found(failure: &str, returns: &str) -> BTreeSet<usize> {
        let text = format!(
            "type felt252 = felt252; type GB = GasBuiltin; type RC = RangeCheck;
             type Unit = Struct<ut@Tuple>; type Panic = Struct<ut@core::panics::Panic>;
             type Data = Array<felt252>; type Pair = Struct<ut@Tuple, Panic, Data>;
             type Result = Enum<ut@core::panics::PanicResult, felt252, Pair>;
             type Option = Enum<ut@core::option::Option, felt252, Unit>;
             libfunc withdraw = withdraw_gas; libfunc one = felt252_const<1>;
             libfunc new = array_new<felt252>; libfunc panic = struct_construct<Panic>;
             libfunc pair = struct_construct<Pair>; libfunc unit = struct_construct<Unit>;
             libfunc ok = enum_init<Result, 0>; libfunc err = enum_init<Result, 1>;
             libfunc none = enum_init<Option, 1>; libfunc keep = store_temp<Result>;
             libfunc call = function_call<user@a>;
             withdraw([0], [1]) {{ fallthrough([2], [3]) 4([4], [5]) }};
             one() -> ([6]); ok([6]) -> ([7]); return([7]);
             {failure}
             a@0([0]: RC, [1]: GB) -> ({returns});
             b@11([0]: RC, [1]: GB) -> ({returns});"
        );
        of(&hc_sierra::parse_text(&text).expect("a program"))
    }

    #[test]
    fn only_a_panic_is_harmless() {
        let calls = "call([0], [1]) -> ([9]); return([9]);";
        let panics = "new() -> ([6]); panic() -> ([7]); pair([7], [6]) -> ([8]); err([8]) -> ([10]); \
                      keep([10]) -> ([9]); one() -> ([6]); return([9]);";
        assert_eq!(found(&format!("{panics} {calls}"), "Result"), BTreeSet::new());
        // Another value, and nobody who calls the function sees the difference.
        let other = "one() -> ([6]); one() -> ([6]); one() -> ([6]); one() -> ([6]); ok([6]) -> ([8]); \
                     keep([8]) -> ([9]); return([9]);";
        assert_eq!(found(&format!("{other} {calls}"), "Result"), BTreeSet::from([0, 1]));
        // The second variant of another enum is no panic.
        let none = "unit() -> ([6]); one() -> ([5]); one() -> ([5]); one() -> ([5]); one() -> ([5]); \
                    none([6]) -> ([9]); return([9]);";
        assert_eq!(found(&format!("{none} {calls}"), "Option"), BTreeSet::from([0, 1]));
    }
}
