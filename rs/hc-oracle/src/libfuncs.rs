//! The generic libfuncs that upstream supports, and those that touch the gas counter.

use anyhow::{Context, Result, bail};
use cairo_lang_sierra::extensions::core::{CoreLibfunc, CoreType};
use cairo_lang_sierra::extensions::lib_func::{LibfuncSignature, SignatureSpecializationContext};
use cairo_lang_sierra::extensions::type_specialization_context::TypeSpecializationContext;
use cairo_lang_sierra::extensions::types::{ConcreteType, GenericTypeEx, TypeInfo};
use cairo_lang_sierra::extensions::{GenericLibfunc, SpecializationError};
use cairo_lang_sierra::ids::{ConcreteTypeId, FunctionId, GenericTypeId, UserTypeId};
use cairo_lang_sierra::program::{FunctionSignature, GenericArg};

/// Every generic libfunc id known to the linked Cairo version, sorted and de-duplicated.
pub fn supported_ids() -> Vec<String> {
    let mut ids: Vec<String> =
        CoreLibfunc::supported_ids().into_iter().map(|id| id.0.to_string()).collect();
    ids.sort();
    ids.dedup();
    ids
}

/// Every supported id, or only those with the gas counter in their signature.
pub fn ids(gas: bool) -> Result<Vec<String>> {
    if gas { gas_ids() } else { Ok(supported_ids()) }
}

/// Types declared on demand. The id of a type is its position.
#[derive(Default)]
struct Types(Vec<TypeInfo>);

impl TypeSpecializationContext for Types {
    fn try_get_type_info(&self, id: &ConcreteTypeId) -> Option<&TypeInfo> {
        self.0.get(usize::try_from(id.id).ok()?)
    }
}

impl SignatureSpecializationContext for Types {
    fn try_get_concrete_type(
        &self,
        id: GenericTypeId,
        args: &[GenericArg],
    ) -> Option<ConcreteTypeId> {
        let found = |t: &TypeInfo| t.long_id.generic_id == id && t.long_id.generic_args == args;
        Some(ConcreteTypeId::new(self.0.iter().position(found)? as u64))
    }

    fn try_get_function_signature(&self, _: &FunctionId) -> Option<FunctionSignature> {
        Some(FunctionSignature { param_types: vec![], ret_types: vec![] })
    }
}

impl Types {
    /// The argument for a type, which is declared if it is new.
    fn declare(&mut self, name: &str, args: &[GenericArg]) -> Result<GenericArg> {
        let id = GenericTypeId::from_string(name);
        if self.try_get_concrete_type(id.clone(), args).is_none() {
            let info = CoreType::specialize_by_id(self, &id, args)
                .with_context(|| format!("the type {name}"))?
                .info()
                .clone();
            self.0.push(info);
        }
        Ok(GenericArg::Type(self.get_concrete_type(id, args)?))
    }

    /// The signature for these arguments, or `None` if the libfunc does not take them.
    fn signature(
        &mut self,
        f: &CoreLibfunc,
        args: &[GenericArg],
    ) -> Result<Option<LibfuncSignature>> {
        loop {
            match f.specialize_signature(self, args) {
                Ok(signature) => return Ok(Some(signature)),
                Err(SpecializationError::TypeWasNotDeclared(id, args)) => {
                    if self.declare(&id.0, &args).is_err() {
                        return Ok(None);
                    }
                }
                Err(_) => return Ok(None),
            }
        }
    }

    /// Argument lists that together fit every libfunc of the pinned release.
    fn candidates(&mut self) -> Result<Vec<Vec<GenericArg>>> {
        let value = |n: i64| GenericArg::Value(n.into());
        let user = |name: &str| GenericArg::UserType(UserTypeId::from_string(name));
        let mut lists = vec![vec![], vec![value(1)], vec![value(3)]];
        let felt = self.declare("felt252", &[])?;
        let mut numbers = vec![felt.clone(), self.declare("bytes31", &[])?];
        for name in ["u8", "u128", "i8"] {
            numbers.push(self.declare(name, &[])?);
        }
        for (lo, hi) in [(0, 0), (0, 1), (-1, 1), (1, 9)] {
            numbers.push(self.declare("BoundedInt", &[value(lo), value(hi)])?);
        }
        let pair = self.declare("Struct", &[user("Tuple"), felt.clone(), felt.clone()])?;
        let boxed = self.declare("Box", std::slice::from_ref(&felt))?;
        let members = [user("Boxes"), boxed.clone(), boxed];
        let choice = self.declare("Enum", &[user("Choice"), felt.clone(), felt.clone()])?;
        let array = self.declare("Array", std::slice::from_ref(&felt))?;
        let inputs = [value(0), value(1)]
            .map(|n| self.declare("CircuitInput", &[n]))
            .into_iter()
            .collect::<Result<Vec<_>>>()?;
        let gate = self.declare("AddModGate", &inputs)?;
        let gates = self.declare("Struct", &[user("Tuple"), gate.clone()])?;
        let circuit = self.declare("Circuit", &[gates])?;
        let mut types = numbers.clone();
        types.extend([
            pair,
            self.declare("Struct", &members)?,
            choice.clone(),
            array,
            circuit.clone(),
        ]);
        for t in types.clone() {
            types.push(self.declare("Snapshot", std::slice::from_ref(&t)).unwrap_or(t));
        }
        lists.extend(types.into_iter().map(|t| vec![t]));
        for a in &numbers {
            lists.extend(numbers.iter().map(|b| vec![a.clone(), b.clone()]));
            lists.push(vec![a.clone(), value(1)]);
        }
        let unit = self.declare("Struct", &[user("Tuple")])?;
        for (name, args) in [
            ("Enum", vec![user("Bool"), unit.clone(), unit]),
            ("Coupon", vec![GenericArg::UserFunc(FunctionId::new(0))]),
        ] {
            lists.push(vec![self.declare(name, &args)?]);
        }
        let constant = self.declare("Const", &[felt, value(1)])?;
        lists.extend([
            vec![constant.clone()],
            vec![constant, value(0)],
            vec![choice, value(1)],
            vec![circuit, gate],
            vec![value(0), value((1 << 32) - 1)],
            vec![GenericArg::UserFunc(FunctionId::new(0))],
        ]);
        Ok(lists)
    }
}

/// The libfuncs that take or return the gas counter for reasons of their own, not because a type
/// argument is the counter. Fails if no known argument list fits a libfunc, so that a new one
/// cannot be missed.
pub fn gas_ids() -> Result<Vec<String>> {
    let mut types = Types::default();
    let GenericArg::Type(gas) = types.declare("GasBuiltin", &[])? else { unreachable!() };
    let lists = types.candidates()?;
    let (mut ids, mut unknown) = (vec![], vec![]);
    // The arguments of `dummy_function_call` are its signature. The generator uses
    // it only to estimate sizes.
    for id in supported_ids().into_iter().filter(|id| id != "dummy_function_call") {
        let f = CoreLibfunc::by_id(&id.as_str().into()).expect("a supported id");
        let (mut fits, mut takes) = (false, false);
        for args in &lists {
            if let Some(s) = types.signature(&f, args)? {
                fits = true;
                takes |= s.param_signatures.iter().any(|p| p.ty == gas)
                    || s.branch_signatures.iter().any(|b| b.vars.iter().any(|v| v.ty == gas));
            }
        }
        if !fits {
            unknown.push(id);
        } else if takes {
            ids.push(id);
        }
    }
    if !unknown.is_empty() {
        bail!("no argument list fits {}", unknown.join(", "));
    }
    Ok(ids)
}

#[cfg(test)]
mod tests {
    use super::gas_ids;

    #[test]
    fn finds_every_libfunc_with_the_counter() {
        let ids = gas_ids().expect("signatures of all libfuncs");
        let plain: Vec<&str> =
            ids.iter().map(String::as_str).filter(|id| !id.ends_with("_syscall")).collect();
        assert_eq!(
            plain,
            [
                "felt252_dict_squash",
                "gas_reserve_create",
                "gas_reserve_utilize",
                "get_available_gas",
                "get_unspent_gas",
                "redeposit_gas",
                "withdraw_gas",
                "withdraw_gas_all",
            ]
        );
    }
}
