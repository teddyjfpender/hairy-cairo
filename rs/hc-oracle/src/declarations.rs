//! Whether upstream accepts the declarations of a program, and the properties of a type.

use anyhow::{Result, bail};
use cairo_lang_sierra::extensions::core::CoreType;
use cairo_lang_sierra::extensions::type_specialization_context::TypeSpecializationContext;
use cairo_lang_sierra::extensions::types::{GenericTypeEx, TypeInfo};
use cairo_lang_sierra::extensions::{ConcreteType, ExtensionError, SpecializationError};
use cairo_lang_sierra::ids::ConcreteTypeId;
use cairo_lang_sierra::program::{ConcreteTypeLongId, Program};
use cairo_lang_sierra::program_registry::ProgramRegistryError;
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;

/// What upstream says about the declarations of a program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// Every declaration is accepted.
    Accepted,
    /// An operation needs a type that is not declared: its long id as JSON.
    Undeclared(serde_json::Value),
    /// Refused, with upstream's message.
    Refused(String),
}

/// Upstream's verdict on the declarations of `program`. It panics on some malformed arguments of
/// `dummy_function_call`, which is a refusal too.
pub fn verdict(program: &Program) -> Result<Verdict> {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| ()));
    let found = std::panic::catch_unwind(|| ProgramRegistryInfo::new(program).map(|_| ()));
    std::panic::set_hook(hook);
    let error = match found {
        Ok(Ok(())) => return Ok(Verdict::Accepted),
        Ok(Err(error)) => error,
        Err(_) => return Ok(Verdict::Refused("upstream panics".into())),
    };
    if let ProgramRegistryError::LibfuncSpecialization {
        error: ExtensionError::LibfuncSpecialization { error: inner, .. },
        ..
    } = &*error
        && let SpecializationError::TypeWasNotDeclared(generic_id, generic_args) = inner
    {
        let long = ConcreteTypeLongId {
            generic_id: generic_id.clone(),
            generic_args: generic_args.clone(),
        };
        return Ok(Verdict::Undeclared(serde_json::to_value(long)?));
    }
    Ok(Verdict::Refused(error.to_string()))
}

struct Declared(OrderedHashMap<ConcreteTypeId, TypeInfo>);

impl TypeSpecializationContext for Declared {
    fn try_get_type_info(&self, id: &ConcreteTypeId) -> Option<&TypeInfo> {
        self.0.get(id)
    }
}

/// Whether the last type of `program` exists, given the others, and if so whether it can be
/// stored, dropped, duplicated and has no cells.
pub fn last_type(program: &Program) -> Result<Option<[bool; 4]>> {
    let Some((last, others)) = program.type_declarations.split_last() else {
        bail!("no type declaration")
    };
    let known = others.iter().filter_map(|d| {
        let info = d.declared_type_info.as_ref()?;
        Some((
            d.id.clone(),
            TypeInfo {
                long_id: d.long_id.clone(),
                storable: info.storable,
                droppable: info.droppable,
                duplicatable: info.duplicatable,
                zero_sized: info.zero_sized,
            },
        ))
    });
    let context = Declared(known.collect());
    let long = &last.long_id;
    Ok(CoreType::specialize_by_id(&context, &long.generic_id, &long.generic_args).ok().map(|ty| {
        let info = ty.info();
        [info.storable, info.droppable, info.duplicatable, info.zero_sized]
    }))
}
