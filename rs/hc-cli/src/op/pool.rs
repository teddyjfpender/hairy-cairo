//! A Sierra program that grows by the declarations that its operations need.

use anyhow::{Result, anyhow};
use hc_compile::describe::Descriptions;
use hc_compile::describe::meaning::Argument;
use hc_compile::registry::{Registry, RegistryError};
use hc_sierra::{
    GenericArg, LibfuncDeclaration, LibfuncId, LongId, SierraProgram, TypeDeclaration, TypeId,
};
use num_bigint::BigUint;

use super::Located;

pub(crate) struct Pool<'a> {
    pub(crate) program: SierraProgram,
    pub(super) ds: &'a Descriptions,
}

impl<'a> Pool<'a> {
    pub(crate) fn new(ds: &'a Descriptions) -> Self {
        Self { program: SierraProgram::default(), ds }
    }

    pub(crate) fn ty(&mut self, generic: &str, args: Vec<GenericArg>) -> Result<TypeId> {
        let long = LongId { generic: generic.into(), args };
        if let Some(d) = self.program.types.iter().find(|d| d.long == long) {
            return Ok(d.id);
        }
        let info = Registry::type_properties(&self.program, self.ds, &long)
            .map_err(|e| anyhow!("no type {generic}: {e}"))?;
        let id = TypeId(u64::try_from(self.program.types.len())?);
        self.program.types.push(TypeDeclaration { id, long, info: Some(info) });
        self.program.type_names.insert(id, self.name(id));
        Ok(id)
    }

    pub(super) fn argument(&mut self, a: &Argument) -> Result<GenericArg> {
        Ok(match a {
            Argument::Value(n) => GenericArg::Value(n.clone()),
            Argument::User(u) => GenericArg::UserType(u.clone()),
            Argument::Type(generic, args) => {
                let args = args.iter().map(|a| self.argument(a)).collect::<Result<_>>()?;
                GenericArg::Type(self.ty(generic, args)?)
            }
        })
    }

    fn name(&self, id: TypeId) -> String {
        let find = self.program.types.iter().find(|d| d.id == id);
        find.map_or_else(|| format!("#{}", id.0), |d| self.long(&d.long))
    }

    fn long(&self, long: &LongId) -> String {
        let user = |u: &BigUint| {
            ["tuple", "bool", "u256", "u512"]
                .iter()
                .find(|t| self.ds.tag(t) == Some(u))
                .map_or_else(|| "user".into(), ToString::to_string)
        };
        let args: Vec<_> = long
            .args
            .iter()
            .map(|a| match a {
                GenericArg::Type(t) => self.name(*t),
                GenericArg::Value(n) => n.to_string(),
                GenericArg::UserType(u) => user(u),
                GenericArg::UserFunc(f) => format!("function {}", f.0),
                GenericArg::Libfunc(l) => format!("libfunc {}", l.0),
            })
            .collect();
        match long.args.first() {
            Some(GenericArg::UserType(u)) if self.ds.tag("u256") == Some(u) => "u256".into(),
            _ if args.is_empty() => long.generic.clone(),
            _ => format!("{}<{}>", long.generic, args.join(", ")),
        }
    }

    pub(crate) fn libfunc(&mut self, generic: &str, args: Vec<GenericArg>) -> Result<LibfuncId> {
        let long = LongId { generic: generic.into(), args };
        if let Some(d) = self.program.libfuncs.iter().find(|d| d.long == long) {
            return Ok(d.id);
        }
        let id = LibfuncId(u64::try_from(self.program.libfuncs.len())?);
        self.program.libfunc_names.insert(id, self.long(&long));
        self.program.libfuncs.push(LibfuncDeclaration { id, long });
        Ok(id)
    }

    /// The registry, after declaring every type that the signatures mention.
    pub(crate) fn registry(&mut self) -> std::result::Result<Registry, Located> {
        // The line that needed the last new type.
        let mut asked = None;
        loop {
            match Registry::located(&self.program, self.ds) {
                Ok(registry) => return Ok(registry),
                Err((line, RegistryError::MissingDeclaration(_, long))) => {
                    asked = line;
                    self.ty(&long.generic, long.args)
                        .map_err(|e| Located::new(line, e.to_string()))?;
                }
                Err((line, RegistryError::Specialization(_, why))) => {
                    return Err(Located::new(line, why));
                }
                Err((_, RegistryError::UnsupportedType(name))) => {
                    return Err(Located::new(asked, format!("no name or type `{name}`")));
                }
                Err((line, e)) => return Err(Located::new(line, e.to_string())),
            }
        }
    }
}
