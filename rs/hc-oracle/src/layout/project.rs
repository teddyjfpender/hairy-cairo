//! A Scarb project as `hc` describes it. `hc` runs Scarb, so this program needs only the paths.

use std::path::PathBuf;

use anyhow::{Context, Result, ensure};
use cairo_lang_compiler::db::{RootDatabase, validate_corelib};
use cairo_lang_filesystem::cfg::CfgSet;
use cairo_lang_filesystem::db::{
    CrateConfiguration, CrateSettings, DependencySettings, Edition, ExperimentalFeaturesConfig,
    FilesGroup, init_dev_corelib,
};
use cairo_lang_filesystem::ids::{CrateInput, Directory, FileLongId};
use cairo_lang_filesystem::{override_file_content, set_crate_config};
use cairo_lang_lowering::optimizations::config::Optimizations;
use cairo_lang_lowering::utils::InliningStrategy;
use cairo_lang_starknet::starknet_plugin_suite;
use cairo_lang_utils::Intern;
use serde::Deserialize;

const CORE: &str = "core";

/// One package that takes part in the compilation.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Package {
    id: String,
    name: String,
    /// The first file.
    file: PathBuf,
    edition: Edition,
    cfg: Option<CfgSet>,
    /// Names of experimental features that the manifest asks for.
    features: Vec<String>,
    /// The packages that it can name.
    dependencies: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Project {
    format: String,
    cfg: CfgSet,
    /// The package with the contracts.
    main: String,
    /// Paths of contracts in other packages (`build-external-contracts`). `*` stands for any rest.
    external: Vec<String>,
    packages: Vec<Package>,
}

fn matches(pattern: &str, path: &str) -> bool {
    let start = pattern.strip_suffix('*');
    start.map_or(path == pattern, |start| path.starts_with(start))
}

impl Project {
    pub(super) fn is_main(&self, input: &CrateInput) -> bool {
        self.main().is_ok_and(|p| &Self::input(p) == input)
    }

    fn main(&self) -> Result<&Package> {
        self.packages.iter().find(|p| p.id == self.main).context("no main package")
    }

    /// Whether the project builds the contract with this path.
    pub(super) fn wants(&self, path: &str) -> bool {
        let own = self.main().is_ok_and(|main| path.split("::").next() == Some(&main.name));
        own || self.external.iter().any(|pattern| matches(pattern, path))
    }

    fn input(package: &Package) -> CrateInput {
        let discriminator = (package.name != CORE).then(|| package.id.clone());
        CrateInput::Real { name: package.name.clone(), discriminator }
    }

    /// All packages but the core library.
    pub(super) fn inputs(&self) -> Vec<CrateInput> {
        self.packages.iter().filter(|p| p.name != CORE).map(Self::input).collect()
    }

    /// The database, and the crates that can have contracts of the project.
    pub(super) fn load(&self) -> Result<(RootDatabase, Vec<CrateInput>)> {
        ensure!(self.format == "hc-meta/project/v1", "unknown project format {}", self.format);
        let strategy = InliningStrategy::Avoid;
        let mut db = RootDatabase::builder()
            .with_optimizations(Optimizations::enabled_with_default_movable_functions(strategy))
            .with_cfg(self.cfg.clone())
            .with_default_plugin_suite(starknet_plugin_suite())
            .build()?;
        let core = self.packages.iter().find(|p| p.name == CORE).context("no core library")?;
        let root = core.file.parent().context("no directory of the core library")?;
        init_dev_corelib(&mut db, root.to_path_buf());
        validate_corelib(&db)?;
        for package in self.packages.iter().filter(|p| p.name != CORE) {
            self.add(&mut db, package)?;
        }
        let crates = self.packages.iter().filter(|package| {
            let start = format!("{}::", package.name);
            package.id == self.main || self.external.iter().any(|p| p.starts_with(&start))
        });
        Ok((db, crates.map(Self::input).collect()))
    }

    fn add(&self, db: &mut RootDatabase, package: &Package) -> Result<()> {
        let dependencies = package.dependencies.iter().map(|id| {
            let other = self.packages.iter().find(|p| p.id == *id).context("unknown dependency")?;
            let discriminator = (other.name != CORE).then(|| other.id.clone());
            Ok((other.name.clone(), DependencySettings { discriminator }))
        });
        let has = |name: &str| package.features.iter().any(|feature| feature == name);
        let known = [
            "negative_impls",
            "associated_item_constraints",
            "coupons",
            "user_defined_inline_macros",
            "repr_ptrs",
        ];
        if let Some(other) = package.features.iter().find(|name| !known.contains(&name.as_str())) {
            anyhow::bail!("unknown experimental feature {other}");
        }
        let settings = CrateSettings {
            name: Some(package.name.clone()),
            edition: package.edition,
            version: None,
            cfg_set: package.cfg.clone(),
            dependencies: dependencies.collect::<Result<_>>()?,
            experimental_features: ExperimentalFeaturesConfig {
                negative_impls: has(known[0]),
                associated_item_constraints: has(known[1]),
                coupons: has(known[2]),
                user_defined_inline_macros: has(known[3]),
                repr_ptrs: has(known[4]),
            },
        };
        let root = package.file.parent().context("a package without a directory")?.to_path_buf();
        let config =
            CrateConfiguration { root: Directory::Real(root.clone()), settings, cache_file: None };
        let id = Self::input(package).into_crate_long_id(db).intern(db);
        set_crate_config!(db, id, Some(config));
        // Scarb makes the same first file if the manifest names another one.
        let stem = package.file.file_stem().and_then(|stem| stem.to_str());
        if let Some(stem) = stem.filter(|stem| *stem != "lib") {
            let lib = FileLongId::OnDisk(root.join("lib.cairo")).intern(db);
            override_file_content!(db, lib, Some(format!("mod {stem};").into()));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::matches;

    #[test]
    fn a_pattern_names_contracts_of_other_packages() {
        assert!(matches("a::b::C", "a::b::C"));
        assert!(matches("a::b::*", "a::b::C"));
        assert!(!matches("a::b::C", "a::b::Cx"));
        assert!(!matches("a::x::*", "a::b::C"));
    }
}
