//! Sierra→CASM forgeries: (Sierra, CASM, certificate) triples the checker must reject.
//!
//! A forgery is stored as a *recipe* (`conformance/forgeries/sierra-casm/<class>/<name>.json`):
//! a corpus case, a list of edits, and the SHA-256 of the base and of the forged triple. The base
//! triple is the pinned Sierra and CASM of the case and the oracle's `hc-cert/sierra-casm/v1`
//! certificate for it (`hc_oracle::certificate::v1`), which the checker accepts. Replaying the
//! edits must reproduce the recorded digests, so a recipe pins exact bytes without storing a copy
//! of every program. See `conformance/forgeries/README.md`.
//!
//! Operators find their sites with the help of upstream's own record of the lowering (statement
//! ranges, hint outputs: `hc_oracle::certificate::sierra_casm`, the *facts*), which is richer
//! than the certificate and never part of a triple.
//!
//! Against the Cairo 2.22.0 release the genuine certificate makes registry claims (the only
//! claims a 2.22.0 program with `enum_match_v2` may carry), and the checker receives upstream's
//! gas metadata for the Sierra under check as a verifier input ([`META_FILE`]), never from the
//! triple. The legacy 2.19.6 build keeps baseline claims and no metadata.

pub mod checker;
pub mod edits;
pub mod exec;
pub mod operators;
pub mod paired;
pub mod recipes;
pub mod view;

use std::collections::HashMap;
use std::path::Path;
use std::sync::{Mutex, OnceLock};

use anyhow::{Context, Result, anyhow};
use hc_core::{sha256_hex, to_canonical};
use hc_oracle::casm::CasmArtifact;
use hc_oracle::{certificate, sierra};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::corpus::{CASM_JSON, SIERRA_JSON};

/// File names of a materialised triple, as `hc-check sierra-casm` takes them.
pub const TRIPLE_FILES: [&str; 3] = ["sierra.json", "casm.json", "cert.json"];

/// Upstream's gas metadata for the materialised Sierra file, written beside a registry-claimed
/// triple and passed to the checker as `--meta`. Computed from the Sierra under check, so it is
/// a verifier input and not part of the forgery or its digests.
pub const META_FILE: &str = "meta.json";

/// Whether genuine certificates make registry claims: on the Cairo 2.22.0 release.
pub fn registry_claims() -> bool {
    hc_oracle::UPSTREAM_VERSION == "2.22.0"
}

/// The oracle's claim set for genuine certificates of this build.
pub fn claims() -> certificate::v1::Claims {
    if registry_claims() {
        certificate::v1::Claims::Registry
    } else {
        certificate::v1::Claims::Baseline
    }
}

/// A Sierra program, its CASM and a certificate relating them.
#[derive(Debug, Clone)]
pub struct Triple {
    /// Sierra JSON, byte for byte.
    pub sierra: String,
    /// The CASM artifact.
    pub casm: CasmArtifact,
    /// The certificate.
    pub cert: Value,
}

/// SHA-256 of each file of a triple.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Digests {
    /// Of `sierra.json`.
    pub sierra: String,
    /// Of `casm.json`.
    pub casm: String,
    /// Of `cert.json`.
    pub cert: String,
}

impl Triple {
    /// The pinned programs of a corpus case, without a certificate.
    pub fn programs(case_dir: &Path) -> Result<(String, CasmArtifact)> {
        let read = |file: &str| {
            std::fs::read_to_string(case_dir.join(file))
                .with_context(|| format!("reading {}", case_dir.join(file).display()))
        };
        let sierra = read(SIERRA_JSON)?;
        let casm = serde_json::from_str(&read(CASM_JSON)?)
            .with_context(|| format!("parsing {}/{CASM_JSON}", case_dir.display()))?;
        Ok((sierra, casm))
    }

    /// The genuine triple of a corpus case: pinned programs and the oracle's v1 certificate.
    pub fn genuine(case_dir: &Path) -> Result<Self> {
        let (sierra, casm) = Self::programs(case_dir)?;
        let program = sierra::read_json(&case_dir.join(SIERRA_JSON))?;
        let cert = certificate::v1::sierra_casm_with(&program, claims())?;
        Ok(Self { sierra, casm, cert })
    }

    /// Upstream's record of how it lowered a corpus case (layout, gas, hint outputs).
    pub fn facts(case_dir: &Path) -> Result<Value> {
        certificate::sierra_casm(&sierra::read_json(&case_dir.join(SIERRA_JSON))?)
    }

    /// The three files' contents, in [`TRIPLE_FILES`] order.
    pub fn files(&self) -> Result<[String; 3]> {
        Ok([
            self.sierra.clone(),
            serde_json::to_string_pretty(&self.casm)? + "\n",
            to_canonical(&self.cert)? + "\n",
        ])
    }

    /// Digests of [`Triple::files`].
    pub fn digests(&self) -> Result<Digests> {
        let [sierra, casm, cert] = self.files()?;
        Ok(Digests {
            sierra: sha256_hex(sierra.as_bytes()),
            casm: sha256_hex(casm.as_bytes()),
            cert: sha256_hex(cert.as_bytes()),
        })
    }

    /// Writes the triple into `dir`, and under registry claims upstream's gas metadata for its
    /// Sierra file ([`META_FILE`]).
    pub fn write(&self, dir: &Path) -> Result<()> {
        std::fs::create_dir_all(dir)?;
        for (name, contents) in TRIPLE_FILES.iter().zip(self.files()?) {
            std::fs::write(dir.join(name), contents)
                .with_context(|| format!("writing {}", dir.join(name).display()))?;
        }
        let meta = dir.join(META_FILE);
        if registry_claims() {
            std::fs::write(&meta, gas_meta(&self.sierra)?)
                .with_context(|| format!("writing {}", meta.display()))?;
        } else if meta.exists() {
            std::fs::remove_file(&meta)?;
        }
        Ok(())
    }
}

/// Upstream's gas metadata for a Sierra file, computed once per distinct file.
fn gas_meta(sierra_json: &str) -> Result<String> {
    static CACHE: OnceLock<Mutex<HashMap<String, String>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Mutex::default);
    let key = sha256_hex(sierra_json.as_bytes());
    if let Some(text) = cache.lock().map_err(|_| anyhow!("gas metadata cache poisoned"))?.get(&key)
    {
        return Ok(text.clone());
    }
    let program = sierra::from_json_str(sierra_json)?;
    let text = to_canonical(&certificate::gas_meta(&program, sierra_json.as_bytes())?)? + "\n";
    cache.lock().map_err(|_| anyhow!("gas metadata cache poisoned"))?.insert(key, text.clone());
    Ok(text)
}
