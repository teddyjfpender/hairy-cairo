//! Capture a native Lowered witness in the same invocation that emits Sierra.
//! The two receipts are independently verified against one byte slice. This
//! does not certify the preceding source-to-Lowered transformation.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::{CairoTarget, sha256_hex};
use serde_json::{Value, json};

use crate::output::Artifact;
use crate::scratch::Scratch;
use crate::{Backend, Frontend, canonical, tool};

#[derive(Debug, clap::Args)]
// `compile-cairo` also has `derive::Options`, and clap names a group by its type.
#[group(skip)]
pub(crate) struct Options {
    /// Save native typed Lowered blocks (also requires --lir-cert).
    #[arg(long, requires = "lir_cert")]
    lir: Option<PathBuf>,
    /// Save the exact Lowered to Sierra witness. Alone this makes no proof claim.
    #[arg(long, requires = "lir")]
    lir_cert: Option<PathBuf>,
    /// Check the Lowered to Sierra step before publishing the complete lowering.
    #[arg(long, requires_all = ["require_complete", "lir", "lir_receipt", "receipt", "cert_v1"])]
    require_lir: bool,
    /// Write the checked Lowered receipt alongside the independent CASM receipt.
    #[arg(long, requires = "require_lir")]
    lir_receipt: Option<PathBuf>,
}

/// Private output paths. Neither compiler nor checker writes the public files.
pub(crate) struct Capture<'a> {
    work: Scratch,
    output: &'a Path,
    witness: &'a Path,
    receipt: Option<&'a Path>,
}

impl Options {
    pub(crate) fn outputs(&self) -> Option<(&Path, &Path)> {
        self.lir.as_deref().zip(self.lir_cert.as_deref())
    }

    pub(crate) fn project(key: &str, require_lir: bool) -> Self {
        Self {
            lir: Some(format!("{key}.lir.json").into()),
            lir_cert: Some(format!("{key}.lir-cert.json").into()),
            require_lir,
            lir_receipt: require_lir.then(|| format!("{key}.lir-receipt.json").into()),
        }
    }

    pub(crate) fn capture(
        &self,
        frontend: Frontend,
        backend: &Backend,
    ) -> Result<Option<Capture<'_>>> {
        let (Some(output), Some(witness)) = (&self.lir, &self.lir_cert) else {
            ensure!(!self.require_lir, "missing Lowered evidence paths");
            return Ok(None);
        };
        ensure!(
            !matches!(frontend, Frontend::Upstream),
            "native Lowered evidence unavailable with --frontend upstream"
        );
        ensure!(
            !self.require_lir || backend.no_gas || backend.gas_meta.is_some(),
            "metered --require-lir requires --gas-meta for replay"
        );
        ensure!(
            !self.require_lir || (backend.policy.require_complete && self.lir_receipt.is_some()),
            "missing complete lowering policy or Lowered receipt"
        );
        Ok(Some(Capture {
            work: Scratch::new(&std::env::temp_dir())?,
            output,
            witness,
            receipt: self.lir_receipt.as_deref(),
        }))
    }
}

impl<'a> Capture<'a> {
    /// Ask for the two documents without a receipt.
    pub(crate) fn new(output: &'a Path, witness: &'a Path) -> Result<Self> {
        Ok(Self { work: Scratch::new(&std::env::temp_dir())?, output, witness, receipt: None })
    }

    /// The bytes that hc-hs wrote. Nothing has checked them.
    pub(crate) fn read(&self) -> Result<(Vec<u8>, Vec<u8>)> {
        let lir =
            fs::read(self.work.path("lir.json")).context("hc-hs omitted native Lowered blocks")?;
        let cert = fs::read(self.work.path("witness.json"))
            .context("hc-hs omitted the Lowered witness")?;
        Ok((lir, cert))
    }

    pub(crate) fn request(&self, process: &mut Command) {
        process
            .arg("--lir")
            .arg(self.work.path("lir.json"))
            .arg("--lir-cert")
            .arg(self.work.path("witness.json"));
    }

    pub(crate) fn collect(
        &self,
        bytes: &[u8],
        program: &hc_sierra::SierraProgram,
        target: CairoTarget,
        metered: bool,
    ) -> Result<Vec<Artifact>> {
        let path = self.work.path("lir.json");
        let cert = self.work.path("witness.json");
        let (lir, witness) = self.read()?;
        let evidence = Evidence { lir: &lir, sierra: bytes, witness: &witness, target, metered };
        let shape = evidence.validate(program)?;
        let mut files = Vec::new();
        if let Some(out) = self.receipt {
            let source = self.work.path("program.sierra.json");
            fs::write(&source, bytes)?;
            let checked = Command::new(tool("HC_CHECK", "hc-check"))
                .arg("lir-sierra")
                .arg(path)
                .arg(source)
                .arg(cert)
                .arg("--json")
                .output()
                .context("cannot run hc-check for Lowered evidence (set HC_CHECK)")?;
            ensure!(
                checked.status.success(),
                "hc-check rejected Lowered evidence ({}): {}",
                checked.status,
                String::from_utf8_lossy(&checked.stderr).trim()
            );
            evidence.verify(&checked.stdout, shape)?;
            files.push((out.to_path_buf(), checked.stdout));
        }
        files.insert(0, (self.witness.to_path_buf(), witness));
        files.insert(0, (self.output.to_path_buf(), lir));
        Ok(files)
    }
}

pub(crate) struct Evidence<'a> {
    pub(crate) lir: &'a [u8],
    pub(crate) sierra: &'a [u8],
    pub(crate) witness: &'a [u8],
    pub(crate) target: CairoTarget,
    pub(crate) metered: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct Shape {
    functions: usize,
    blocks: usize,
    statements: usize,
}

impl Evidence<'_> {
    pub(crate) fn validate(&self, program: &hc_sierra::SierraProgram) -> Result<Shape> {
        let lir: Value =
            serde_json::from_slice(self.lir).context("invalid native Lowered input")?;
        let cert: Value =
            serde_json::from_slice(self.witness).context("invalid native Lowered certificate")?;
        ensure!(
            lir["format"] == "hc-lir/placed/v1" && cert["format"] == "hc-cert/lir-sierra/v1",
            "unknown Lowered input or witness format"
        );
        ensure!(
            [&lir, &cert]
                .iter()
                .all(|doc| doc["upstream"] == self.target.upstream()
                    && doc["metered"] == self.metered),
            "Lowered target or gas policy mismatch"
        );
        ensure!(
            cert["lir_sha256"] == sha256_hex(self.lir)
                && cert["sierra_sha256"] == sha256_hex(self.sierra),
            "Lowered witness does not match the compiler inputs"
        );
        let functions = program.functions.len();
        let mut blocks = 0;
        let funcs = lir["functions"].as_array().context("missing Lowered functions")?;
        ensure!(
            funcs.len() == functions
                && cert["functions"].as_array().is_some_and(|fs| fs.len() == functions),
            "Lowered witness function count mismatch"
        );
        for f in funcs {
            blocks += f["blocks"].as_array().context("missing Lowered blocks")?.len();
        }
        Ok(Shape { functions, blocks, statements: program.statements.len() })
    }

    pub(crate) fn verify(&self, receipt: &[u8], shape: Shape) -> Result<()> {
        let expected = json!({
            "format": "hc-check/lir-sierra/v1",
            "fragment": "linear-blocks-v1",
            "theorem": "HairyCairoChecker.LirSierra.backward",
            "composition": "HairyCairoChecker.LirSierra.check_sound_typed",
            "upstream": self.target.upstream(), "metered": self.metered,
            "lir_sha256": sha256_hex(self.lir), "sierra_sha256": sha256_hex(self.sierra),
            "certificate_sha256": sha256_hex(self.witness),
            "functions": shape.functions, "blocks": shape.blocks, "statements": shape.statements,
        });
        ensure!(
            receipt == canonical(&expected)?,
            "hc-check Lowered receipt does not match the verified inputs"
        );
        Ok(())
    }
}
