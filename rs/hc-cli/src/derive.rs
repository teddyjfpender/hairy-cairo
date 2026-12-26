//! Run the all-input checker over private copies of this compilation's artifacts.

use crate::{SourceOptions, canonical, output::Artifact, scratch::Scratch, tool};
use anyhow::{Context, Result, ensure};
use hc_core::{CairoTarget, sha256_hex};
use serde_json::{Value, json};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Debug, Default, clap::Args)]
#[group(id = "proof_options")]
pub(crate) struct Options {
    /// Require a generated proof for this single-file Cairo field function.
    #[arg(long, requires_all = ["proof_id", "proof_receipt", "require_typed", "no_gas", "casm"])]
    prove_entry: Option<String>,
    /// Numerical Sierra function id selected independently of debug names.
    #[arg(long, requires = "prove_entry")]
    proof_id: Option<u64>,
    /// Publish the all-input receipt only after successful replay.
    #[arg(long, requires = "prove_entry")]
    proof_receipt: Option<PathBuf>,
}

impl Options {
    pub(crate) fn snapshot(&self, path: &Path) -> Result<Option<Vec<u8>>> {
        self.prove_entry
            .as_ref()
            .map(|_| fs::read(path).context("expected a single Cairo source file"))
            .transpose()
    }
}

fn artifact<'a>(files: &'a [Artifact], path: &Path) -> Result<&'a [u8]> {
    let mut matches = files.iter().filter(|(p, _)| p == path);
    let (_, bytes) = matches.next().context("missing proof input")?;
    ensure!(matches.next().is_none(), "ambiguous proof input");
    Ok(bytes)
}

impl SourceOptions {
    pub(crate) fn prove(
        &self,
        source: &[u8],
        sierra: &[u8],
        backend: &crate::Backend,
        target: CairoTarget,
        files: &[Artifact],
    ) -> Result<Artifact> {
        let name = self.proof.prove_entry.as_ref().context("missing source entry")?;
        let id = self.proof.proof_id.context("missing Sierra function id")?;
        let path = self.proof.proof_receipt.as_ref().context("missing proof receipt")?;
        let casm = artifact(files, self.casm.as_ref().context("missing CASM")?)?;
        let cert = artifact(files, backend.cert_v1.as_ref().context("missing certificate")?)?;
        let typed: Value = serde_json::from_slice(artifact(
            files,
            backend.policy.receipt.as_ref().context("missing backend receipt")?,
        )?)?;
        let temp = Scratch::new(&std::env::temp_dir())?;
        let stage = |filename, bytes: &[u8]| -> Result<PathBuf> {
            let p = temp.path(filename);
            fs::write(&p, bytes)?;
            Ok(p)
        };
        let mut run = Command::new(tool("HC_CHECK", "hc-check"));
        run.arg("source-prove")
            .arg(target.version())
            .arg(stage("program.cairo", source)?)
            .arg(name)
            .arg(id.to_string())
            .arg(stage("sierra.json", sierra)?)
            .arg(stage("casm.json", casm)?)
            .arg(stage("cert.json", cert)?);
        let mut expected = json!({
            "format":"hc-check/derived/v1", "scope":"all-source-field-inputs",
            "entry":name, "function_id":id, "upstream":target.upstream(),
            "source_sha256":sha256_hex(source), "production":false,
            "execution":"constructed-through-ret", "soundness":"Automatic.Run",
            "backend":typed["backend"],
        });
        if let Some((l, w)) = self.lir.outputs() {
            let lir = artifact(files, l)?;
            let witness = artifact(files, w)?;
            run.arg("--lir").arg(stage("lir.json", lir)?).arg(stage("witness.json", witness)?);
            expected["lir_sha256"] = json!(sha256_hex(lir));
            expected["lir_certificate_sha256"] = json!(sha256_hex(witness));
        }
        let output = run.args(["--no-gas", "--json"]).output().context("running source proof")?;
        ensure!(
            output.status.success(),
            "source proof refused: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let verdict: Value =
            serde_json::from_slice(&output.stdout).context("invalid source proof receipt")?;
        ensure!(
            verdict["search_nodes"].as_u64().is_some_and(|n| (1..=4096).contains(&n)),
            "invalid proof search size"
        );
        expected["search_nodes"] = verdict["search_nodes"].clone();
        ensure!(
            canonical(&expected)? == output.stdout,
            "source proof receipt does not match compilation"
        );
        Ok((path.clone(), output.stdout))
    }
}
