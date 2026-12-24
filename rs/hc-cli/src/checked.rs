//! Complete-only publication. The second backend and checker get private snapshots.
//! No output path requested by the caller is passed to either subprocess.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, ensure};
use hc_core::{CairoTarget, sha256_hex};
use serde_json::{Value, json};

use crate::exit::No;
use crate::scratch::Scratch;
use crate::{Backend, ClaimsArg, canonical, tool};

#[derive(Debug, clap::Args)]
pub(crate) struct Policy {
    /// Require matching hc-hs output and a complete, conditional Sierra to CASM proof.
    /// Metered builds require --costs. Sierra input must be versioned JSON.
    #[arg(long)]
    pub(crate) require_complete: bool,
    /// Additionally prove semantic typing and total Sierra evaluation on admissible inputs.
    /// `GasBuiltin` arguments use unsigned 64-bit counters, including inside aggregates.
    /// Requires --require-complete, --receipt and --cert-v1 for independent replay.
    /// Metered programs also require --costs and --gas-meta.
    /// The receipt remains conditional on the CASM execution assumptions.
    #[arg(long, requires_all = ["require_complete", "receipt"])]
    require_typed: bool,
    /// Trusted local gas costs for this exact Sierra JSON (hc-oracle gas-costs).
    #[arg(long, requires = "require_complete", conflicts_with = "no_gas")]
    costs: Option<PathBuf>,
    /// Also publish the byte-bound hc-check verification receipt.
    #[arg(long, requires = "require_complete")]
    pub(crate) receipt: Option<PathBuf>,
    /// Refuse any proof scope marked external_* (e.g. System or dictionary records).
    #[arg(long, requires = "require_complete")]
    reject_external: bool,
}

/// Reject a partial certificate with concrete zero-based Sierra locations.
/// These come from our own producer, before any output has been published.
pub(crate) fn require_complete(program: &hc_sierra::SierraProgram, cert: &Value) -> Result<()> {
    if cert["scope"] == "complete" {
        return Ok(());
    }
    let claims = cert["statements"].as_array().context("missing certificate statements")?;
    ensure!(claims.len() == program.statements.len(), "statement table length differs");
    let mut locations = Vec::new();
    let mut total = 0;
    for (index, (claim, statement)) in claims.iter().zip(&program.statements).enumerate() {
        if claim["impl"] != "uncertified" {
            continue;
        }
        total += 1;
        if locations.len() < 8 {
            let kind = match statement {
                hc_sierra::Statement::Invoke(call) => {
                    program.libfunc(call.libfunc).map_or("unknown", |op| op.generic.as_str())
                }
                hc_sierra::Statement::Return(_) => "return",
            };
            locations.push(format!("#{index} {kind}"));
        }
    }
    if total > locations.len() {
        locations.push(format!("and {} more", total - locations.len()));
    }
    Err(No::because(format!(
        "OBL-COMPLETE: --require-complete refuses partial Sierra-to-CASM evidence. \
         Unproved Sierra statements ({total}/{}): {}",
        claims.len(),
        locations.join(", ")
    )))
}

pub(crate) struct Evidence<'a> {
    pub(crate) sierra: &'a [u8],
    pub(crate) casm: &'a [u8],
    pub(crate) cert: &'a [u8],
    pub(crate) meta: Option<&'a [u8]>,
    pub(crate) ir: Option<&'a [u8]>,
}

/// The verifier supplies the cost schedule independently of any candidate.
pub(crate) fn read_costs(
    path: Option<&Path>,
    entries: Option<&BTreeMap<usize, i64>>,
    target: CairoTarget,
) -> Result<Option<Vec<u8>>> {
    let costs = path
        .map(|path| fs::read(path).with_context(|| format!("reading --costs {}", path.display())))
        .transpose()?;
    if let Some(table) = &costs {
        let doc: Value = serde_json::from_slice(table).context("decoding trusted gas costs")?;
        ensure!(doc["upstream"] == target.upstream(), "cost table does not target Cairo {target}");
        if let Some(budgets) = entries {
            ensure!(
                doc["format"] == "hc-meta/gas-costs/v2"
                    && doc["entry_costs"] == hc_core::entry::rows(budgets),
                "entry budgets differ from --costs"
            );
            ensure!(canonical(&doc)? == *table, "expected canonical v2 gas costs from hc-oracle");
        } else {
            ensure!(
                doc["format"] == "hc-meta/gas-costs/v1" && doc.get("entry_costs").is_none(),
                "constrained cost tables require --entry-costs"
            );
        }
    }
    Ok(costs)
}

impl Policy {
    pub(crate) fn project(
        key: &str,
        require_complete: bool,
        costs: Option<PathBuf>,
        reject_external: bool,
    ) -> Self {
        Self {
            require_complete,
            require_typed: false,
            costs,
            reject_external,
            receipt: require_complete.then(|| format!("{key}.receipt.json").into()),
        }
    }

    pub(crate) fn validate(&self, options: &Backend) -> Result<()> {
        if self.require_typed {
            ensure!(options.cert_v1.is_some(), "--require-typed requires --cert-v1 for replay");
            ensure!(
                options.no_gas || options.gas_meta.is_some(),
                "metered --require-typed requires --gas-meta for replay"
            );
        }
        if self.require_complete {
            ensure!(
                !matches!(options.claims, Some(ClaimsArg::Baseline)),
                "--require-complete requires registry claims"
            );
            ensure!(
                options.no_gas || self.costs.is_some(),
                "metered --require-complete requires --costs from a trusted source"
            );
        }
        Ok(())
    }

    pub(crate) fn protect(&self, sources: &mut Vec<PathBuf>) {
        if self.require_complete {
            sources.extend(self.costs.iter().cloned());
            sources.extend(std::env::current_exe());
            for path in [tool("HC_HS", "hc-hs"), tool("HC_CHECK", "hc-check")] {
                if path.is_file() {
                    sources.push(path);
                }
            }
        }
    }

    pub(crate) fn publish(
        &self,
        sources: &[PathBuf],
        mut files: Vec<crate::output::Artifact>,
        root: Option<&Path>,
    ) -> Result<()> {
        // Readers can see individual renames. Install the new receipt last so that
        // concurrent readers can reject any mixed generation by comparing hashes.
        if let Some(receipt) = &self.receipt {
            files.sort_by_key(|(path, _)| path == receipt);
        }
        crate::output::write(sources, files, root.as_slice())
    }

    pub(crate) fn check(
        &self,
        inputs: &Evidence<'_>,
        entries: Option<&BTreeMap<usize, i64>>,
        target: CairoTarget,
    ) -> Result<Vec<u8>> {
        let work = Scratch::new(&std::env::temp_dir())?;
        let source = work.path("program.sierra.json");
        let casm = work.path("program.casm.json");
        let cert = work.path("program.cert.json");
        fs::write(&source, inputs.sierra)?;
        let costs = read_costs(self.costs.as_deref(), entries, target)?;
        inputs.compare_backend(&work, &source, entries, target)?;
        ensure!(fs::read(&source)? == inputs.sierra, "hc-hs changed its Sierra input");
        fs::write(&casm, inputs.casm)?;
        fs::write(&cert, inputs.cert)?;
        let mut checker = Command::new(tool("HC_CHECK", "hc-check"));
        let mode = if self.require_typed { "sierra-casm-typed" } else { "sierra-casm-complete" };
        checker.arg(mode).arg(&source).arg(casm).arg(cert);
        match (inputs.meta, &costs) {
            (Some(meta), Some(table)) => {
                let gas = work.path("gas.json");
                let local = work.path("costs.json");
                fs::write(&gas, meta)?;
                fs::write(&local, table)?;
                checker.arg("--meta").arg(gas).arg("--costs").arg(local);
            }
            (None, None) => {
                checker.arg("--no-gas");
            }
            _ => anyhow::bail!("inconsistent verification gas inputs"),
        }
        let output =
            checker.arg("--json").output().context("cannot run hc-check (set HC_CHECK)")?;
        ensure!(
            output.status.success(),
            "hc-check rejected Sierra-to-CASM evidence ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        );
        let backend = if self.require_typed {
            let verdict: Value =
                serde_json::from_slice(&output.stdout).context("invalid typed receipt")?;
            ensure!(
                verdict["backend"].is_object(),
                "typed receipt does not match the requested scope and profile"
            );
            let program = hc_sierra::parse_json(inputs.sierra).map_err(anyhow::Error::msg)?;
            let expected = json!({
                "format":"hc-check/sierra-casm-typed/v1", "upstream":target.upstream(),
                "backend":verdict["backend"], "production":false, "scope":"all-functions-typed",
                "functions":program.functions.len(), "sierra":"total-unique-on-admissible-inputs",
                "casm":"conditional-on-Automatic.Run",
            });
            ensure!(
                output.stdout == canonical(&expected)?,
                "typed receipt does not match the requested scope and profile"
            );
            canonical(&verdict["backend"])?
        } else {
            output.stdout.clone()
        };
        let scopes = inputs.verify_receipt(&backend, costs.as_deref(), self.reject_external)?;
        eprintln!("Sierra-to-CASM proof scopes: {}", Value::Object(scopes));
        Ok(output.stdout)
    }
}

impl Evidence<'_> {
    /// Compile the same Sierra with hc-hs and require the same CASM, certificate and gas amounts.
    pub(crate) fn compare_backend(
        &self,
        work: &Scratch,
        source: &Path,
        entries: Option<&BTreeMap<usize, i64>>,
        target: CairoTarget,
    ) -> Result<()> {
        let casm = work.path("hs.casm.json");
        let cert = work.path("hs.cert.json");
        let gas = work.path("hs.gas.json");
        let ir = work.path("hs.ir.json");
        let mut hs = Command::new(tool("HC_HS", "hc-hs"));
        hs.arg("compile").arg(source).arg("-o").arg(&casm).arg("--cert-v1").arg(&cert).args([
            "--claims",
            "registry",
            "--target-cairo",
            target.version(),
        ]);
        if self.meta.is_some() {
            hs.arg("--gas-meta").arg(&gas);
        } else {
            hs.arg("--no-gas");
        }
        if let Some(entries) = entries {
            let file = work.path("entries.json");
            fs::write(&file, serde_json::to_vec(entries)?)?;
            hs.arg("--entry-costs").arg(file);
        }
        if self.ir.is_some() {
            hs.arg("--o2-ir").arg(&ir);
        }
        let output = crate::process::output(&mut hs)
            .context("cannot run independent hc-hs backend (set HC_HS)")?;
        ensure!(
            output.status.success(),
            "hc-hs failed to reproduce the lowering ({}): {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        );
        compare_json(self.casm, &casm, "CASM")?;
        ensure!(fs::read(cert)? == self.cert, "hc-hs registry certificate differs");
        if let Some(meta) = self.meta {
            ensure!(fs::read(gas)? == meta, "hc-hs gas metadata differs");
        }
        if let Some(doc) = self.ir {
            compare_json(doc, &ir, "structured CASM")?;
        }
        Ok(())
    }

    pub(crate) fn verify_receipt(
        &self,
        bytes: &[u8],
        costs: Option<&[u8]>,
        reject_external: bool,
    ) -> Result<serde_json::Map<String, Value>> {
        self.check_format(bytes, costs, reject_external, "hc-check/sierra-casm/v1")
    }

    pub(crate) fn verify_compact_receipt(
        &self,
        bytes: &[u8],
        costs: &[u8],
        reject_external: bool,
        arithmetic: bool,
    ) -> Result<serde_json::Map<String, Value>> {
        let format = if arithmetic {
            "hc-check/sierra-casm-arithmetic/v1"
        } else {
            "hc-check/sierra-casm-products/v1"
        };
        self.check_format(bytes, Some(costs), reject_external, format)
    }

    fn check_format(
        &self,
        bytes: &[u8],
        costs: Option<&[u8]>,
        reject_external: bool,
        format: &str,
    ) -> Result<serde_json::Map<String, Value>> {
        let verdict: Value = serde_json::from_slice(bytes).context("invalid hc-check receipt")?;
        let scopes =
            verdict["proof_scopes"].as_object().context("missing hc-check proof scopes")?;
        ensure!(
            scopes
                .iter()
                .all(|(key, count)| !key.is_empty() && count.as_u64().is_some_and(|n| n > 0)),
            "invalid proof scopes in hc-check receipt"
        );
        let mut expected = json!({
            "format": format, "scope": "complete", "kernel": true,
            "mode": if costs.is_some() { "metered" } else { "unmetered" },
            "proof_scopes": scopes,
            "sierra_sha256": sha256_hex(self.sierra),
            "casm_sha256": sha256_hex(self.casm),
            "certificate_sha256": sha256_hex(self.cert),
        });
        if let (Some(meta), Some(table)) = (self.meta, costs) {
            expected["meta_sha256"] = json!(sha256_hex(meta));
            expected["costs_sha256"] = json!(sha256_hex(table));
        }
        // Byte equality also rejects duplicate keys, multiple verdicts and trailing text.
        ensure!(
            bytes == canonical(&expected)?,
            "hc-check receipt does not match the verified inputs"
        );
        if reject_external {
            for name in scopes.keys() {
                if name.starts_with("external_") {
                    return Err(No::because(format!("--reject-external refuses {name}")));
                }
            }
        }
        Ok(scopes.clone())
    }
}

fn compare_json(rust: &[u8], path: &Path, kind: &str) -> Result<()> {
    let mut expected: Value = serde_json::from_slice(rust)?;
    let hs: Value =
        serde_json::from_slice(&fs::read(path).with_context(|| format!("hc-hs omitted {kind}"))?)?;
    ensure!(expected["producer"] == "hc 0.0.0", "unexpected Rust {kind} producer");
    expected["producer"] = json!("hc-hs 0.0.0");
    ensure!(expected == hs, "hc-hs {kind} differs");
    Ok(())
}
