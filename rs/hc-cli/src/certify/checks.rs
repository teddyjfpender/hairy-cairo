//! Run the checks and read their answers.
//!
//! An accepted answer counts only if it is byte for byte the receipt that these exact inputs must
//! give. Any other answer with exit code 0 is untrusted, and the whole command then fails.

use std::path::PathBuf;
use std::process::{Command, Output};

use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};

use super::adapters;
use super::calls;
use super::claims::{self, Claim, Grant};
use super::names;
use super::original;
use super::place::{Place, numbers};
use super::premises::Premises;
use super::unit::{
    CASM, CERT, CLASS, COSTS, GAS, LIR, LIR_CERT, ORIGINAL, SIERRA, SOURCE, TARGET, Unit,
};
use crate::{canonical, checked, lir, process, tool};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Status {
    Accepted,
    Refused,
    /// The check is not made for this kind of input.
    NotApplicable,
    /// This build has no such check.
    NotAvailable,
    /// An earlier check already decided the result.
    NotRun,
    /// The check gave no answer: it crashed, ran out of time or could not start.
    Failed,
    /// The answer does not belong to these inputs, or is not an answer at all.
    Untrusted,
}

impl Status {
    pub(super) const fn name(self) -> &'static str {
        match self {
            Self::Accepted => "accepted",
            Self::Refused => "refused",
            Self::NotApplicable => "not applicable",
            Self::NotAvailable => "not available",
            Self::NotRun => "not run",
            Self::Failed => "failed",
            Self::Untrusted => "untrusted answer",
        }
    }
}

pub(super) struct Check {
    pub(super) id: &'static str,
    /// The claims that this check could give.
    pub(super) offers: &'static [Claim],
    pub(super) status: Status,
    pub(super) grant: Option<Grant>,
    pub(super) reason: Option<String>,
    pub(super) place: Option<Place>,
    pub(super) receipt: Option<Value>,
}

impl Check {
    pub(super) fn new(id: &'static str, offers: &'static [Claim]) -> Self {
        let status = Status::NotRun;
        Self { id, offers, status, grant: None, reason: None, place: None, receipt: None }
    }

    pub(super) fn says(self, status: Status, reason: impl Into<String>) -> Self {
        Self { status, reason: Some(reason.into()), ..self }
    }

    pub(super) fn accepts(self, grant: impl Into<Option<Grant>>, receipt: Value) -> Self {
        Self { status: Status::Accepted, grant: grant.into(), receipt: Some(receipt), ..self }
    }

    fn refuses(self, unit: &Unit, reason: String) -> Self {
        // A refusal can name one statement for each way it tried. Prefer one with a known file.
        let places: Vec<Place> =
            numbers(&reason).filter_map(|n| unit.map.statement(&unit.program, n)).collect();
        let place = places.iter().find(|p| p.file.is_some()).or(places.first()).cloned();
        Self { place, ..self.says(Status::Refused, reason) }
    }

    /// Judge an answer. `bind` names the grant and rebuilds the one receipt that is acceptable.
    /// The check of the names has no grant.
    pub(super) fn judge<G: Into<Option<Grant>>>(
        self,
        unit: &Unit,
        answer: Answer,
        bind: impl FnOnce(&Value) -> Result<(G, Value)>,
    ) -> Self {
        match answer {
            Answer::Refused(reason) => self.refuses(unit, reason),
            Answer::Failed(reason) => self.says(Status::Failed, reason),
            Answer::Untrusted(reason) => self.says(Status::Untrusted, reason),
            Answer::Accepted(bytes) => match exact(&bytes, bind) {
                Ok((grant, receipt)) => self.accepts(grant, receipt),
                Err(e) => self.says(Status::Untrusted, format!("{e:#}")),
            },
        }
    }
}

/// Byte equality also rejects duplicate keys, a second verdict and any other text.
fn exact<G>(bytes: &[u8], bind: impl FnOnce(&Value) -> Result<(G, Value)>) -> Result<(G, Value)> {
    let verdict: Value =
        serde_json::from_slice(bytes).context("the check said yes without a valid receipt")?;
    let (grant, expected) = bind(&verdict)?;
    ensure!(
        canonical(&expected)? == bytes,
        "the receipt does not match the files that were checked"
    );
    Ok((grant, expected))
}

pub(super) enum Answer {
    /// Exit code 0, with the standard output. Nothing has looked at it yet.
    Accepted(Vec<u8>),
    Refused(String),
    Failed(String),
    Untrusted(String),
}

/// Run a checker.
pub(super) fn ask(command: &mut Command) -> Answer {
    match process::output(command) {
        Ok(output) => read(output),
        Err(e) => {
            let program = command.get_program().to_string_lossy();
            Answer::Failed(format!("{program}: {e}"))
        }
    }
}

/// Lean programs report a broken internal rule on standard error and go on. So a yes with any
/// text there is not trusted.
pub(super) fn read(output: Output) -> Answer {
    let error = String::from_utf8_lossy(&output.stderr).trim().to_owned();
    if output.status.success() {
        return if error.is_empty() {
            Answer::Accepted(output.stdout)
        } else {
            Answer::Untrusted(format!("the check said yes, but also printed: {error}"))
        };
    }
    if output.status.code() == Some(1)
        && let Some(reason) = refusal(&output.stdout, &error)
    {
        return Answer::Refused(reason);
    }
    Answer::Failed(format!("{} {error}", output.status).trim().to_owned())
}

/// The reason in a refusal: one JSON object, or one line of text for each statement that is refused.
/// Anything else is no refusal.
fn refusal(stdout: &[u8], error: &str) -> Option<String> {
    let mut lines = error.lines();
    let line = lines.next()?;
    let others: Vec<_> = lines.collect();
    if !others.iter().all(|other| other.starts_with("OBL-"))
        || !stdout.is_empty()
        || error.contains("PANIC")
    {
        return None;
    }
    if line.starts_with('{') {
        let verdict: Value = serde_json::from_str(error).ok()?;
        let reason = verdict["obligation"].as_str().filter(|_| verdict["scope"] == "refused");
        return reason.map(str::to_owned);
    }
    let text = line.split_once("rejected: ").map(|(_, reason)| reason);
    let first = text.or_else(|| line.starts_with("OBL-").then_some(line))?;
    Some([&[first], &others[..]].concat().join("; "))
}

/// The checker, with the list of commands that it prints without arguments.
pub(super) struct Checker {
    program: PathBuf,
    usage: Result<String, String>,
}

impl Checker {
    pub(super) fn find() -> Self {
        let program = tool("HC_CHECK", "hc-check");
        let usage = match process::output(&mut Command::new(&program)) {
            Ok(output) => {
                let text = String::from_utf8_lossy(&output.stderr).into_owned();
                if output.status.code() == Some(2) && text.starts_with("usage: hc-check ") {
                    Ok(text)
                } else {
                    Err(format!("hc-check gave no list of its commands ({})", output.status))
                }
            }
            Err(e) => Err(format!("cannot run {} (set HC_CHECK): {e}", program.display())),
        };
        Self { program, usage }
    }

    pub(super) fn run(&self, name: &str) -> Command {
        let mut command = Command::new(&self.program);
        command.arg(name);
        command
    }

    /// Stop early when this build of the checker does not have a command.
    pub(super) fn missing(&self, name: &str) -> Option<(Status, String)> {
        match &self.usage {
            Err(why) => Some((Status::Failed, why.clone())),
            Ok(text) if text.contains(&format!("hc-check {name} ")) => None,
            Ok(_) => Some((Status::NotAvailable, format!("this hc-check has no command {name}"))),
        }
    }
}

/// Everything that one unit needs to run its checks.
pub(super) struct Session<'a> {
    pub(super) unit: &'a mut Unit,
    pub(super) checker: &'a Checker,
    pub(super) required: &'a [Claim],
}

impl Session<'_> {
    fn gas(&self, command: &mut Command) {
        if self.unit.metered {
            command.arg("--meta").arg(self.unit.path(GAS));
            command.arg("--costs").arg(self.unit.path(COSTS));
        } else {
            command.arg("--no-gas");
        }
    }

    fn lowered(&self, command: &mut Command) {
        if self.unit.bytes(LIR).is_some() {
            command.arg("--lir").arg(self.unit.path(LIR)).arg(self.unit.path(LIR_CERT));
        }
    }

    fn artifacts(&self, command: &mut Command) {
        for name in [SIERRA, CASM, CERT] {
            command.arg(self.unit.path(name));
        }
    }

    pub(super) fn run(&mut self) -> Vec<Check> {
        let mut rows = vec![self.second_backend()];
        let base = if rows[0].status == Status::Accepted {
            let (check, premises) = self.complete();
            self.unit.premises = premises;
            check
        } else {
            Check::new("sierra-casm-complete", claims::COMPLETE.claims)
        };
        let backend = base.receipt.clone();
        rows.push(base);
        // The other checks include the first one, so its refusal would only repeat here.
        let Some(backend) = backend else { return rows };
        if self.unit.bytes(LIR).is_some() {
            rows.push(self.lir_sierra());
        }
        rows.extend(self.values(&backend));
        if self.unit.bytes(CLASS).is_some() {
            // Two kinds of evidence about calls. Neither gives the claim of the other. The first one runs only
            // on request, because its premises would join the assumptions of every report about a class.
            if self.required.iter().any(|claim| claims::FINISHED.claims.contains(claim)) {
                rows.push(calls::check(self));
            }
            if !self.unit.entries.is_empty() {
                rows.push(adapters::contract_class(self.unit));
            }
            if self.unit.bytes(ORIGINAL).is_some() {
                rows.push(original::check(self));
            }
            return rows;
        }
        // The checks about the source need the names and the lowered form from our own front end.
        if self.unit.official {
            return rows;
        }
        let paired = names::check(self);
        let mut sources = self.sources(&backend);
        sources.push(adapters::source_sierra(self));
        sources.extend(adapters::payments(self));
        sources.push(adapters::source_casm(self));
        let bound: Vec<Check> =
            sources.into_iter().map(|row| names::bound(self.unit, &paired, row)).collect();
        rows.push(paired);
        rows.extend(bound);
        rows
    }

    /// Two compilers, in Rust and in Haskell, must give the same CASM.
    fn second_backend(&self) -> Check {
        let check = Check::new("second-backend", &[]);
        let run = || {
            let unit = &self.unit;
            let evidence = evidence(unit)?;
            let file = unit.path(SIERRA);
            evidence.compare_backend(unit.work(), &file, unit.budgets.as_ref(), TARGET)
        };
        match run() {
            Ok(()) => Check { status: Status::Accepted, ..check },
            Err(e) => check.says(Status::Failed, format!("{e:#}")),
        }
    }

    /// The check of the whole program, and the places of its premises.
    fn complete(&self) -> (Check, Option<Premises>) {
        let check = Check::new("sierra-casm-complete", claims::COMPLETE.claims);
        let unit = &self.unit;
        let cert: Value = match unit.bytes(CERT).map(serde_json::from_slice) {
            Some(Ok(cert)) => cert,
            _ => return (check.says(Status::Failed, "the certificate is not JSON"), None),
        };
        if let Err(e) = checked::require_complete(&unit.program, &cert) {
            let first = cert["statements"]
                .as_array()
                .and_then(|rows| rows.iter().position(|row| row["impl"] == "uncertified"));
            let place = first.and_then(|n| unit.map.statement(&unit.program, n));
            return (Check { place, ..check.says(Status::Refused, e.to_string()) }, None);
        }
        let mut command = self.checker.run(check.id);
        self.artifacts(&mut command);
        self.gas(&mut command);
        let costs = if unit.metered { unit.bytes(COSTS) } else { None };
        let mut premises = None;
        let check = check.judge(unit, ask(command.args(["--places", "--json"])), |answer| {
            // `verify_receipt` rebuilds the receipt from the files.
            evidence(unit)?.verify_receipt(&canonical(&answer["backend"])?, costs, false)?;
            premises = Some(Premises::read(answer, &unit.program)?);
            Ok((claims::COMPLETE, answer.clone()))
        });
        // The report and the other checks compare the receipt alone.
        let receipt = check.receipt.map(|answer| answer["backend"].clone());
        (Check { receipt, ..check }, premises)
    }

    fn lir_sierra(&self) -> Check {
        let unit = &self.unit;
        let check = Check::new("lir-sierra", claims::LOWERED.claims);
        let mut command = self.checker.run(check.id);
        for name in [LIR, SIERRA, LIR_CERT] {
            command.arg(unit.path(name));
        }
        let answer = ask(command.arg("--json"));
        if let Answer::Accepted(bytes) = &answer {
            let verify = || {
                let evidence = lir::Evidence {
                    lir: unit.bytes(LIR).context("missing lowered form")?,
                    sierra: unit.bytes(SIERRA).context("missing Sierra")?,
                    witness: unit.bytes(LIR_CERT).context("missing lowered certificate")?,
                    target: TARGET,
                    metered: unit.metered,
                };
                evidence.verify(bytes, evidence.validate(&unit.program)?)
            };
            if let Err(e) = verify() {
                return check.says(Status::Untrusted, format!("{e:#}"));
            }
        }
        check.judge(unit, answer, |verdict| Ok((claims::LOWERED, verdict.clone())))
    }

    /// The checks about results and types, strongest first. A weaker one runs only if the
    /// stronger one refuses, or if the user asks for its claim.
    fn values(&self, backend: &Value) -> Vec<Check> {
        // The metered checks for native CASM read the lowered form. A class has none.
        let steps: &[fn(&Self, &Value) -> Check] =
            if self.unit.metered && self.unit.bytes(LIR).is_some() {
                &[Self::semantic, Self::safe]
            } else {
                &[Self::typed, Self::outcomes]
            };
        let mut rows: Vec<Check> = Vec::new();
        for step in steps {
            let done = rows.iter().any(|row| row.status == Status::Accepted);
            if !done
                || self.required.contains(&Claim::SafeTyping)
                || self.required.contains(&Claim::ContractClass)
                || self.required.contains(&Claim::ContractEntry)
            {
                rows.push(step(self, backend));
            }
        }
        rows
    }

    fn value_check(
        &self,
        check: Check,
        bind: impl FnOnce(&Value) -> Result<(Grant, Value)>,
    ) -> Check {
        if let Some((status, why)) = self.checker.missing(check.id) {
            return check.says(status, why);
        }
        let mut command = self.checker.run(check.id);
        self.artifacts(&mut command);
        if matches!(check.id, "sierra-casm-semantic" | "sierra-casm-safe") {
            self.lowered(&mut command);
        }
        self.gas(&mut command);
        check.judge(self.unit, ask(command.arg("--json")), bind)
    }

    fn typed(&self, backend: &Value) -> Check {
        self.value_check(Check::new("sierra-casm-typed", claims::TYPED.claims), |_| {
            Ok((
                claims::TYPED,
                json!({
                    "format": "hc-check/sierra-casm-typed/v1", "upstream": TARGET.upstream(),
                    "backend": backend, "production": false, "scope": "all-functions-typed",
                    "functions": self.unit.program.functions.len(),
                    "sierra": "total-unique-on-admissible-inputs",
                    "casm": "conditional-on-Automatic.Run",
                }),
            ))
        })
    }

    fn outcomes(&self, backend: &Value) -> Check {
        self.value_check(Check::new("sierra-casm-outcomes", claims::OUTCOMES.claims), |verdict| {
            Ok((
                claims::OUTCOMES,
                named(
                    verdict,
                    &["theorem"],
                    json!({
                        "format": "hc-check/sierra-casm-outcomes/v1", "upstream": TARGET.upstream(),
                        "backend": backend, "production": false, "scope": "all-functions-outcomes",
                        "functions": self.unit.program.functions.len(),
                        "statements": self.unit.program.statements.len(),
                        "sierra": "total-exact-return-family",
                        "casm": "conditional-on-Automatic.Run", "panic_contents": "not-modeled",
                    }),
                )?,
            ))
        })
    }

    /// The fields that the two metered checks share.
    fn placed(&self, backend: &Value, extra: Value) -> Value {
        let mut receipt = json!({
            "upstream": TARGET.upstream(), "backend": backend, "production": false,
            "scope": "all-functions", "functions": self.unit.program.functions.len(),
            "statements": self.unit.program.statements.len(), "route": "lir-sierra",
            "casm": "conditional-on-Automatic.Run", "machine_existence": false,
            "source_preservation": false, "lir_sha256": self.unit.digest(LIR),
            "lir_certificate_sha256": self.unit.digest(LIR_CERT),
        });
        merge(&mut receipt, extra);
        receipt
    }

    fn semantic(&self, backend: &Value) -> Check {
        self.value_check(Check::new("sierra-casm-semantic", claims::TYPED.claims), |verdict| {
            let (grant, returns) = if verdict["exactness"] == claims::TYPED.strength {
                (claims::TYPED, "unique-raw")
            } else {
                (claims::FAMILY, "exact-family")
            };
            let extra = json!({
                "format": "hc-check/semantic/v1", "exactness": grant.strength, "returns": returns,
            });
            let extra = named(verdict, &["theorem", "exactness_theorem", "composition"], extra)?;
            Ok((grant, self.placed(backend, extra)))
        })
    }

    fn safe(&self, backend: &Value) -> Check {
        self.value_check(Check::new("sierra-casm-safe", claims::SAFE.claims), |verdict| {
            let extra = json!({
                "format": "hc-check/safe-typing/v1", "exactness": claims::SAFE.strength,
                "return_exists": false, "return_unique": false, "opaque_types": "cell-count-only",
            });
            let extra = named(verdict, &["theorem", "casm_theorem", "composition"], extra)?;
            Ok((claims::SAFE, self.placed(backend, extra)))
        })
    }

    /// Only by explicit request, after bytecode, entry points and the backend agree.
    pub(super) fn storage_safe(&self, rows: &[Check], reject_external: bool) -> Check {
        let check = Check::new("sierra-casm-storage-safe", claims::STORAGE_SAFE.claims);
        if reject_external {
            return check.says(Status::Refused, "--reject-external refuses external_storage_gas");
        }
        if !self.unit.metered
            || self.unit.entries.is_empty()
            || !rows.iter().any(|c| c.id == super::compiled::ID && c.status == Status::Accepted)
        {
            return check
                .says(Status::Refused, "storage-safe requires a matching class and --casm");
        }
        let Some(backend) =
            rows.iter().find(|c| c.id == "sierra-casm-complete").and_then(|c| c.receipt.as_ref())
        else {
            return check.says(Status::NotRun, "missing backend certificate");
        };
        let functions = &self.unit.program.functions;
        let entries: Vec<_> =
            functions.iter().map(|f| json!({"id": f.id.0, "statement": f.entry})).collect();
        self.value_check(check, |verdict| {
            let receipt = json!({
                "format": "hc-check/storage-safe/v1", "upstream": TARGET.upstream(),
                "scope": "all-functions", "functions": functions.len(), "entries": entries,
                "statements": self.unit.program.statements.len(), "route": "native-sierra",
                "requires": claims::STORAGE_GAS, "exactness": claims::STORAGE_SAFE.strength,
                "casm": "conditional-on-Automatic.Run", "backend": backend,
                "return_exists": false, "return_unique": false, "opaque_types": "cell-count-only",
                "machine_existence": false, "source_preservation": false, "production": false,
            });
            let receipt = named(verdict, &["theorem", "casm_theorem", "condition"], receipt)?;
            Ok((claims::STORAGE_SAFE, receipt))
        })
    }

    /// The checks that go from the Cairo source to CASM in one step.
    fn sources(&self, backend: &Value) -> Vec<Check> {
        let ids: &[&'static str] = if self.unit.metered {
            &["source-check-metered"]
        } else {
            &["source-check-open", "source-prove", "source-check"]
        };
        let mut rows: Vec<Check> = Vec::new();
        for &id in ids {
            let check = Check::new(id, claims::SOURCE_METERED.claims);
            if self.unit.bytes(SOURCE).is_none() {
                rows.push(check.says(
                    Status::NotApplicable,
                    "this check reads one source file, and the program has more",
                ));
            } else if let Some((status, why)) = self.checker.missing(id) {
                rows.push(check.says(status, why));
            } else if rows.iter().all(|row| row.status != Status::Accepted) {
                rows.push(match id {
                    "source-check-metered" => self.source_metered(check, backend),
                    "source-check-open" => self.source_open(check, backend),
                    "source-prove" => self.source_prove(check, backend),
                    _ => self.source_closed(check, backend),
                });
            }
        }
        rows
    }

    /// The fields that every receipt about the source has.
    fn source(&self, backend: &Value, extra: Value) -> Value {
        let mut receipt = json!({
            "backend": backend, "production": false, "upstream": TARGET.upstream(),
            "source_sha256": self.unit.digest(SOURCE), "lir_sha256": self.unit.digest(LIR),
            "lir_certificate_sha256": self.unit.digest(LIR_CERT),
        });
        merge(&mut receipt, extra);
        receipt
    }

    fn source_command(&self, id: &str) -> Command {
        let mut command = self.checker.run(id);
        command.arg(TARGET.version()).arg(self.unit.path(SOURCE));
        command
    }

    fn ask_source(&self, mut command: Command) -> Answer {
        self.lowered(&mut command);
        self.gas(&mut command);
        ask(command.arg("--json"))
    }

    /// The fields of a claim about all inputs of all functions in the file.
    fn all_entries(&self, verdict: &Value, extra: Value) -> Result<Value> {
        ensure!(
            verdict["program"].as_str().is_some_and(|name| !name.is_empty()),
            "the receipt names no program"
        );
        let mut fields = json!({
            "functions": self.unit.program.functions.len(),
            "statements": self.unit.program.statements.len(), "compatibility": "not-assessed",
            "execution": "all-source-inputs-through-ret", "producer_provenance": "not-attested",
            "program": verdict["program"], "route": "lir-sierra",
            "scope": "exact-source-all-entries", "sierra": "total-unique-on-admissible-inputs",
            "universal_scope": "Automatic.Run",
        });
        merge(&mut fields, extra);
        named(verdict, &["theorem", "composition"], fields)
    }

    fn source_metered(&self, check: Check, backend: &Value) -> Check {
        let mut command = self.source_command(check.id);
        self.artifacts(&mut command);
        check.judge(self.unit, self.ask_source(command), |verdict| {
            let statements = self.unit.program.statements.len() as u64;
            let call = |row: &Value| {
                row.as_array().is_some_and(|pair| {
                    pair.len() == 2
                        && pair.iter().all(|n| n.as_u64().is_some_and(|n| n < statements))
                })
            };
            ensure!(
                verdict["direct_calls"].as_array().is_some_and(|rows| rows.iter().all(call))
                    && matches!(
                        verdict["metering"].as_str(),
                        Some("empty-gas-ledger" | "fixed-gas-reads")
                    ),
                "the receipt has unknown calls or an unknown kind of metering"
            );
            // Only the general readers name a model. Every other program is a stored file.
            let grant = if verdict["program"] == "derived" {
                claims::SOURCE_METERED
            } else {
                claims::SOURCE_STORED
            };
            ensure!(
                (verdict["program"] == "derived") == verdict.get("source_model").is_some(),
                "the receipt does not say how the source was read"
            );
            let mut extra = json!({
                "format": "hc-check/source-metered/v2", "every_invocation": true,
                "metering": verdict["metering"], "direct_calls": verdict["direct_calls"],
            });
            if let Some(model) = verdict.get("source_model") {
                ensure!(
                    model == "derived-int/v1" || model == "derived-core/v1",
                    "the receipt names an unknown source model"
                );
                extra["source_model"] = model.clone();
            }
            let fields = self.all_entries(verdict, extra)?;
            Ok((grant, self.source(backend, fields)))
        })
    }

    /// This check knows one file for each width of an unsigned integer.
    fn source_open(&self, check: Check, backend: &Value) -> Check {
        let mut command = self.source_command(check.id);
        self.artifacts(&mut command);
        check.judge(self.unit, self.ask_source(command), |verdict| {
            let known =
                self.unit.program.functions.iter().any(|f| verdict["function_id"] == f.id.0);
            ensure!(
                known && matches!(verdict["bits"].as_u64(), Some(8 | 16 | 32 | 64 | 128)),
                "the receipt is about an unknown function or integer type"
            );
            let extra = json!({
                "format": "hc-check/source-open/v1", "bits": verdict["bits"],
                "function_id": verdict["function_id"],
            });
            let fields = self.all_entries(verdict, extra)?;
            Ok((claims::SOURCE_STORED, self.source(backend, fields)))
        })
    }

    /// A closed program has no input. The compiler proposes its run and the checker replays it.
    fn source_closed(&self, check: Check, backend: &Value) -> Check {
        let casm = self.unit.bytes(CASM).unwrap_or_default();
        let witness = match hc_compile::execution::closed(casm) {
            Ok(witness) => witness,
            Err(why) => return check.says(Status::Refused, why),
        };
        let file = self.unit.path("execution.json");
        let staged = canonical(&witness).and_then(|bytes| {
            std::fs::write(&file, &bytes)?;
            Ok(hc_core::sha256_hex(&bytes))
        });
        let digest = match staged {
            Ok(digest) => digest,
            Err(e) => return check.says(Status::Failed, format!("{e:#}")),
        };
        let mut command = self.source_command(check.id);
        self.artifacts(&mut command);
        command.arg(file);
        check.judge(self.unit, self.ask_source(command), |verdict| {
            let steps = witness["steps"].as_u64().context("missing execution length")?;
            let result = &verdict["result"];
            ensure!(
                result.as_array().is_some_and(|a| !a.is_empty() && a.iter().all(Value::is_boolean)),
                "the receipt has no result"
            );
            let fields = json!({
                "format": "hc-check/source-closed/v1", "scope": "closed-comparisons",
                "execution_sha256": digest, "steps_including_ret": steps + 1,
                "execution": "closed-vm-with-ret", "universal_scope": "Automatic.Run",
                "compatibility": "not-assessed", "producer_provenance": "not-attested",
                "result": result,
            });
            Ok((claims::SOURCE_CLOSED, self.source(backend, fields)))
        })
    }

    /// This check takes one function. The claim needs a proof for every function of the program.
    fn source_prove(&self, check: Check, backend: &Value) -> Check {
        const LIMIT: usize = 64;
        let program = &self.unit.program;
        if program.functions.len() > LIMIT {
            return check.says(Status::NotApplicable, "the program has more than 64 functions");
        }
        let mut receipts = Vec::new();
        for function in &program.functions {
            let id = function.id;
            let name = program.function_names.get(&id).map_or("", String::as_str);
            let short = name.rsplit("::").next().unwrap_or(name);
            let mut command = self.source_command(check.id);
            command.arg(short).arg(id.0.to_string());
            self.artifacts(&mut command);
            let one = Check::new(check.id, check.offers);
            let one = one.judge(self.unit, self.ask_source(command), |verdict| {
                ensure!(
                    verdict["search_nodes"].as_u64().is_some_and(|n| (1..=4096).contains(&n)),
                    "the receipt has a wrong search size"
                );
                let fields = json!({
                    "format": "hc-check/derived/v1", "scope": "all-source-field-inputs",
                    "entry": short, "function_id": id.0, "execution": "constructed-through-ret",
                    "soundness": "Automatic.Run", "search_nodes": verdict["search_nodes"],
                });
                Ok((claims::SOURCE_METERED, self.source(backend, fields)))
            });
            match one.receipt {
                Some(receipt) => receipts.push(receipt),
                None => return one,
            }
        }
        if receipts.is_empty() {
            return check.says(Status::NotApplicable, "the program has no functions");
        }
        check.accepts(claims::SOURCE_METERED, Value::Array(receipts))
    }
}

/// Copy the names of theorems from a receipt. `hc` does not depend on the modules of the checker, so
/// it shows these names and does not compare them. The format and the other fields fix the claim.
pub(super) fn named(verdict: &Value, keys: &[&str], mut fields: Value) -> Result<Value> {
    for key in keys {
        let name = verdict[key].as_str().unwrap_or_default();
        ensure!(
            name.contains('.')
                && name.starts_with(|c: char| c.is_ascii_alphabetic())
                && name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_')),
            "the receipt names no theorem in {key}"
        );
        fields[key] = verdict[key].clone();
    }
    Ok(fields)
}

pub(super) fn merge(target: &mut Value, extra: Value) {
    if let (Value::Object(target), Value::Object(extra)) = (target, extra) {
        target.extend(extra);
    }
}

fn evidence(unit: &Unit) -> Result<checked::Evidence<'_>> {
    Ok(checked::Evidence {
        sierra: unit.bytes(SIERRA).context("missing Sierra")?,
        casm: unit.bytes(CASM).context("missing CASM")?,
        cert: unit.bytes(CERT).context("missing certificate")?,
        meta: unit.bytes(GAS),
        ir: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_clear_refusal_is_a_refusal() {
        let text = |stdout: &str, error: &str| refusal(stdout.as_bytes(), error);
        assert_eq!(text("", "t.json: rejected: OBL-X: no").as_deref(), Some("OBL-X: no"));
        assert_eq!(text("", "OBL-X: no").as_deref(), Some("OBL-X: no"));
        // The check of intermediate types names each statement that it refuses.
        let several = "t.json: rejected: OBL-X: no\nOBL-X: statement 7: no";
        assert_eq!(text("", several).as_deref(), Some("OBL-X: no; OBL-X: statement 7: no"));
        let json = r#"{"scope":"refused","obligation":"no"}"#;
        assert_eq!(text("", json).as_deref(), Some("no"));
        for (stdout, error) in [
            ("", ""),
            ("", "Segmentation fault"),
            ("", "PANIC at f: rejected: x"),
            ("", "rejected: a\nrejected: b"),
            ("", "rejected: OBL-X: no\nSegmentation fault"),
            ("", "rejected: OBL-X: no\nOBL-X: PANIC at f"),
            ("", "Segmentation fault\nOBL-X: no"),
            ("", "{\"scope\":\"refused\",\"obligation\":\"no\"}\nOBL-X: no"),
            ("extra", "rejected: a"),
            (json, ""),
            ("", r#"{"scope":"refused"}"#),
            ("", r#"{"scope":"complete","obligation":"no"}"#),
        ] {
            assert_eq!(text(stdout, error), None, "{stdout} {error}");
        }
    }

    #[test]
    fn a_receipt_must_match_in_every_byte() {
        let bind = |_: &Value| Ok((claims::COMPLETE, json!({"a": 1})));
        assert!(exact(b"{\"a\":1}\n", bind).is_ok());
        for bytes in
            ["", "{\"a\":1}", "{\"a\":2}\n", "{\"a\":1,\"a\":1}\n", "{\"a\":1}\n\n", "{\"a"]
        {
            assert!(exact(bytes.as_bytes(), bind).is_err(), "{bytes:?}");
        }
    }
}
