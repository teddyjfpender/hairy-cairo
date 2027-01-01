//! Measure fresh classes using the stock class wrapper. No replacement bytecode is accepted.
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::{process, scratch::Scratch};
use anyhow::{Context, Result, bail, ensure};
use hc_core::sha256_hex;
use serde_json::{Value, json};

pub(super) struct Scenario {
    pub name: PathBuf,
    pub hash: String,
    pub input: Value,
}

impl Scenario {
    pub fn read(path: &Path) -> Result<Self> {
        let raw = fs::read(path).with_context(|| format!("reading {}", path.display()))?;
        let mut input = crate::unique_json::parse(&raw)?;
        let calls = input["calls"].as_array().context("expected a calls array")?;
        ensure!(!calls.is_empty(), "empty scenario");
        for call in calls {
            ensure!(
                call["name"].as_str().is_some_and(|s| !s.is_empty()),
                "each call needs an entry name"
            );
            ensure!(
                call.get("status")
                    .is_none_or(|status| matches!(status.as_str(), Some("panic" | "success"))),
                "unsupported call status"
            );
        }
        input["include_effects"] = json!(true);
        Ok(Self { name: path.into(), hash: sha256_hex(&raw), input })
    }
}

/// Preserve order, keys, addresses, payloads and the gas *charge* at each syscall.
/// Absolute gas balances change when earlier instructions become cheaper.
fn normalize(effect: &mut Value) -> Result<()> {
    let row = effect.as_array_mut().context("malformed effect")?;
    let after = match row.first().and_then(Value::as_str) {
        Some("GetExecutionInfo") => 2,
        Some("StorageWrite" | "LibraryCall") => 5,
        Some("Keccak") => 3,
        Some("StorageRead" | "EmitEvent" | "SendMessageToL1") => 4,
        _ => bail!("unsupported effect"),
    };
    let balance = |n: usize| -> Result<u64> {
        Ok(row.get(n).and_then(Value::as_str).context("missing syscall gas")?.parse()?)
    };
    let charge = balance(1)?.checked_sub(balance(after)?).context("unexpected syscall refund")?;
    row.remove(after);
    row[1] = json!(charge);
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Call {
    pub name: String,
    pub gas: u64,
    pub hash: String,
}

fn observe(input: &Value, output: &Value) -> Result<Call> {
    let name = input["name"].as_str().context("missing entry")?;
    ensure!(
        output["name"] == name
            && output["status"] == input.get("status").and_then(Value::as_str).unwrap_or("success"),
        "unexpected status or entry for {name}"
    );
    let gas = output["gas_consumed"].as_u64().context("missing measured gas")?;
    ensure!(
        output["gas_counter"].as_u64().and_then(|n| n.checked_add(gas))
            == Some(input["gas"].as_u64().unwrap_or(1 << 40)),
        "bad gas accounting on {name}"
    );
    let mut effects = output["effects"].as_array().context("missing ordered effects")?.clone();
    for effect in &mut effects {
        normalize(effect)?;
    }
    ensure!(
        output["values"].is_array() && output["syscalls"].is_object(),
        "incomplete observation for {name}"
    );
    let outcome = json!([name, output["status"], output["values"], output["syscalls"], effects]);
    Ok(Call { name: name.into(), gas, hash: sha256_hex(&serde_json::to_vec(&outcome)?) })
}

fn run(cmd: &mut Command) -> Result<Vec<u8>> {
    let done = process::output(cmd)
        .with_context(|| format!("could not start {}", cmd.get_program().display()))?;
    if !done.status.success() {
        let log = format!(
            "{}\n{}",
            String::from_utf8_lossy(&done.stdout),
            String::from_utf8_lossy(&done.stderr)
        );
        let message = log
            .lines()
            .find(|line| line.starts_with("error") || line.starts_with("Error"))
            .or_else(|| log.lines().rev().find(|s| !s.trim().is_empty()))
            .unwrap_or("no diagnostic");
        bail!(
            "{} failed: {}",
            cmd.get_program().display(),
            message.chars().take(500).collect::<String>()
        );
    }
    Ok(done.stdout)
}

/// Ignore only the indexing of functions in the program. Selectors, their kinds and
/// their order must agree. A change to the ABI is never a gas optimization.
fn interface(class: &Value) -> Result<Value> {
    let mut entries = class["entry_points_by_type"].clone();
    for group in entries.as_object_mut().context("missing entry points")?.values_mut() {
        for entry in group.as_array_mut().context("bad entry point group")? {
            ensure!(entry["selector"].is_string(), "missing selector");
            entry.as_object_mut().context("bad entry point")?.remove("function_idx");
        }
    }
    ensure!(class["abi"].is_array(), "class needs an ABI");
    Ok(json!([class["contract_class_version"], class["abi"], entries]))
}

pub(super) struct Artifact {
    pub bytes: Vec<u8>,
    pub felts: u64,
    pub words: u64,
    pub interface: Value,
    pub calls: Vec<Call>,
}

impl Artifact {
    pub fn build(package: &Path, stem: &str, scenarios: &[Scenario]) -> Result<Self> {
        let class = package.join(format!("target/release/{stem}.contract_class.json"));
        if class.exists() {
            fs::remove_file(&class)?;
        }
        run(Command::new(crate::tool("HC_SCARB", "scarb")).current_dir(package).args([
            "--offline",
            "--release",
            "build",
        ]))?;
        let bytes = fs::read(&class).with_context(|| format!("expected {}", class.display()))?;
        Self::measure(&bytes, scenarios)
    }

    pub fn measure(bytes: &[u8], scenarios: &[Scenario]) -> Result<Self> {
        let doc = crate::unique_json::parse(bytes)?;
        let interface = interface(&doc)?;
        let felts =
            u64::try_from(doc["sierra_program"].as_array().context("missing Sierra")?.len())?;
        let temp = Scratch::new(&std::env::temp_dir())?;
        let class = temp.path("class.json");
        let stock = temp.path("stock.json");
        let data = temp.path("input");
        let scenario = temp.path("calls.json");
        fs::write(&class, bytes)?;
        run(Command::new(crate::oracle()).arg("class-inputs").arg(&class).arg("-o").arg(&data))?;
        run(Command::new(crate::oracle()).arg("class-casm").arg(&class).arg("-o").arg(&stock))?;
        let compiled: Value = serde_json::from_slice(&fs::read(&stock)?)?;
        let words = u64::try_from(
            compiled["bytecode"].as_array().context("missing stock word count")?.len(),
        )?;
        let mut calls = vec![];
        for sc in scenarios {
            fs::write(&scenario, serde_json::to_vec(&sc.input)?)?;
            let out = run(Command::new(crate::tool("O2_RUN", "o2-run"))
                .arg("contract")
                .arg(data.join("input.sierra.json"))
                .arg("--entry-costs")
                .arg(data.join("input.entries.json"))
                .arg("--class")
                .arg(&class)
                .arg("--stock")
                .arg(&stock)
                .arg("--scenario")
                .arg(&scenario))
            .with_context(|| format!("replaying {}", sc.name.display()))?;
            let result: Value = serde_json::from_slice(&out)?;
            let inputs = sc.input["calls"].as_array().context("bad scenario")?;
            let rows = result["calls"].as_array().context("no observations")?;
            ensure!(
                inputs.len() == rows.len() && result["stock_words"] == words,
                "incomplete workload or different stock class"
            );
            for (input, row) in inputs.iter().zip(rows) {
                calls.push(observe(input, row)?);
            }
        }
        Ok(Self { bytes: bytes.to_vec(), felts, words, interface, calls })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn compare_amounts_and_order() {
        let input = json!({"name":"trade","gas":2000});
        let mut row = json!({"name":"trade","status":"success","gas_consumed":1200,"gas_counter":800,"values":["1"],"syscalls":{"StorageRead":2},"effects":[["StorageRead","1600","0","9","1400","5"],["StorageRead","1300","0","10","1100","6"]]});
        let a = observe(&input, &row).unwrap();
        row["effects"][0][1] = json!("1700");
        row["effects"][0][4] = json!("1500");
        assert_eq!(a, observe(&input, &row).unwrap());
        row["effects"].as_array_mut().unwrap().reverse();
        assert_ne!(a, observe(&input, &row).unwrap());
        row["effects"].as_array_mut().unwrap().reverse();
        row["effects"][0][4] = json!("1499");
        assert_ne!(a, observe(&input, &row).unwrap());
        row["effects"][0][0] = json!("Other");
        assert!(observe(&input, &row).is_err());
    }

    #[test]
    fn interface_allows_only_moved_function_indices() {
        let mut class = json!({"contract_class_version":"0.1.0","abi":[],"entry_points_by_type":{"EXTERNAL":[{"selector":"0xfe","function_idx":4}]}});
        let expected = interface(&class).unwrap();
        class["entry_points_by_type"]["EXTERNAL"][0]["function_idx"] = json!(42);
        assert_eq!(expected, interface(&class).unwrap());
        class["entry_points_by_type"]["EXTERNAL"][0]["selector"] = json!("0xff");
        assert_ne!(expected, interface(&class).unwrap());
        class["entry_points_by_type"]["EXTERNAL"][0]["selector"] = json!("0xfe");
        class["abi"] = json!([{"name":"changed"}]);
        assert_ne!(expected, interface(&class).unwrap());
        class["abi"] = json!(null);
        assert!(interface(&class).is_err());
    }

    #[test]
    fn panic_and_budget_are_part_of_the_observation() {
        let mut input = json!({"name":"cancel","gas":500});
        let mut row = json!({"name":"cancel","status":"panic","gas_consumed":300,"gas_counter":200,"values":["0x1"],"syscalls":{},"effects":[]});
        assert!(observe(&input, &row).is_err());
        input["status"] = json!("panic");
        let valid = observe(&input, &row).unwrap();
        row["values"] = json!(["0x2"]);
        assert_ne!(valid.hash, observe(&input, &row).unwrap().hash);
        row["gas_counter"] = json!(201);
        assert!(observe(&input, &row).is_err());
        row["gas_counter"] = json!(200);
        row["effects"] = json!(null);
        assert!(observe(&input, &row).is_err());
    }

    #[test]
    fn reject_malformed_and_refunded_host_effects() {
        for mut effect in [
            json!([]),
            json!(["StorageRead", "50"]),
            json!(["EmitEvent", "80", "1", "2", "90"]),
            json!(["GetExecutionInfo", "bad", "20"]),
        ] {
            assert!(normalize(&mut effect).is_err());
        }
    }
}
