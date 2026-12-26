//! Prices that the Starknet protocol sets. The Cairo compiler does not know them.
//!
//! `tools/gen_gas_prices.py` writes `prices.json` from the published constants of blockifier.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail};
use serde::Deserialize;

use super::class::Unsupported;

const TABLES: &str = include_str!("prices.json");

#[derive(Debug, Deserialize)]
struct File {
    format: String,
    tables: Vec<Prices>,
}

/// The prices of one Starknet version.
#[derive(Clone, Debug, Deserialize)]
pub(super) struct Prices {
    pub(super) starknet: String,
    pub(super) source: String,
    pub(super) max_class_felts: u64,
    pub(super) event_data_felt: i64,
    pub(super) event_key_felt: i64,
    /// A transaction pays this for each storage slot that was empty before. No call pays it.
    pub(super) new_slot: i64,
    pub(super) builtins: BTreeMap<String, i64>,
    syscalls: BTreeMap<String, Syscall>,
}

/// The full price of a system call, with the part that the compiler prepays.
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(from = "(i64, i64)")]
pub(super) struct Syscall {
    pub(super) base: i64,
    /// For each element of the calldata or the payload.
    pub(super) per_felt: i64,
}

impl From<(i64, i64)> for Syscall {
    fn from((base, per_felt): (i64, i64)) -> Self {
        Self { base, per_felt }
    }
}

impl Prices {
    /// All tables, newest first.
    pub(super) fn all() -> Result<Vec<Self>> {
        let file: File = serde_json::from_str(TABLES).context("reading prices.json")?;
        if file.format != "hc-gas-prices/v1" {
            bail!("unknown price format {}", file.format);
        }
        Ok(file.tables.into_iter().rev().collect())
    }

    pub(super) fn syscall(&self, name: &str) -> Result<Syscall> {
        self.syscalls.get(name).copied().ok_or_else(|| {
            Unsupported(format!(
                "system call {name} has no price in the table of Starknet {}",
                self.starknet
            ))
            .into()
        })
    }
}

/// The name that the protocol gives to a Sierra system call.
pub(super) fn syscall_name(operation: &str) -> Option<&'static str> {
    Some(match operation {
        "call_contract_syscall" => "CallContract",
        "deploy_syscall" => "Deploy",
        "emit_event_syscall" => "EmitEvent",
        "get_block_hash_syscall" => "GetBlockHash",
        "get_class_hash_at_syscall" => "GetClassHashAt",
        "get_execution_info_syscall"
        | "get_execution_info_v2_syscall"
        | "get_execution_info_v3_syscall" => "GetExecutionInfo",
        "keccak_syscall" => "Keccak",
        "library_call_syscall" => "LibraryCall",
        "meta_tx_v0_syscall" => "MetaTxV0",
        "replace_class_syscall" => "ReplaceClass",
        "secp256k1_add_syscall" => "Secp256k1Add",
        "secp256k1_get_point_from_x_syscall" => "Secp256k1GetPointFromX",
        "secp256k1_get_xy_syscall" => "Secp256k1GetXy",
        "secp256k1_mul_syscall" => "Secp256k1Mul",
        "secp256k1_new_syscall" => "Secp256k1New",
        "secp256r1_add_syscall" => "Secp256r1Add",
        "secp256r1_get_point_from_x_syscall" => "Secp256r1GetPointFromX",
        "secp256r1_get_xy_syscall" => "Secp256r1GetXy",
        "secp256r1_mul_syscall" => "Secp256r1Mul",
        "secp256r1_new_syscall" => "Secp256r1New",
        "send_message_to_l1_syscall" => "SendMessageToL1",
        "sha256_process_block_syscall" => "Sha256ProcessBlock",
        "sha512_process_block_syscall" => "Sha512ProcessBlock",
        "storage_read_syscall" => "StorageRead",
        "storage_write_syscall" => "StorageWrite",
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_table_prices_every_known_call() -> Result<()> {
        let tables = Prices::all()?;
        assert_eq!(tables[0].starknet, "0.14.5");
        for prices in &tables {
            for name in ["StorageRead", "CallContract", "KeccakRound", "EmitEvent"] {
                assert!(prices.syscall(name)?.base >= 10_000);
            }
        }
        assert!(tables[0].syscall("Unheard").is_err());
        assert_eq!(syscall_name("unheard_syscall"), None);
        Ok(())
    }
}
