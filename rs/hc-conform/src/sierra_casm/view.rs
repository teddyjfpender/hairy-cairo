//! A decoded view of a CASM artifact, the statement layout upstream recorded for it, and what
//! its certificate claims.

use anyhow::{Context, Result, anyhow};
use hc_casm::{ApUpdate, Instruction, Op1Addr, Opcode, PcUpdate, Register};
use hc_oracle::casm::CasmArtifact;
use serde_json::Value;

/// One decoded instruction.
#[derive(Debug, Clone)]
pub struct Placed {
    /// Offset of the instruction word.
    pub pc: usize,
    /// The instruction word.
    pub word: u128,
    /// Its decoding.
    pub instruction: Instruction,
    /// The immediate, when the instruction has one, if it fits an `i128`.
    pub immediate: Option<i128>,
}

impl Placed {
    /// Words occupied.
    pub fn size(&self) -> usize {
        usize::from(self.instruction.size())
    }

    /// Target of a relative jump or relative call carried in the immediate.
    pub fn relative_target(&self) -> Option<usize> {
        let relative = matches!(self.instruction.pc_update, PcUpdate::JumpRel | PcUpdate::Jnz);
        if !relative || self.instruction.op1_addr != Op1Addr::Imm {
            return None;
        }
        let target = i128::try_from(self.pc).ok()? + self.immediate?;
        usize::try_from(target).ok()
    }

    /// Memory cells the instruction reads or writes, as `(register, offset)` relative to the
    /// instruction's own `ap`/`fp`. `[op0 + off2]` (a double dereference) is not listed.
    pub fn cells(&self) -> Vec<(Register, i16)> {
        let i = &self.instruction;
        let mut cells = vec![(i.dst_register, i.off0), (i.op0_register, i.off1)];
        match i.op1_addr {
            Op1Addr::Ap => cells.push((Register::Ap, i.off2)),
            Op1Addr::Fp => cells.push((Register::Fp, i.off2)),
            Op1Addr::Imm | Op1Addr::Op0 => {}
        }
        cells
    }

    /// Change of `ap` after this instruction, when it is statically known.
    pub fn ap_delta(&self) -> Option<i128> {
        match self.instruction.ap_update {
            ApUpdate::Regular => Some(0),
            ApUpdate::Add1 => Some(1),
            ApUpdate::Add2 => Some(2),
            ApUpdate::Add => self.immediate.filter(|_| self.instruction.op1_addr == Op1Addr::Imm),
        }
    }

    /// True if control never falls through to the next instruction.
    pub fn ends_straight_line(&self) -> bool {
        matches!(self.instruction.pc_update, PcUpdate::Jump | PcUpdate::JumpRel)
            || matches!(self.instruction.opcode, Opcode::Call | Opcode::Ret)
    }
}

/// Decodes every instruction of `artifact`.
pub fn decode(artifact: &CasmArtifact) -> Result<Vec<Placed>> {
    artifact
        .instructions
        .iter()
        .map(|placed| {
            let word: u128 = artifact
                .bytecode
                .get(placed.pc)
                .and_then(|w| w.parse().ok())
                .ok_or_else(|| anyhow!("no instruction word at pc {}", placed.pc))?;
            let instruction = hc_casm::decode(word)
                .map_err(|e| anyhow!("pc {}: {e}", placed.pc))
                .context("decoding the base program")?;
            let immediate = (instruction.op1_addr == Op1Addr::Imm)
                .then(|| artifact.bytecode.get(placed.pc + 1).and_then(|w| w.parse().ok()))
                .flatten();
            Ok(Placed { pc: placed.pc, word, instruction, immediate })
        })
        .collect()
}

/// One statement as upstream placed it, and whether the certificate claims it.
#[derive(Debug, Clone)]
pub struct Statement {
    /// Index in `statements`.
    pub index: usize,
    /// `[start, end)` in the bytecode.
    pub start: usize,
    /// End of the range (exclusive).
    pub end: usize,
    /// Generic libfunc id, or `return`.
    pub libfunc: String,
    /// The v1 certificate's implementation for it (`uncertified` when not claimed).
    pub implementation: String,
}

impl Statement {
    /// Whether the certificate claims this statement (a forgery inside it must be rejected).
    pub fn claimed(&self) -> bool {
        self.implementation != "uncertified"
    }
}

/// The statement layout from upstream's `facts`, with the claims of the v1 certificate `cert`.
pub fn statements(facts: &Value, cert: &Value) -> Result<Vec<Statement>> {
    let list = facts["statements"].as_array().ok_or_else(|| anyhow!("no statements"))?;
    list.iter()
        .enumerate()
        .map(|(index, s)| {
            let range = |i: usize| {
                s["pc_range"][i]
                    .as_u64()
                    .and_then(|v| usize::try_from(v).ok())
                    .ok_or_else(|| anyhow!("statement {index}: bad pc_range"))
            };
            let libfunc = s["impl"]["libfunc"].as_str().unwrap_or("return").to_owned();
            let implementation = cert["statements"][index]["impl"]
                .as_str()
                .ok_or_else(|| anyhow!("certificate has no statement {index}"))?
                .to_owned();
            Ok(Statement { index, start: range(0)?, end: range(1)?, libfunc, implementation })
        })
        .collect()
}

/// Parses `[ap+0]` / `[fp-3]`.
pub fn parse_cell(text: &str) -> Option<(Register, i16)> {
    let inner = text.strip_prefix('[')?.strip_suffix(']')?;
    let (register, offset) = inner.split_at(2);
    let register = match register {
        "ap" => Register::Ap,
        "fp" => Register::Fp,
        _ => return None,
    };
    let offset = offset.strip_prefix('+').unwrap_or(offset);
    Some((register, offset.parse().ok()?))
}

#[cfg(test)]
mod tests {
    use hc_casm::Register;

    use super::parse_cell;

    #[test]
    fn parses_cells() {
        assert_eq!(parse_cell("[ap+0]"), Some((Register::Ap, 0)));
        assert_eq!(parse_cell("[fp-3]"), Some((Register::Fp, -3)));
        assert_eq!(parse_cell("ap+0"), None);
    }
}
