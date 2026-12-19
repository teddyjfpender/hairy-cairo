//! Untrusted witness generation for small closed, hint-free CASM programs.
//! This producer only understands pushes, unsigned equality paths and RET.
//! The Lean verifier decodes the actual words again and checks every step.

use hc_casm::{ApUpdate, Op1Addr, Opcode, OpcodeExtension, PcUpdate, Register, Res};
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};
use serde_json::{Value, json};

use crate::registry::prime;

fn stack(memory: &[BigInt], frame: usize, offset: i16) -> Option<&BigInt> {
    let addr = memory.len().checked_add_signed(isize::from(offset))?;
    if addr < frame { None } else { memory.get(addr) }
}

fn word(s: &Value) -> Option<BigInt> {
    let n: BigInt = s.as_str()?.parse().ok()?;
    (n >= BigInt::zero() && n < prime() && n.to_string() == s.as_str()?).then_some(n)
}

fn partition(words: &[Value], rows: &[Value]) -> Option<()> {
    let mut pc = 0;
    for row in rows {
        let size = hc_casm::decode(word(words.get(pc)?)?.to_u128()?).ok()?.size();
        if row["pc"].as_u64()? != u64::try_from(pc).ok()?
            || row["size"].as_u64()? != u64::from(size)
        {
            return None;
        }
        pc += usize::from(size);
    }
    (pc == words.len()).then_some(())
}

// The sentinel frame and final stack end use the relocated Cairo VM layout.
fn execute(words: &[Value]) -> Option<(usize, Vec<BigInt>)> {
    if words.len() > 65_533 {
        return None;
    }
    let mut memory = vec![BigInt::zero()];
    memory.extend(words.iter().map(word).collect::<Option<Vec<_>>>()?);
    memory.extend([BigInt::zero(), BigInt::zero()]);
    let frame = memory.len();
    let mut pc = 1;
    for steps in 0..=4096 {
        if pc == 0 || pc > words.len() || memory.len() > 65_536 {
            return None;
        }
        let i = hc_casm::decode(memory[pc].to_u128()?).ok()?;
        if i.opcode_extension != OpcodeExtension::Stone {
            return None;
        }
        if i.opcode == Opcode::Ret {
            let end = BigInt::from(memory.len());
            memory[frame - 2].clone_from(&end);
            memory[frame - 1] = end;
            return Some((steps, memory));
        }
        let rhs = match i.op1_addr {
            Op1Addr::Imm if i.off2 == 1 && pc < words.len() => memory.get(pc + 1)?,
            Op1Addr::Ap => stack(&memory, frame, i.off2)?,
            _ => return None,
        };
        let next = pc + usize::from(i.size());
        pc = match (i.opcode, i.pc_update, i.ap_update) {
            (Opcode::AssertEq, PcUpdate::Regular, ApUpdate::Add1)
                if i.dst_register == Register::Ap =>
            {
                let value = match i.res {
                    Res::Op1 if i.off0 == 0 => rhs.clone(),
                    Res::Add if i.op0_register == Register::Ap && i.off1 == 0 => {
                        (stack(&memory, frame, i.off0)? + prime() - rhs) % prime()
                    }
                    _ => return None,
                };
                memory.push(value);
                next
            }
            (Opcode::Nop, PcUpdate::JumpRel, ApUpdate::Regular) if i.res == Res::Op1 => {
                pc.checked_add(rhs.to_usize()?)?
            }
            (Opcode::Nop, PcUpdate::Jnz, ApUpdate::Regular) if i.dst_register == Register::Ap => {
                if stack(&memory, frame, i.off0)?.is_zero() {
                    next
                } else {
                    pc.checked_add(rhs.to_usize()?)?
                }
            }
            _ => return None,
        };
    }
    None
}

/// Compute a candidate memory image. Admission requires separate Lean replay.
pub fn closed(casm: &[u8]) -> Result<Value, String> {
    let doc: Value = serde_json::from_slice(casm).map_err(|e| e.to_string())?;
    let words = doc["bytecode"].as_array().ok_or("missing CASM words")?;
    let rows = doc["instructions"].as_array().ok_or("missing CASM instructions")?;
    if !rows.iter().all(|row| row["hints"].as_array().is_some_and(Vec::is_empty)) {
        return Err("OBL-AUTO-RUN: hints are outside the closed fragment".into());
    }
    partition(words, rows).ok_or("OBL-AUTO-CASM: invalid instruction boundaries")?;
    let (steps, image) =
        execute(words).ok_or("OBL-AUTO-RUN: unable to construct a closed execution witness")?;
    Ok(json!({
        "format": "hc-execution/closed/v1", "casm_sha256": hc_core::sha256_hex(casm),
        "steps": steps, "memory": image.iter().map(ToString::to_string).collect::<Vec<_>>(),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn casm(words: &[&str]) -> Vec<u8> {
        json!({"bytecode": words, "instructions": [
            {"pc": 0, "size": 2, "hints": []}, {"pc": 2, "size": 1, "hints": []}
        ]})
        .to_string()
        .into_bytes()
    }

    #[test]
    fn relocated_literal() {
        let data = casm(&["5189976364521848832", "42", "2345108766317314046"]);
        let wit = closed(&data).expect("closed literal");
        assert_eq!(wit["steps"], 1);
        assert_eq!(
            wit["memory"],
            json!(["0", "5189976364521848832", "42", "2345108766317314046", "7", "7", "42"])
        );
    }

    #[test]
    fn reject_incomplete_code() {
        for data in [casm(&[]), casm(&["5189976364521848832"]), casm(&["74168662805676031", "0"])] {
            assert!(closed(&data).is_err());
        }
    }
}
