//! Encoding of [`Instruction`] into one machine word (below 2^65) and the inverse decoding.
//!
//! Layout (bits): `off0 + 2^15` at 0..16, `off1 + 2^15` at 16..32, `off2 + 2^15` at 32..48,
//! fifteen flag bits at 48..63, opcode extension at 63..65.

use std::fmt;

use crate::instruction::{
    ApUpdate, Instruction, Op1Addr, Opcode, OpcodeExtension, PcUpdate, Register, Res,
};

const OFFSET_BIAS: i32 = 1 << 15;
const FLAGS_SHIFT: u32 = 48;
const EXTENSION_SHIFT: u32 = 63;

const DST_REG: u32 = 0;
const OP0_REG: u32 = 1;
const OP1_IMM: u32 = 2;
const OP1_FP: u32 = 3;
const OP1_AP: u32 = 4;
const RES_ADD: u32 = 5;
const RES_MUL: u32 = 6;
const PC_JUMP_ABS: u32 = 7;
const PC_JUMP_REL: u32 = 8;
const PC_JNZ: u32 = 9;
const AP_ADD: u32 = 10;
const AP_ADD1: u32 = 11;
const OPCODE_CALL: u32 = 12;
const OPCODE_RET: u32 = 13;
const OPCODE_ASSERT_EQ: u32 = 14;

/// Why a word is not the encoding of any instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecodeError {
    /// The word is at least 2^65.
    TooWide,
    /// Opcode extension 3 is QM31 and is accepted; values above it do not exist.
    UnknownExtension(u8),
    /// More than one flag of a one-hot group is set. The payload names the group.
    NotOneHot(&'static str),
    /// `res` flags set together with `jnz`.
    ResWithJnz,
    /// `call` combined with an explicit `ap` update.
    ApUpdateWithCall,
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooWide => write!(f, "word does not fit in 65 bits"),
            Self::UnknownExtension(ext) => write!(f, "unknown opcode extension {ext}"),
            Self::NotOneHot(group) => write!(f, "flag group `{group}` is not one-hot"),
            Self::ResWithJnz => write!(f, "res flags are set on a jnz instruction"),
            Self::ApUpdateWithCall => write!(f, "call carries an explicit ap update"),
        }
    }
}

impl std::error::Error for DecodeError {}

fn bit(flags: u128, index: u32) -> bool {
    (flags >> index) & 1 == 1
}

fn encode_offset(off: i16) -> u128 {
    // In range [0, 2^16) by construction.
    u128::from((i32::from(off) + OFFSET_BIAS).unsigned_abs())
}

fn decode_offset(word: u128, shift: u32) -> i16 {
    let biased = i32::try_from((word >> shift) & 0xffff).unwrap_or(0);
    i16::try_from(biased - OFFSET_BIAS).unwrap_or(0)
}

fn one_hot<T: Copy>(group: &'static str, options: &[(bool, T)], none: T) -> Result<T, DecodeError> {
    let mut chosen = None;
    for &(set, value) in options {
        if set {
            if chosen.is_some() {
                return Err(DecodeError::NotOneHot(group));
            }
            chosen = Some(value);
        }
    }
    Ok(chosen.unwrap_or(none))
}

/// Encodes an instruction word. The immediate, if any, is a separate word and is not included.
pub fn encode(instruction: &Instruction) -> u128 {
    let mut flags: u128 = 0;
    let mut set = |index: u32, on: bool| {
        if on {
            flags |= 1 << index;
        }
    };
    set(DST_REG, instruction.dst_register == Register::Fp);
    set(OP0_REG, instruction.op0_register == Register::Fp);
    set(OP1_IMM, instruction.op1_addr == Op1Addr::Imm);
    set(OP1_FP, instruction.op1_addr == Op1Addr::Fp);
    set(OP1_AP, instruction.op1_addr == Op1Addr::Ap);
    set(RES_ADD, instruction.res == Res::Add);
    set(RES_MUL, instruction.res == Res::Mul);
    set(PC_JUMP_ABS, instruction.pc_update == PcUpdate::Jump);
    set(PC_JUMP_REL, instruction.pc_update == PcUpdate::JumpRel);
    set(PC_JNZ, instruction.pc_update == PcUpdate::Jnz);
    set(AP_ADD, instruction.ap_update == ApUpdate::Add);
    set(AP_ADD1, instruction.ap_update == ApUpdate::Add1);
    set(OPCODE_CALL, instruction.opcode == Opcode::Call);
    set(OPCODE_RET, instruction.opcode == Opcode::Ret);
    set(OPCODE_ASSERT_EQ, instruction.opcode == Opcode::AssertEq);
    let extension: u128 = match instruction.opcode_extension {
        OpcodeExtension::Stone => 0,
        OpcodeExtension::Blake2s => 1,
        OpcodeExtension::Blake2sFinalize => 2,
        OpcodeExtension::Qm31 => 3,
    };
    (extension << EXTENSION_SHIFT)
        | (flags << FLAGS_SHIFT)
        | (encode_offset(instruction.off2) << 32)
        | (encode_offset(instruction.off1) << 16)
        | encode_offset(instruction.off0)
}

/// Decodes an instruction word, rejecting every word that [`encode`] cannot produce.
pub fn decode(word: u128) -> Result<Instruction, DecodeError> {
    if word >> 65 != 0 {
        return Err(DecodeError::TooWide);
    }
    let flags = (word >> FLAGS_SHIFT) & 0x7fff;
    let opcode_extension = match u8::try_from(word >> EXTENSION_SHIFT).unwrap_or(u8::MAX) {
        0 => OpcodeExtension::Stone,
        1 => OpcodeExtension::Blake2s,
        2 => OpcodeExtension::Blake2sFinalize,
        3 => OpcodeExtension::Qm31,
        other => return Err(DecodeError::UnknownExtension(other)),
    };
    let reg = |index| if bit(flags, index) { Register::Fp } else { Register::Ap };
    let op1_addr = one_hot(
        "op1_addr",
        &[
            (bit(flags, OP1_IMM), Op1Addr::Imm),
            (bit(flags, OP1_FP), Op1Addr::Fp),
            (bit(flags, OP1_AP), Op1Addr::Ap),
        ],
        Op1Addr::Op0,
    )?;
    let pc_update = one_hot(
        "pc_update",
        &[
            (bit(flags, PC_JUMP_ABS), PcUpdate::Jump),
            (bit(flags, PC_JUMP_REL), PcUpdate::JumpRel),
            (bit(flags, PC_JNZ), PcUpdate::Jnz),
        ],
        PcUpdate::Regular,
    )?;
    let res_flags = [(bit(flags, RES_ADD), Res::Add), (bit(flags, RES_MUL), Res::Mul)];
    let res = if pc_update == PcUpdate::Jnz {
        if res_flags.iter().any(|(set, _)| *set) {
            return Err(DecodeError::ResWithJnz);
        }
        Res::Unconstrained
    } else {
        one_hot("res", &res_flags, Res::Op1)?
    };
    let opcode = one_hot(
        "opcode",
        &[
            (bit(flags, OPCODE_CALL), Opcode::Call),
            (bit(flags, OPCODE_RET), Opcode::Ret),
            (bit(flags, OPCODE_ASSERT_EQ), Opcode::AssertEq),
        ],
        Opcode::Nop,
    )?;
    let ap_flags = [(bit(flags, AP_ADD), ApUpdate::Add), (bit(flags, AP_ADD1), ApUpdate::Add1)];
    let ap_update = if opcode == Opcode::Call {
        if ap_flags.iter().any(|(set, _)| *set) {
            return Err(DecodeError::ApUpdateWithCall);
        }
        ApUpdate::Add2
    } else {
        one_hot("ap_update", &ap_flags, ApUpdate::Regular)?
    };
    Ok(Instruction {
        off0: decode_offset(word, 0),
        off1: decode_offset(word, 16),
        off2: decode_offset(word, 32),
        dst_register: reg(DST_REG),
        op0_register: reg(OP0_REG),
        op1_addr,
        res,
        pc_update,
        ap_update,
        opcode,
        opcode_extension,
    })
}

#[cfg(test)]
mod tests {
    use super::{DecodeError, decode, encode};
    use crate::instruction::{
        ApUpdate, Instruction, Op1Addr, Opcode, OpcodeExtension, PcUpdate, Register, Res,
    };

    /// `ret` as assembled by upstream: 0x208b7fff7fff7ffe.
    const RET_WORD: u128 = 0x208b_7fff_7fff_7ffe;

    #[test]
    fn ret_matches_upstream_word() {
        let ret = Instruction {
            off0: -2,
            off1: -1,
            off2: -1,
            dst_register: Register::Fp,
            op0_register: Register::Fp,
            op1_addr: Op1Addr::Fp,
            res: Res::Op1,
            pc_update: PcUpdate::Jump,
            ap_update: ApUpdate::Regular,
            opcode: Opcode::Ret,
            opcode_extension: OpcodeExtension::Stone,
        };
        assert_eq!(encode(&ret), RET_WORD);
        assert_eq!(decode(RET_WORD), Ok(ret));
    }

    #[test]
    fn rejects_two_op1_sources() {
        let word = RET_WORD | (1 << (48 + 2));
        assert_eq!(decode(word), Err(DecodeError::NotOneHot("op1_addr")));
    }

    #[test]
    fn decode_then_encode_is_identity_on_a_sweep() {
        // Every flag pattern with fixed offsets: whatever decodes must re-encode to itself.
        let mut accepted = 0_u32;
        for flags in 0_u128..(1 << 15) {
            for ext in 0_u128..4 {
                let word = (ext << 63) | (flags << 48) | 0x8001_7fff_8000;
                if let Ok(instruction) = decode(word) {
                    accepted += 1;
                    assert_eq!(encode(&instruction), word, "flags {flags:#x}");
                }
            }
        }
        assert!(accepted > 0);
    }
}
