//! Assembly-level CASM: the instruction forms a Sierra compiler emits, their size, textual
//! rendering and assembly into words, matching upstream `cairo-lang-casm-2.19.6/src/
//! instructions.rs` and `assembler.rs` (cited, not copied).

use std::fmt;

use num_bigint::BigInt;

use crate::encoding::encode;
use crate::hint::Hint;
use crate::instruction::{
    ApUpdate, Instruction, Op1Addr, Opcode, OpcodeExtension, PcUpdate, Register, Res,
};
use crate::operand::{CellRef, DerefOrImm, Operation, ResOperand};

/// The instruction forms a Sierra compiler emits.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Body {
    /// `ap += res`.
    AddAp(ResOperand),
    /// `dst = res`.
    AssertEq(CellRef, ResOperand),
    /// A packed M31 equality with the QM31 extension.
    Qm31Eq(CellRef, ResOperand),
    /// One BLAKE2s compression. The result pointer is written at AP.
    Blake {
        /// Digest state pointer.
        state: CellRef,
        /// Cumulative input length.
        count: CellRef,
        /// Input block pointer.
        block: CellRef,
        /// Whether this is the last block.
        last: bool,
    },
    /// `call rel|abs target`.
    Call {
        /// Relative?
        relative: bool,
        /// Target.
        target: DerefOrImm,
    },
    /// `jmp rel|abs target`.
    Jump {
        /// Relative?
        relative: bool,
        /// Target.
        target: DerefOrImm,
    },
    /// `jmp rel target if cond != 0`.
    Jnz {
        /// Condition cell.
        condition: CellRef,
        /// Relative offset.
        target: DerefOrImm,
    },
    /// `ret`.
    Ret,
}

impl Body {
    /// The jump, call or jnz target, if this body has one.
    pub fn target_mut(&mut self) -> Option<&mut DerefOrImm> {
        match self {
            Self::Call { target, .. } | Self::Jump { target, .. } | Self::Jnz { target, .. } => {
                Some(target)
            }
            _ => None,
        }
    }
}

/// A body, whether it increments `ap`, and the hints that run before it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CasmInstr {
    /// What it does.
    pub body: Body,
    /// `, ap++`.
    pub inc_ap: bool,
    /// Hints run before it.
    pub hints: Vec<Hint>,
}

impl CasmInstr {
    /// An instruction without hints.
    pub fn new(body: Body, inc_ap: bool) -> Self {
        Self { body, inc_ap, hints: Vec::new() }
    }

    /// `ret`.
    pub fn ret() -> Self {
        Self::new(Body::Ret, false)
    }

    /// Words occupied (two with an immediate).
    pub fn size(&self) -> usize {
        let res = |r: &ResOperand| match r {
            ResOperand::Imm(_) | ResOperand::BinOp(_, _, DerefOrImm::Imm(_)) => 2,
            _ => 1,
        };
        let d = |t: &DerefOrImm| if matches!(t, DerefOrImm::Imm(_)) { 2 } else { 1 };
        match &self.body {
            Body::AddAp(r) | Body::AssertEq(_, r) | Body::Qm31Eq(_, r) => res(r),
            Body::Call { target, .. } | Body::Jump { target, .. } | Body::Jnz { target, .. } => {
                d(target)
            }
            Body::Blake { .. } | Body::Ret => 1,
        }
    }

    /// The decoded instruction word and its immediate, exactly as upstream assembles it. An error
    /// for combinations upstream asserts against (for example `ap++` on a `call`).
    pub fn assemble(&self) -> Result<(Instruction, Option<BigInt>), String> {
        let inc = if self.inc_ap { ApUpdate::Add1 } else { ApUpdate::Regular };
        let jump_kind = |rel: bool| if rel { PcUpdate::JumpRel } else { PcUpdate::Jump };
        match &self.body {
            Body::AddAp(r) => {
                if self.inc_ap {
                    return Err("add_ap with ap++".into());
                }
                let d = describe(r);
                Ok((
                    word(-1, &d, Register::Fp, PcUpdate::Regular, ApUpdate::Add, Opcode::Nop),
                    d.imm,
                ))
            }
            Body::AssertEq(a, r) | Body::Qm31Eq(a, r) => {
                let d = describe(r);
                let mut inst =
                    word(a.offset, &d, a.register, PcUpdate::Regular, inc, Opcode::AssertEq);
                if matches!(self.body, Body::Qm31Eq(..)) {
                    inst.opcode_extension = OpcodeExtension::Qm31;
                }
                Ok((inst, d.imm))
            }
            Body::Blake { state, count, block, last } => {
                if !self.inc_ap {
                    return Err("BLAKE2s requires ap++".into());
                }
                let mut d = describe(&ResOperand::Deref(*block));
                d.off1 = state.offset;
                d.op0 = state.register;
                let mut inst =
                    word(count.offset, &d, count.register, PcUpdate::Regular, inc, Opcode::Nop);
                inst.opcode_extension =
                    if *last { OpcodeExtension::Blake2sFinalize } else { OpcodeExtension::Blake2s };
                Ok((inst, None))
            }
            Body::Call { relative, target } => {
                if self.inc_ap {
                    return Err("call with ap++".into());
                }
                let d = describe(&target.clone().into());
                let d = Description { off1: 1, op0: Register::Ap, res: Res::Op1, ..d };
                Ok((
                    word(0, &d, Register::Ap, jump_kind(*relative), ApUpdate::Add2, Opcode::Call),
                    d.imm,
                ))
            }
            Body::Jump { relative, target } => {
                let d = describe(&target.clone().into());
                let d = Description { op0: Register::Fp, res: Res::Op1, ..d };
                Ok((word(-1, &d, Register::Fp, jump_kind(*relative), inc, Opcode::Nop), d.imm))
            }
            Body::Jnz { condition, target } => {
                let d = describe(&target.clone().into());
                let d = Description { off1: -1, op0: Register::Fp, res: Res::Unconstrained, ..d };
                Ok((
                    word(condition.offset, &d, condition.register, PcUpdate::Jnz, inc, Opcode::Nop),
                    d.imm,
                ))
            }
            Body::Ret => {
                if self.inc_ap {
                    return Err("ret with ap++".into());
                }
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
                Ok((ret, None))
            }
        }
    }

    /// The words the instruction occupies: the encoded word, then the immediate if any.
    pub fn words(&self) -> Result<Vec<BigInt>, String> {
        let mut out = Vec::with_capacity(self.size());
        self.append_words(&mut out)?;
        Ok(out)
    }

    /// Append the instruction and its optional immediate to an existing program.
    pub fn append_words(&self, out: &mut Vec<BigInt>) -> Result<(), String> {
        let (w, imm) = self.assemble()?;
        out.push(BigInt::from(encode(&w)));
        if let Some(v) = imm {
            out.push(v);
        }
        Ok(())
    }

    /// Upstream's `text`: Python renderings of the hints, one `%{ … %}` line each, then the body.
    pub fn text(&self) -> Result<String, String> {
        let mut out = String::new();
        for h in &self.hints {
            let p =
                h.python().ok_or_else(|| format!("no Python rendering for hint {}", h.debug()))?;
            out.push_str("%{ ");
            out.push_str(&p);
            out.push_str(" %}\n");
        }
        out.push_str(&self.to_string());
        Ok(out)
    }
}

impl fmt::Display for CasmInstr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rel = |r: bool| if r { "rel" } else { "abs" };
        match &self.body {
            Body::AddAp(r) => write!(f, "ap += {r}")?,
            Body::AssertEq(a, r) => write!(f, "{a} = {r}")?,
            Body::Qm31Eq(a, r) => write!(f, "{{QM31}} {a} = {r}")?,
            Body::Blake { state, count, block, last } => write!(
                f,
                "blake2s[state={state}, message={block}, byte_count={count}, finalize={last}] => [ap + 0]"
            )?,
            Body::Call { relative, target } => write!(f, "call {} {target}", rel(*relative))?,
            Body::Jump { relative, target } => write!(f, "jmp {} {target}", rel(*relative))?,
            Body::Jnz { condition, target } => write!(f, "jmp rel {target} if {condition} != 0")?,
            Body::Ret => f.write_str("ret")?,
        }
        if self.inc_ap {
            f.write_str(", ap++")?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone)]
struct Description {
    off1: i16,
    off2: i16,
    imm: Option<BigInt>,
    op0: Register,
    op1: Op1Addr,
    res: Res,
}

fn op1_of(r: Register) -> Op1Addr {
    if r == Register::Ap { Op1Addr::Ap } else { Op1Addr::Fp }
}

fn describe(r: &ResOperand) -> Description {
    match r {
        ResOperand::Deref(c) => Description {
            off1: -1,
            off2: c.offset,
            imm: None,
            op0: Register::Fp,
            op1: op1_of(c.register),
            res: Res::Op1,
        },
        ResOperand::DoubleDeref(c, k) => Description {
            off1: c.offset,
            off2: *k,
            imm: None,
            op0: c.register,
            op1: Op1Addr::Op0,
            res: Res::Op1,
        },
        ResOperand::Imm(v) => Description {
            off1: -1,
            off2: 1,
            imm: Some(v.clone()),
            op0: Register::Fp,
            op1: Op1Addr::Imm,
            res: Res::Op1,
        },
        ResOperand::BinOp(op, a, b) => {
            let bd = describe(&b.clone().into());
            Description {
                off1: a.offset,
                off2: bd.off2,
                imm: bd.imm,
                op0: a.register,
                op1: match b {
                    DerefOrImm::Imm(_) => Op1Addr::Imm,
                    DerefOrImm::Deref(c) => op1_of(c.register),
                },
                res: if *op == Operation::Add { Res::Add } else { Res::Mul },
            }
        }
    }
}

fn word(
    off0: i16,
    d: &Description,
    dst: Register,
    pc: PcUpdate,
    ap: ApUpdate,
    opcode: Opcode,
) -> Instruction {
    Instruction {
        off0,
        off1: d.off1,
        off2: d.off2,
        dst_register: dst,
        op0_register: d.op0,
        op1_addr: d.op1,
        res: d.res,
        pc_update: pc,
        ap_update: ap,
        opcode,
        opcode_extension: OpcodeExtension::Stone,
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;

    use super::{Body, CasmInstr};
    use crate::operand::{CellRef, DerefOrImm, Operation, ResOperand};

    #[test]
    fn ret_word_and_text() {
        let ret = CasmInstr::ret();
        assert_eq!(ret.words().unwrap(), vec![BigInt::from(0x208b_7fff_7fff_7ffe_u64)]);
        assert_eq!(ret.to_string(), "ret");
    }

    #[test]
    fn upstream_rendering_and_words() {
        // From the pinned u32_math artifact: `[fp + -4] = [ap + 1] + [fp + -3], ap++`.
        let i = CasmInstr::new(
            Body::AssertEq(
                CellRef::fp(-4),
                ResOperand::BinOp(
                    Operation::Add,
                    CellRef::ap(1),
                    DerefOrImm::Deref(CellRef::fp(-3)),
                ),
            ),
            true,
        );
        assert_eq!(i.to_string(), "[fp + -4] = [ap + 1] + [fp + -3], ap++");
        assert_eq!(i.words().unwrap(), vec!["5199827971526983676".parse::<BigInt>().unwrap()]);
    }
}
