//! CASM instructions, their machine encoding, and the assembly-level forms a compiler emits.
//!
//! The definitions in [`instruction`] and [`encoding`] mirror `spec/HairyCairoSpec/Casm/
//! Instruction.lean` and `spec/HairyCairoSpec/Casm/Encoding.lean`, which are normative. The
//! upstream encoder this must agree with bit for bit is `cairo-lang-casm-2.19.6/src/encoder.rs`;
//! `hc-conform` checks that agreement on every instruction in the conformance corpus.
//! [`assembly`], [`operand`] and [`hint`] are the forms `hc-compile` emits and renders.

pub mod assembly;
pub mod encoding;
pub mod hint;
pub mod instruction;
pub mod operand;

pub use assembly::{Body, CasmInstr};
pub use encoding::{DecodeError, decode, encode};
pub use hint::Hint;
pub use instruction::{
    ApUpdate, Instruction, Op1Addr, Opcode, OpcodeExtension, PcUpdate, Register, Res,
};
pub use operand::{CellRef, DerefOrImm, Operation, ResOperand};
