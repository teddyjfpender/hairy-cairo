//! CASM instructions and their machine encoding.
//!
//! The definitions here mirror `spec/HairyCairoSpec/Casm/Instruction.lean` and
//! `spec/HairyCairoSpec/Casm/Encoding.lean`, which are normative. The upstream encoder this must
//! agree with bit for bit is `cairo-lang-casm-2.19.6/src/encoder.rs`; `hc-conform` checks that
//! agreement on every instruction in the conformance corpus.

pub mod encoding;
pub mod instruction;

pub use encoding::{DecodeError, decode, encode};
pub use instruction::{
    ApUpdate, Instruction, Op1Addr, Opcode, OpcodeExtension, PcUpdate, Register, Res,
};
