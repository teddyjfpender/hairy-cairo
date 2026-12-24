//! Sierra programs, read independently of upstream.
//!
//! The readers: [`text`] splits the textual Sierra format into its four sections, and [`json`]
//! decodes upstream's versioned Sierra JSON into the full program model the production compiler
//! (`hc-compile`) consumes. [`class`] decodes the program inside a Starknet contract class.

pub mod assembly;
pub mod class;
pub mod json;
pub mod program;
pub mod render;
pub mod text;
pub mod write;

pub use assembly::{parse_text, read_program};
pub use class::{class_sierra, class_versions};
pub use json::{
    BranchInfo, BranchTarget, Function, FunctionId, GenericArg, Invocation, JsonError,
    LibfuncDeclaration, LibfuncId, LongId, SierraProgram, Statement, TypeDeclaration, TypeId,
    TypeInfo, VarId, next_statement, parse_json,
};
pub use program::{FunctionDecl, LibfuncDecl, Program, TypeDecl};
pub use render::render;
pub use text::{ParseError, parse};
pub use write::to_json;
