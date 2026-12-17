//! Sierra programs, read independently of upstream.
//!
//! This is the skeleton of the production Sierra front end. Today it splits the textual Sierra
//! format into its four sections and recovers declaration identifiers; type checking against the
//! libfunc signatures in `libfuncs/` comes next (see `docs/spec/13-roadmap.md`).

pub mod program;
pub mod text;

pub use program::{FunctionDecl, LibfuncDecl, Program, TypeDecl};
pub use text::{ParseError, parse};
