//! Shared vocabulary for the Rust side of hairy-cairo.
//!
//! This crate holds only plain data that crosses crate boundaries: the resource report every
//! runner emits, the certificate envelope every compiler stage emits, and content digests. It has
//! no knowledge of Cairo semantics (the checker registry's claim table, generated from the Lean
//! sources, is data); those live in `hc-sierra` and `hc-casm`, and the trusted
//! definitions live in the Lean `spec/` package.

pub mod canonical;
pub mod certificate;
pub mod claim_table;
pub mod claims;
pub mod digest;
pub mod entry;
pub mod resources;
mod target;

pub use canonical::{CanonicalError, to_canonical};
pub use certificate::{CERTIFICATE_FORMAT_VERSION, CertificateEnvelope, Stage};
pub use digest::sha256_hex;
pub use resources::ResourceReport;
pub use target::CairoTarget;
