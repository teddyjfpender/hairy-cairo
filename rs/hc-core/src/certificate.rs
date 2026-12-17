//! The certificate envelope shared by every stage.
//!
//! A certificate is a JSON document that the Lean checker (`checker/`, executable `hc-check`)
//! validates. Producers (the Haskell and Rust compilers) only ever *emit* this format; they never
//! link against the checker. The body of each stage's certificate is stage specific and is
//! documented in `docs/spec/04-certificates.md`.

use serde::{Deserialize, Serialize};

/// Version of the envelope format. Bumped on any incompatible change.
pub const CERTIFICATE_FORMAT_VERSION: u32 = 0;

/// The compiler stage a certificate speaks about.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Stage {
    /// Typed Core to lowered IR.
    CoreToLowered,
    /// Lowered IR to Sierra.
    LoweredToSierra,
    /// Sierra to CASM.
    SierraToCasm,
}

/// The envelope around every stage certificate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CertificateEnvelope {
    /// Must equal [`CERTIFICATE_FORMAT_VERSION`].
    pub format_version: u32,
    /// Which stage this certificate covers.
    pub stage: Stage,
    /// SHA-256 of the stage input artifact.
    pub input_sha256: String,
    /// SHA-256 of the stage output artifact.
    pub output_sha256: String,
    /// Stage-specific body.
    pub body: serde_json::Value,
}

impl CertificateEnvelope {
    /// An envelope with an empty body, as emitted by the trivial (identity) certificate.
    pub fn trivial(stage: Stage, input_sha256: String, output_sha256: String) -> Self {
        Self {
            format_version: CERTIFICATE_FORMAT_VERSION,
            stage,
            input_sha256,
            output_sha256,
            body: serde_json::Value::Object(serde_json::Map::new()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{CertificateEnvelope, Stage};

    #[test]
    fn stage_names_are_kebab_case() {
        let cert = CertificateEnvelope::trivial(Stage::SierraToCasm, "a".into(), "b".into());
        let json = serde_json::to_string(&cert).unwrap();
        assert!(json.contains("\"stage\":\"sierra-to-casm\""));
    }
}
