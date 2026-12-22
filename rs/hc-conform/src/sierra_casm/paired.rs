//! Paired forgeries: a certificate edit together with the CASM edit that matches it, as a
//! cheating compiler would emit them (docs/spec/09 §9.3; M1 review findings 1–3 and 5).
//!
//! The certificate-only operators (`call-ap-change`, `resplit-params`, `resplit-call-results`)
//! leave the CASM as upstream compiled it, so a checker that rechecks downstream statements
//! rejects them even without the specific obligation. Here the Rust compiler (`hc-compile`) is run
//! with one deliberate [`Perturbation`] and compiles everything downstream consistently with it:
//! the forged certificate and the forged CASM agree with each other everywhere except at the
//! perturbed fact, which only the targeted obligation can catch. The recipe stores the difference
//! from the genuine triple as ordinary `set-word`, `set-hint` and `set-cert` edits, so replaying it
//! does not depend on `hc-compile`.
//!
//! Sites exist only for corpus programs `hc-compile` supports, only where the perturbed program
//! still compiles with the genuine program's layout (same instruction sizes), and only where the
//! CASM actually changes; elsewhere the operator yields none.
//!
//! Only the call ap change is generated. Re-splitting parameters or call results, tried the same
//! way in `hc-compile` during development and then removed, found no site in the corpus: every
//! parameter there is one cell, so a re-split body fails to compile, and every re-split call
//! result left the CASM unchanged (its consumers read the cells as one run). The hand-built `review/entry-unknown-size` and
//! `review/call-results-split` cases remain the paired forgeries of those classes.

use hc_compile::Perturbation;
use hc_oracle::casm::CasmArtifact;
use serde_json::Value;

use super::edits::Edit;
use super::operators::{Base, Candidate};

/// Words of `[ap + 0] = 57005, ap++; ret` (from `review/code-prefix/forged.casm.json`).
const PREFIX_WORDS: [&str; 3] = ["5189976364521848832", "57005", "2345108766317314046"];

/// F-INSTANCE: three uncertified words (`[ap + 0] = 57005, ap++; ret`) placed before statement 0,
/// with every jump, call and certificate pc shifted to match (review finding 5, generated).
pub fn code_prefix(_base: &Base<'_>) -> Vec<Candidate> {
    vec![Candidate {
        edits: vec![Edit::InsertCode {
            pc: 0,
            words: PREFIX_WORDS.iter().map(|w| (*w).to_owned()).collect(),
            instructions: vec![(2, "[ap + 0] = 57005, ap++".to_owned()), (1, "ret".to_owned())],
        }],
        description: "`[ap + 0] = 57005, ap++; ret` inserted at pc 0; every pc after it shifted \
                      by 3, so the certificate describes the rest of the program exactly"
            .to_owned(),
        statement: None,
    }]
}

/// F-AP: a `function_call` claims one more `ap` change than its callee, and the caller's code
/// after the call is compiled against the wrong `ap` (review finding 3, generated).
pub fn paired_call_ap_change(base: &Base<'_>) -> Vec<Candidate> {
    calls(base)
        .filter_map(|s| {
            paired(
                base,
                Perturbation::CallApChange { statement: s },
                Some(s),
                format!(
                    "statement {s} (function_call): ap change claimed one larger than the callee's, \
                     and the code after it compiled to match"
                ),
            )
        })
        .collect()
}

fn calls<'a>(base: &Base<'a>) -> impl Iterator<Item = usize> + use<'a> {
    base.triple.cert["statements"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
        .filter(|(_, st)| st["impl"] == "function_call")
        .map(|(s, _)| s)
}

/// Compiles the case with `perturbation` and expresses the result as edits of the genuine triple.
fn paired(
    base: &Base<'_>,
    perturbation: Perturbation,
    statement: Option<usize>,
    description: String,
) -> Option<Candidate> {
    let program = hc_sierra::parse_json(base.triple.sierra.as_bytes()).ok()?;
    // Only where the unperturbed Rust compilation is the genuine triple.
    let genuine = hc_compile::compile(&program).ok()?;
    let (casm, cert) = render(&program, &genuine)?;
    if casm.bytecode != base.triple.casm.bytecode || !same_cert(&cert, &base.triple.cert) {
        return None;
    }
    let forged = hc_compile::compile_perturbed(&program, perturbation).ok()?;
    let (casm, cert) = render(&program, &forged)?;
    let mut edits = casm_edits(&base.triple.casm, &casm)?;
    // A perturbation the downstream code never reads leaves the CASM genuine; that forgery is the
    // certificate-only operator's, so it is not repeated here.
    if edits.is_empty() {
        return None;
    }
    edits.extend(cert_edits(&base.triple.cert, &cert));
    Some(Candidate { edits, description, statement })
}

fn render(
    program: &hc_sierra::SierraProgram,
    compiled: &hc_compile::CompiledProgram,
) -> Option<(CasmArtifact, Value)> {
    let artifact = hc_compile::certificate::casm_artifact(compiled, "").ok()?;
    let casm: CasmArtifact = serde_json::from_value(artifact).ok()?;
    let target = hc_oracle::UPSTREAM_VERSION.parse().ok()?;
    // The genuine triple's claim set (registry claims on the 2.22.0 release).
    let claims = if super::registry_claims() {
        hc_compile::certificate::Claims::Registry
    } else {
        hc_compile::certificate::Claims::Baseline
    };
    let cert = hc_compile::certificate::v1_for(target, program, compiled, claims).ok()?;
    Some((casm, cert))
}

/// Certificate keys the edits compare (`inputs` names files and is not part of the claim).
fn keys(cert: &Value) -> impl Iterator<Item = (&String, &Value)> {
    cert.as_object().into_iter().flatten().filter(|(k, _)| k.as_str() != "inputs")
}

fn same_cert(ours: &Value, theirs: &Value) -> bool {
    keys(ours).all(|(k, v)| theirs.get(k) == Some(v))
}

/// Word and hint edits; `None` when the layouts differ (an instruction changed size).
fn casm_edits(genuine: &CasmArtifact, forged: &CasmArtifact) -> Option<Vec<Edit>> {
    if genuine.bytecode.len() != forged.bytecode.len()
        || genuine.instructions.len() != forged.instructions.len()
    {
        return None;
    }
    let mut edits = Vec::new();
    for (pc, (from, to)) in genuine.bytecode.iter().zip(&forged.bytecode).enumerate() {
        if from != to {
            edits.push(Edit::SetWord { pc, from: from.clone(), to: to.clone() });
        }
    }
    for (g, f) in genuine.instructions.iter().zip(&forged.instructions) {
        if g.pc != f.pc || g.size != f.size || g.hints.len() != f.hints.len() {
            return None;
        }
        for (index, (from, to)) in g.hints.iter().zip(&f.hints).enumerate() {
            if from != to {
                edits.push(Edit::SetHint { pc: g.pc, index, from: from.clone(), to: to.clone() });
            }
        }
    }
    Some(edits)
}

/// One `set-cert` per changed element of `functions` and `statements`, and per other changed key.
fn cert_edits(genuine: &Value, forged: &Value) -> Vec<Edit> {
    let mut edits = Vec::new();
    for (key, to) in keys(forged) {
        let from = &genuine[key];
        match (from.as_array(), to.as_array()) {
            (Some(a), Some(b)) if a.len() == b.len() => {
                for (i, (x, y)) in a.iter().zip(b).enumerate() {
                    if x != y {
                        edits.push(Edit::SetCert {
                            pointer: format!("/{key}/{i}"),
                            from: x.clone(),
                            to: y.clone(),
                        });
                    }
                }
            }
            _ if from != to => edits.push(Edit::SetCert {
                pointer: format!("/{key}"),
                from: from.clone(),
                to: to.clone(),
            }),
            _ => {}
        }
    }
    edits
}
