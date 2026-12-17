//! Edits a recipe applies to a genuine triple.
//!
//! Edits are deliberately few and dumb: replace one bytecode word, replace one hint, remove one
//! instruction, set one certificate field, or present the certificate with another case's
//! programs. The operators in
//! [`super::operators`] decide *where* to edit; this module only replays.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context, Result, anyhow, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::Triple;
use super::view;

/// One edit.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum Edit {
    /// Replace the bytecode word at `pc` (an instruction word or an immediate).
    SetWord {
        /// Bytecode offset.
        pc: usize,
        /// Expected current value (signed decimal, as in the artifact).
        from: String,
        /// New value.
        to: String,
    },
    /// Replace the text of hint `index` of the instruction at `pc`.
    SetHint {
        /// Offset of the instruction.
        pc: usize,
        /// Which of its hints.
        index: usize,
        /// Expected current text.
        from: String,
        /// New text.
        to: String,
    },
    /// Remove the instruction at `pc`, re-aim every relative jump and call across the gap, and
    /// shift every pc in the certificate, so that the certificate stays consistent with the
    /// shortened program.
    RemoveInstruction {
        /// Offset of the instruction.
        pc: usize,
        /// Its size in words.
        size: usize,
    },
    /// Replace the certificate value at a JSON pointer.
    SetCert {
        /// RFC 6901 pointer.
        pointer: String,
        /// Expected current value.
        from: Value,
        /// New value.
        to: Value,
    },
    /// Insert whole instructions before the instruction at `pc` (or at the end of the code when
    /// `pc` is the code size): their words and texts (hints none). Every relative jump and call
    /// across the insertion is re-aimed and every certificate pc at or after `pc` is shifted, so
    /// the certificate stays consistent with the longer program except for the inserted code.
    InsertCode {
        /// Where.
        pc: usize,
        /// The inserted words (signed decimal, as in the artifact).
        words: Vec<String>,
        /// One rendering per inserted instruction, with its size: `(size, text)`.
        instructions: Vec<(usize, String)>,
    },
    /// Keep the certificate; take the Sierra and CASM of another corpus case.
    SwapPrograms {
        /// The other case.
        with: String,
    },
}

/// Applies `edits` in order. `corpus` resolves the cases named by [`Edit::SwapPrograms`].
pub fn apply(triple: &mut Triple, edits: &[Edit], corpus: &Path) -> Result<()> {
    for edit in edits {
        match edit {
            Edit::SetWord { pc, from, to } => set_word(triple, *pc, from, to)?,
            Edit::SetHint { pc, index, from, to } => {
                let hint = triple
                    .casm
                    .instructions
                    .iter_mut()
                    .find(|i| i.pc == *pc)
                    .and_then(|i| i.hints.get_mut(*index))
                    .ok_or_else(|| anyhow!("no hint {index} at pc {pc}"))?;
                ensure!(hint == from, "hint {index} at pc {pc} is {hint}, expected {from}");
                to.clone_into(hint);
            }
            Edit::RemoveInstruction { pc, size } => remove_instruction(triple, *pc, *size)?,
            Edit::InsertCode { pc, words, instructions } => {
                insert_code(triple, *pc, words, instructions)?;
            }
            Edit::SetCert { pointer, from, to } => {
                let slot = triple
                    .cert
                    .pointer_mut(pointer)
                    .ok_or_else(|| anyhow!("certificate has no {pointer}"))?;
                ensure!(slot == from, "certificate {pointer} is {slot}, expected {from}");
                *slot = to.clone();
            }
            Edit::SwapPrograms { with } => {
                let (sierra, casm) = Triple::programs(&corpus.join(with))
                    .with_context(|| format!("loading case {with}"))?;
                triple.sierra = sierra;
                triple.casm = casm;
            }
        }
    }
    Ok(())
}

fn set_word(triple: &mut Triple, pc: usize, from: &str, to: &str) -> Result<()> {
    let word = triple.casm.bytecode.get_mut(pc).ok_or_else(|| anyhow!("no word at pc {pc}"))?;
    ensure!(word == from, "word at pc {pc} is {word}, expected {from}");
    to.clone_into(word);
    // Keep the human-readable rendering honest: it no longer describes the bytes.
    if let Some(placed) = triple
        .casm
        .instructions
        .iter_mut()
        .rev()
        .find(|p| p.pc <= pc && pc < p.pc + p.size && !p.text.starts_with("(forged)"))
    {
        placed.text = format!("(forged) was: {}", placed.text);
    }
    Ok(())
}

fn remove_instruction(triple: &mut Triple, pc: usize, size: usize) -> Result<()> {
    let placed = view::decode(&triple.casm)?;
    let index = placed
        .iter()
        .position(|p| p.pc == pc)
        .ok_or_else(|| anyhow!("no instruction starts at pc {pc}"))?;
    ensure!(
        placed[index].size() == size,
        "instruction at pc {pc} has size {}",
        placed[index].size()
    );
    let map = |x: usize| {
        if x < pc {
            x
        } else if x >= pc + size {
            x - size
        } else {
            pc
        }
    };

    // New immediates for relative control flow that crosses the gap.
    let mut immediates = BTreeMap::new();
    for p in placed.iter().filter(|p| p.pc != pc) {
        if let Some(target) = p.relative_target() {
            let offset = i128::try_from(map(target))? - i128::try_from(map(p.pc))?;
            if Some(offset) != p.immediate {
                immediates.insert(p.pc + 1, offset.to_string());
            }
        }
    }
    let mut bytecode = Vec::with_capacity(triple.casm.bytecode.len() - size);
    for (i, word) in triple.casm.bytecode.iter().enumerate() {
        if (pc..pc + size).contains(&i) {
            continue;
        }
        bytecode.push(immediates.get(&i).cloned().unwrap_or_else(|| word.clone()));
    }
    triple.casm.bytecode = bytecode;
    triple.casm.instructions.remove(index);
    for p in &mut triple.casm.instructions {
        p.pc = map(p.pc);
    }

    shift_pcs(&mut triple.cert, pc, size, &map)
}

fn insert_code(
    triple: &mut Triple,
    pc: usize,
    words: &[String],
    instructions: &[(usize, String)],
) -> Result<()> {
    let n = words.len();
    ensure!(n > 0, "nothing to insert");
    ensure!(
        instructions.iter().map(|(size, _)| size).sum::<usize>() == n,
        "inserted instruction sizes do not cover the inserted words"
    );
    let placed = view::decode(&triple.casm)?;
    let code_end = placed.last().map_or(0, |p| p.pc + p.size());
    let index = if pc == code_end {
        placed.len()
    } else {
        placed.iter().position(|p| p.pc == pc).ok_or_else(|| anyhow!("no instruction at {pc}"))?
    };
    let map = |x: usize| if x < pc { x } else { x + n };
    let mut immediates = BTreeMap::new();
    for p in &placed {
        if let Some(target) = p.relative_target() {
            let offset = i128::try_from(map(target))? - i128::try_from(map(p.pc))?;
            if Some(offset) != p.immediate {
                immediates.insert(p.pc + 1, offset.to_string());
            }
        }
    }
    let mut bytecode = Vec::with_capacity(triple.casm.bytecode.len() + n);
    for (i, word) in triple.casm.bytecode.iter().enumerate() {
        if i == pc {
            bytecode.extend(words.iter().cloned());
        }
        bytecode.push(immediates.get(&i).cloned().unwrap_or_else(|| word.clone()));
    }
    if pc >= triple.casm.bytecode.len() {
        bytecode.extend(words.iter().cloned());
    }
    triple.casm.bytecode = bytecode;
    for p in &mut triple.casm.instructions {
        p.pc = map(p.pc);
    }
    let mut at = pc;
    let inserted: Vec<_> = instructions
        .iter()
        .map(|(size, text)| {
            let p = hc_oracle::casm::PlacedInstruction {
                pc: at,
                size: *size,
                text: text.clone(),
                hints: Vec::new(),
            };
            at += size;
            p
        })
        .collect();
    triple.casm.instructions.splice(index..index, inserted);

    let code_size = triple.cert["code_size"].as_u64().ok_or_else(|| anyhow!("no code_size"))?;
    triple.cert["code_size"] = Value::from(to_usize(code_size) + n);
    let Some(statements) = triple.cert["statements"].as_array_mut() else { bail!("no statements") };
    for statement in statements {
        let shift = |v: &mut Value| -> Result<()> {
            let x = v.as_u64().ok_or_else(|| anyhow!("pc field is not a number: {v}"))?;
            *v = Value::from(map(usize::try_from(x)?));
            Ok(())
        };
        shift(&mut statement["pc"])?;
        for hint in statement["hints"].as_array_mut().into_iter().flatten() {
            shift(&mut hint["pc"])?;
        }
    }
    Ok(())
}

/// Moves every pc of a v1 certificate across the removed instruction: statement starts, hint
/// addresses (a hint on the removed instruction goes with it) and the code size.
fn shift_pcs(cert: &mut Value, pc: usize, size: usize, map: &dyn Fn(usize) -> usize) -> Result<()> {
    let remap = |v: &mut Value| -> Result<()> {
        let x = v.as_u64().ok_or_else(|| anyhow!("pc field is not a number: {v}"))?;
        *v = Value::from(map(usize::try_from(x)?));
        Ok(())
    };
    let code_size = cert["code_size"].as_u64().ok_or_else(|| anyhow!("no code_size"))?;
    cert["code_size"] = Value::from(to_usize(code_size).saturating_sub(size));
    let Some(statements) = cert["statements"].as_array_mut() else { bail!("no statements") };
    for statement in statements {
        remap(&mut statement["pc"])?;
        if let Some(hints) = statement["hints"].as_array_mut() {
            hints.retain(|h| {
                h["pc"].as_u64().is_none_or(|p| !(pc..pc + size).contains(&to_usize(p)))
            });
            for hint in hints {
                remap(&mut hint["pc"])?;
            }
        }
    }
    Ok(())
}

fn to_usize(x: u64) -> usize {
    usize::try_from(x).unwrap_or(usize::MAX)
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::Edit;

    #[test]
    fn edits_round_trip_through_json() {
        let edits = vec![
            Edit::SetWord { pc: 3, from: "1".into(), to: "2".into() },
            Edit::SetHint { pc: 1, index: 0, from: "a".into(), to: "b".into() },
            Edit::RemoveInstruction { pc: 7, size: 2 },
            Edit::InsertCode {
                pc: 0,
                words: vec!["1".into()],
                instructions: vec![(1, "ret".into())],
            },
            Edit::SetCert { pointer: "/a".into(), from: json!(1), to: json!(0) },
            Edit::SwapPrograms { with: "loop_sum".into() },
        ];
        let text = serde_json::to_string(&edits).unwrap();
        assert!(text.contains(r#""op":"remove-instruction""#));
        assert_eq!(serde_json::from_str::<Vec<Edit>>(&text).unwrap(), edits);
    }
}
