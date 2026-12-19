//! Ordinary boxed constants follow the instructions and precede the runner footer.
//! Segment returns are part of the data suffix, outside all instruction PCs.
use super::{Instruction, InstructionBody, RetInstruction, RunnableBuilder};
use anyhow::{Context, Result, bail, ensure};
use cairo_lang_casm::operand::{
    CellRef, DerefOrImmediate::Immediate, Operation, Register, ResOperand,
};
use num_bigint::BigInt;
use serde_json::Value;
use std::collections::BTreeSet;

/// Take the actual upstream assembly, including each segment's leading ret.
pub(super) fn lowered(builder: &RunnableBuilder, gas: bool) -> Result<Vec<BigInt>> {
    let code = builder.casm_program();
    let info = &code.consts_info;
    ensure!(
        info.circuit_segments.is_empty(),
        "unsupported circuit constant segments"
    );
    if info.segments.is_empty() {
        return Ok(vec![]);
    }
    ensure!(gas, "unsupported unmetered constant segments");
    let start: usize = code.instructions.iter().map(|i| i.body.op_size()).sum();
    let mut assembly = code.assemble();
    ensure!(
        assembly.bytecode.len() == start + info.total_segments_size,
        "incorrect segment size"
    );
    Ok(assembly.bytecode.split_off(start))
}

/// Running a supplied IR also requires exact agreement with a fresh lowering
/// of the separately supplied Sierra, including any unreferenced segments.
pub(super) fn checked(
    doc: &Value,
    code: &[Instruction],
    builder: &RunnableBuilder,
    gas: bool,
) -> Result<Vec<BigInt>> {
    let expected = lowered(builder, gas)?;
    let info = &builder.casm_program().consts_info;
    let mut members = BTreeSet::new();
    for segment in info.segments.values() {
        for (_, offset) in segment.const_offset.iter_sorted_by_key(|(ty, _)| ty.id) {
            members.insert((segment.segment_offset, offset + 1));
        }
    }
    let tail = read(doc, code, Some(&members))?;
    ensure!(tail == expected, "missing or changed constant segment");
    Ok(tail)
}

/// The artifact command has no Sierra input. Check representability and
/// boundaries here. Only a Sierra-based replay can bind every data cell.
pub(super) fn parse(doc: &Value, code: &[Instruction]) -> Result<Vec<BigInt>> {
    read(doc, code, None)
}

fn read(
    doc: &Value,
    code: &[Instruction],
    members: Option<&BTreeSet<(usize, usize)>>,
) -> Result<Vec<BigInt>> {
    let words = match doc.get("constant_words") {
        None if doc["gas"] != true => return Ok(vec![]),
        None => &[][..],
        Some(raw) => {
            let words = raw.as_array().context("invalid constant_words")?;
            ensure!(
                doc["format"] == "o2-casm/v0" && doc["gas"] == true && !words.is_empty(),
                "expected nonempty metered constant_words"
            );
            words.as_slice()
        }
    };
    let mut tail = Vec::with_capacity(words.len());
    for word in words {
        let text = word
            .as_str()
            .context("expected a signed decimal constant")?;
        let n = text.parse::<BigInt>()?;
        ensure!(n.to_string() == text, "noncanonical constant");
        tail.push(n);
    }
    let ret = Instruction::new(InstructionBody::Ret(RetInstruction {}), false)
        .assemble()
        .encode();
    ensure!(
        tail.is_empty() || tail.starts_with(&ret),
        "missing segment return"
    );
    let mut starts = BTreeSet::new();
    let mut end = 0;
    for (i, ins) in code.iter().enumerate() {
        ensure!(doc["instructions"][i]["pc"] == end, "noncontiguous code");
        starts.insert(end);
        end += ins.body.op_size();
    }
    ensure!(doc["code_size"] == end, "incorrect code size");
    let boundary = |v: &Value| {
        v.as_u64()
            .and_then(|pc| usize::try_from(pc).ok())
            .is_some_and(|pc| starts.contains(&pc))
    };
    for f in doc["functions"].as_array().context("missing functions")? {
        ensure!(boundary(&f["entry"]), "invalid entry");
    }
    if let Some(stmts) = doc.get("statements") {
        for pc in stmts.as_array().context("invalid statements")? {
            ensure!(boundary(pc) || *pc == end, "invalid statement");
        }
    }

    let footer = end + tail.len();
    for (index, (&pc, ins)) in starts.iter().zip(code).enumerate() {
        let (offset, call) = match &ins.body {
            InstructionBody::Call(i) if i.relative => (&i.target, true),
            InstructionBody::Call(_) if !tail.is_empty() => bail!("expected direct relative call"),
            InstructionBody::Jump(i) if i.relative => (&i.target, false),
            InstructionBody::Jnz(i) => (&i.jump_offset, false),
            _ => continue,
        };
        let Immediate(k) = offset else {
            ensure!(!call || tail.is_empty(), "expected direct relative call");
            continue;
        };
        let dst =
            usize::try_from(BigInt::from(pc) + &k.value).context("relative target out of range")?;
        if starts.contains(&dst) {
            continue;
        }
        ensure!(
            call && ins.hints.is_empty() && !ins.inc_ap,
            "invalid target at pc {pc}"
        );
        if dst == footer {
            continue;
        }
        ensure!(
            (end..footer).contains(&dst) && tail[dst - end..].starts_with(&ret),
            "invalid segment return at pc {pc}"
        );
        let next = code.get(index + 1).context("missing segment pointer")?;
        let ptr = pointer(next, pc + ins.body.op_size()).context("invalid segment pointer")?;
        // A zero-sized box may point one word beyond the segment.
        ensure!(dst < ptr && ptr <= footer, "segment pointer out of range");
        if let Some(known) = members {
            ensure!(
                known.contains(&(dst - end, ptr - dst)),
                "unknown segment or member"
            );
        }
    }
    Ok(tail)
}

// A segment call saves the return PC. The following assertion converts it
// to a data pointer with a constant displacement.
fn pointer(ins: &Instruction, return_pc: usize) -> Option<usize> {
    let InstructionBody::AssertEq(eq) = &ins.body else {
        return None;
    };
    let ResOperand::BinOp(sum) = &eq.b else {
        return None;
    };
    let Immediate(k) = &sum.b else { return None };
    let ap = |offset| CellRef {
        register: Register::AP,
        offset,
    };
    (ins.inc_ap
        && ins.hints.is_empty()
        && eq.a == ap(0)
        && sum.a == ap(-1)
        && sum.op == Operation::Add)
        .then_some(())?;
    usize::try_from(BigInt::from(return_pc) + &k.value).ok()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{assemble_artifact, casm_document, instruction_from_json, metadata};
    use cairo_lang_sierra::ProgramParser;
    use serde_json::json;

    // The call uses the second segment. The first has two interleaved members
    // and contains an ordinary data cell that happens to encode a return.
    fn example() -> Result<(RunnableBuilder, Value)> {
        let program = ProgramParser::new().parse("
            type F = felt252 [storable: true, drop: true, dup: true, zero_sized: false];
            type B = Box<F> [storable: true, drop: true, dup: true, zero_sized: false];
            type N = Const<F, -17> [storable: false, drop: false, dup: false, zero_sized: false];
            type Z = Const<F, 0> [storable: false, drop: false, dup: false, zero_sized: false];
            type P = Const<F, 2345108766317314046> [storable: false, drop: false, dup: false, zero_sized: false];
            libfunc first = const_as_box<N, 0>;
            libfunc second = const_as_box<Z, 1>;
            libfunc third = const_as_box<P, 0>;
            second() -> (x);
            return(x);
            main@0() -> (B);").map_err(|e| anyhow::anyhow!("{e}"))?;
        let builder = RunnableBuilder::new(program, metadata(true))?;
        let doc = casm_document(&builder, true)?;
        Ok((builder, doc))
    }

    fn replay(builder: &RunnableBuilder, doc: &Value) -> Result<Vec<BigInt>> {
        let code = doc["instructions"]
            .as_array()
            .context("instructions")?
            .iter()
            .map(instruction_from_json)
            .collect::<Result<Vec<_>>>()?;
        checked(doc, &code, builder, true)
    }

    #[test]
    fn signed_constants_round_trip_without_growing_the_listing() -> Result<()> {
        let (builder, doc) = example()?;
        let ret = "2345108766317314046";
        assert_eq!(doc["constant_words"], json!([ret, "-17", ret, ret, "0"]));
        assert_eq!(doc["code_size"], 5);
        let artifact = assemble_artifact(&doc)?;
        let words = builder.casm_program().assemble().bytecode;
        assert_eq!(
            artifact["bytecode"],
            json!(words.iter().map(ToString::to_string).collect::<Vec<_>>())
        );
        assert_eq!(artifact["instructions"].as_array().map(Vec::len), Some(3));
        assert_eq!(replay(&builder, &doc)?, words[5..]);
        assert!(casm_document(&builder, false).is_err());
        Ok(())
    }

    #[test]
    fn reject_noncanonical_words_modes_and_external_targets() -> Result<()> {
        let (_, doc) = example()?;
        for (path, value) in [
            ("/constant_words", json!(null)),
            ("/constant_words", json!([])),
            ("/constant_words/0", json!("0")),
            ("/constant_words/3", json!("0")),
            ("/constant_words/1", json!(-17)),
            ("/gas", json!(false)),
            ("/code_size", json!(10)),
            ("/functions/0/entry", json!(5)),
            ("/statements/0", json!(8)),
            ("/instructions/0/inc_ap", json!(true)),
            ("/instructions/2/body", json!({"Ret":{}, "QM31AssertEq":{}})),
            ("/instructions/2/body", json!({"Blake2sCompress":{}})),
            (
                "/instructions/0/body",
                json!({"Jump":{"relative":true,"target":{"Immediate":"0x8"}}}),
            ),
            ("/instructions/1/inc_ap", json!(false)),
            (
                "/instructions/1/body/AssertEq/b/BinOp/b/Immediate",
                json!("0x9"),
            ),
        ] {
            let mut bad = doc.clone();
            *bad.pointer_mut(path).context("missing mutation target")? = value;
            assert!(assemble_artifact(&bad).is_err(), "accepted {path}");
        }
        for bad_word in ["-0", "+1", "00", "0x17", " 1"] {
            let mut bad = doc.clone();
            bad["constant_words"][1] = json!(bad_word);
            assert!(assemble_artifact(&bad).is_err(), "accepted {bad_word}");
        }
        for target in ["0x1", "0x6", "0x9", "0xb"] {
            let mut bad = doc.clone();
            bad["instructions"][0]["body"]["Call"]["target"]["Immediate"] = json!(target);
            assert!(assemble_artifact(&bad).is_err(), "accepted target {target}");
        }
        Ok(())
    }

    #[test]
    fn fresh_lowering_binds_unused_data_and_real_segment_boundaries() -> Result<()> {
        let (builder, doc) = example()?;
        let mut changed = doc.clone();
        changed["constant_words"][1] = json!("-18");
        assert!(assemble_artifact(&changed).is_ok());
        assert!(replay(&builder, &changed).is_err());
        let mut fake = doc.clone();
        fake["instructions"][0]["body"]["Call"]["target"]["Immediate"] = json!("0x7");
        fake["instructions"][0]["text"] = json!("call rel 7");
        assert!(assemble_artifact(&fake).is_ok());
        assert!(replay(&builder, &fake).is_err());
        let mut missing = doc;
        missing
            .as_object_mut()
            .context("IR object")?
            .remove("constant_words");
        assert!(assemble_artifact(&missing).is_err());
        assert!(replay(&builder, &missing).is_err());
        Ok(())
    }
}
