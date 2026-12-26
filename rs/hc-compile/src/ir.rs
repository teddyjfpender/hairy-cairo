//! Structured output for the optimizer. Operand and hint shapes follow
//! bench/o2/runner/src/main.rs. The assembler's signed immediates must
//! remain signed, even if their reductions would be equal as field elements.

use hc_casm::{Body, CasmInstr, CellRef, DerefOrImm, Hint, Operation, Register, ResOperand};
use hc_sierra::{SierraProgram, TypeId};
use num_bigint::{BigInt, Sign};
use serde_json::{Value, json};

use crate::CompiledProgram;
use crate::describe::{Code, Native};
use crate::registry::Registry;

mod assemble;
pub use assemble::assemble_o2;

fn cell(c: CellRef) -> Value {
    let register = match c.register {
        Register::Ap => "AP",
        Register::Fp => "FP",
    };
    json!({"register": register, "offset": c.offset})
}

fn hex(x: &BigInt) -> String {
    let sign = if x.sign() == Sign::Minus { "-" } else { "" };
    format!("{sign}0x{:x}", x.magnitude())
}

fn operand(arg: &DerefOrImm) -> Value {
    match arg {
        DerefOrImm::Deref(c) => json!({"Deref": cell(*c)}),
        DerefOrImm::Imm(x) => json!({"Immediate": hex(x)}),
    }
}

fn res(arg: &ResOperand) -> Value {
    match arg {
        ResOperand::Deref(c) => json!({"Deref": cell(*c)}),
        ResOperand::DoubleDeref(c, k) => json!({"DoubleDeref": [cell(*c), k]}),
        ResOperand::Imm(x) => json!({"Immediate": hex(x)}),
        ResOperand::BinOp(op, a, b) => {
            let op = match op {
                Operation::Add => "Add",
                Operation::Mul => "Mul",
            };
            json!({"BinOp": {"op": op, "a": cell(*a), "b": operand(b)}})
        }
    }
}

fn hint(h: &Hint) -> Value {
    let mut fields = serde_json::Map::new();
    for (key, arg) in &h.inputs {
        let x = match (*key, arg) {
            ("selector", ResOperand::Imm(n)) => json!(hex(n)),
            _ => res(arg),
        };
        fields.insert((*key).to_owned(), x);
    }
    for (key, c) in &h.outputs {
        fields.insert((*key).to_owned(), cell(*c));
    }
    json!({ (h.name): fields })
}

fn placed(pc: usize, i: &CasmInstr) -> Result<Value, String> {
    let body = match &i.body {
        Body::AddAp(x) => json!({"AddAp": res(x)}),
        Body::AssertEq(a, b) => json!({"AssertEq": {"a": cell(*a), "b": res(b)}}),
        Body::Call { relative, target } => {
            json!({"Call": {"target": operand(target), "relative": relative}})
        }
        Body::Jump { relative, target } => {
            json!({"Jump": {"target": operand(target), "relative": relative}})
        }
        Body::Jnz { condition, target } => {
            json!({"Jnz": {"condition": cell(*condition), "jump_offset": operand(target)}})
        }
        Body::Ret => json!({"Ret": {}}),
        Body::Qm31Eq(..) | Body::Blake { .. } => {
            return Err("o2-casm/v0 cannot represent opcode extensions".into());
        }
    };
    Ok(json!({"pc": pc, "text": i.to_string(), "inc_ap": i.inc_ap, "body": body,
              "hints": i.hints.iter().map(hint).collect::<Vec<_>>() }))
}

// Only ordinary const_as_box segments participate in this format. Recheck
// their boundaries and contents in declaration order against the compiled
// suffix. A segment may be extended after another segment was declared.
fn check_constants(p: &SierraProgram, reg: &Registry, mut tail: &[BigInt]) -> Result<(), String> {
    let mut segments: Vec<Vec<TypeId>> = Vec::new();
    for d in &p.libfuncs {
        match reg.libfunc(d.id).map(|lf| &lf.code) {
            Some(Code::Native(Native::ConstBox(seg, ty))) => {
                if *seg == segments.len() {
                    segments.push(Vec::new());
                }
                segments.get_mut(*seg).ok_or("invalid constant segment order")?.push(*ty);
            }
            Some(Code::Native(Native::CircuitDescriptor { .. })) => {
                return Err("o2-casm/v0 cannot represent circuit segments".into());
            }
            _ => {}
        }
    }
    let ret = CasmInstr::ret().words()?;
    for members in segments {
        tail = tail.strip_prefix(ret.as_slice()).ok_or("missing constant segment return")?;
        for ty in members {
            let cells = reg.const_values(ty)?;
            tail = tail.strip_prefix(cells.as_slice()).ok_or("incorrect constant segment data")?;
        }
    }
    if !tail.is_empty() {
        return Err("unexpected constant words".into());
    }
    Ok(())
}

/// Emit the original, unoptimized program as an o2-casm/v0 document.
/// Metered constant data, including segment returns, follows the code and
/// precedes the runtime footer. It does not contribute to `code_size`.
pub fn o2_document(p: &SierraProgram, c: &CompiledProgram, gas: bool) -> Result<Value, String> {
    let reg = Registry::new(p).map_err(|e| format!("{e}"))?;
    o2_document_in(p, &reg, c, gas)
}

/// The same for a program that was compiled with this registry.
pub fn o2_document_in(
    p: &SierraProgram,
    reg: &Registry,
    c: &CompiledProgram,
    gas: bool,
) -> Result<Value, String> {
    let mut pc = 0;
    let mut code = Vec::with_capacity(c.instructions.len());
    for ins in &c.instructions {
        code.push(placed(pc, ins)?);
        pc += ins.size();
    }
    let tail = c.bytecode.get(pc..).ok_or("bytecode shorter than instructions")?;
    if !gas && !tail.is_empty() {
        return Err("o2-casm/v0 cannot represent unmetered constant segments".into());
    }
    check_constants(p, reg, tail)?;
    let width = |tys: &[TypeId]| {
        tys.iter().try_fold(0usize, |total, &ty| {
            reg.type_size(ty)
                .and_then(|n| total.checked_add(n))
                .ok_or_else(|| format!("unknown or excessive size for {}", p.type_name(ty)))
        })
    };
    let starts: Vec<_> = c.statements.iter().map(|s| s.start).collect();
    let mut functions = Vec::with_capacity(p.functions.len());
    for f in &p.functions {
        let name = p.function_names.get(&f.id).cloned().unwrap_or_else(|| format!("F{}", f.id.0));
        let entry = starts.get(f.entry).ok_or_else(|| format!("no entry for {name}"))?;
        functions.push(json!({"name": name, "entry": entry, "entry_statement": f.entry,
                              "params": width(&f.param_types)?, "returns": width(&f.ret_types)?}));
    }
    let mut doc = json!({"format": "o2-casm/v0", "producer": "hc 0.0.0", "gas": gas,
                         "code_size": pc, "functions": functions, "statements": starts,
                         "instructions": code});
    if !tail.is_empty() {
        doc["constant_words"] = json!(tail.iter().map(ToString::to_string).collect::<Vec<_>>());
    }
    Ok(doc)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Segment zero is present even though only segment one is invoked.
    // This also exercises a signed constant and a noninitial segment call.
    const TWO_SEGMENTS: &str = "
        type F = felt252 [storable: true, drop: true, dup: true, zero_sized: false];
        type B = Box<F> [storable: true, drop: true, dup: true, zero_sized: false];
        type N = Const<F, -17> [storable: false, drop: false, dup: false, zero_sized: false];
        type Z = Const<F, 0> [storable: false, drop: false, dup: false, zero_sized: false];
        libfunc first = const_as_box<N, 0>;
        libfunc second = const_as_box<Z, 1>;
        second() -> (x);
        return(x);
        main@0() -> (B);";

    #[test]
    fn metered_constants_round_trip() -> Result<(), String> {
        let p = hc_sierra::parse_text(TWO_SEGMENTS)?;
        let mut c = crate::compile(&p).map_err(|e| e.to_string())?;
        let mut doc = o2_document(&p, &c, true)?;
        let ret = CasmInstr::ret().words()?[0].to_string();
        assert_eq!(doc["code_size"], 5);
        assert_eq!(doc["constant_words"], json!([ret, "-17", ret, "0"]));
        let expected = crate::certificate::casm_artifact(&c, "test")?;
        assert_eq!(assemble_o2(&doc, "test")?, expected);
        doc.as_object_mut().ok_or("missing object")?.remove("statements");
        assert_eq!(assemble_o2(&doc, "test")?, expected);
        // The bundle driver only falls back to the fully checked base program
        // for the explicit "cannot represent" class of IR errors.
        assert_eq!(
            o2_document(&p, &c, false),
            Err("o2-casm/v0 cannot represent unmetered constant segments".into())
        );
        c.bytecode.pop();
        assert!(o2_document(&p, &c, true).is_err());
        Ok(())
    }

    #[test]
    fn malformed_constants_or_external_targets_fail() -> Result<(), String> {
        let p = hc_sierra::parse_text(TWO_SEGMENTS)?;
        let c = crate::compile(&p).map_err(|e| e.to_string())?;
        let original = o2_document(&p, &c, true)?;
        for bad in [json!(null), json!([]), json!(["0"]), json!([0])] {
            let mut doc = original.clone();
            doc["constant_words"] = bad;
            assert!(assemble_o2(&doc, "test").is_err());
        }
        for bad in ["-0", "+1", "00", "0x17", " 1"] {
            let mut doc = original.clone();
            doc["constant_words"][1] = json!(bad);
            assert!(assemble_o2(&doc, "test").is_err());
        }
        let mut doc = original.clone();
        doc["gas"] = json!(false);
        assert!(assemble_o2(&doc, "test").is_err());
        // An immediate word, each segment's data, or beyond the runner footer.
        for target in [1, 6, 8, 10] {
            let mut bad = original.clone();
            let call = Body::Call { relative: true, target: DerefOrImm::Imm(target.into()) };
            bad["instructions"][0] = placed(0, &CasmInstr::new(call, false))?;
            assert!(assemble_o2(&bad, "test").is_err());
        }
        let jump = Body::Jump { relative: true, target: DerefOrImm::Imm(7.into()) };
        let mut bad = original;
        bad["instructions"][0] = placed(0, &CasmInstr::new(jump, false))?;
        assert!(assemble_o2(&bad, "test").is_err());
        Ok(())
    }
}
