//! Structured output for the optimizer. Operand and hint shapes follow
//! bench/o2/runner/src/main.rs. The assembler's signed immediates must
//! remain signed, even if their reductions would be equal as field elements.

use hc_casm::{Body, CasmInstr, CellRef, DerefOrImm, Hint, Operation, Register, ResOperand};
use hc_sierra::{SierraProgram, TypeId};
use num_bigint::{BigInt, Sign};
use serde_json::{Value, json};

use crate::CompiledProgram;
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

/// Emit the original, unoptimized program as an o2-casm/v0 document. Refuse
/// a data tail or unsupported opcode instead of losing information.
pub fn o2_document(p: &SierraProgram, c: &CompiledProgram, gas: bool) -> Result<Value, String> {
    let mut pc = 0;
    let mut code = Vec::with_capacity(c.instructions.len());
    for ins in &c.instructions {
        code.push(placed(pc, ins)?);
        pc += ins.size();
    }
    if pc != c.bytecode.len() {
        return Err("o2-casm/v0 cannot represent constant segments".into());
    }
    let reg = Registry::new(p).map_err(|e| format!("{e}"))?;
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
    Ok(json!({"format": "o2-casm/v0", "producer": "hc 0.0.0", "gas": gas,
              "code_size": pc, "functions": functions, "statements": starts, "instructions": code}))
}
