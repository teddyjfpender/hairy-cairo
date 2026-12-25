//! The code of one operation, path by path, with every cell that the code does not fix left
//! unknown. This gives the exact cost of each path. It also gives the constraints that a
//! dishonest prover has to meet.

use std::collections::BTreeMap;
use std::sync::LazyLock;

use hc_casm::{Body, CasmInstr, CellRef, DerefOrImm, Operation, Register, ResOperand};
use hc_compile::expression::{CellExpr, CellOperator};
use hc_compile::registry::prime;
use num_bigint::BigInt;
use num_traits::{Euclid, One, Zero};

/// The field's prime.
pub(super) static P: LazyLock<BigInt> = LazyLock::new(prime);

pub(super) fn reduce(n: &BigInt) -> BigInt {
    n.rem_euclid(&P)
}

fn inverse(n: &BigInt) -> BigInt {
    n.modpow(&(&*P - 2), &P)
}

/// A constant plus multiples of unknowns, in the field.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Linear {
    pub(super) constant: BigInt,
    pub(super) terms: BTreeMap<usize, BigInt>,
}

impl Linear {
    pub(super) fn known(n: &BigInt) -> Self {
        Self { constant: reduce(n), terms: BTreeMap::new() }
    }

    pub(super) fn unknown(u: usize) -> Self {
        Self { constant: BigInt::zero(), terms: BTreeMap::from([(u, BigInt::one())]) }
    }

    pub(super) fn is_known(&self) -> bool {
        self.terms.is_empty()
    }

    /// `self + factor * other`.
    pub(super) fn plus(&self, other: &Self, factor: &BigInt) -> Self {
        let mut out = self.clone();
        out.constant = reduce(&(out.constant + factor * &other.constant));
        for (u, n) in &other.terms {
            let sum = reduce(&(out.terms.remove(u).unwrap_or_default() + factor * n));
            if !sum.is_zero() {
                out.terms.insert(*u, sum);
            }
        }
        out
    }

    pub(super) fn minus(&self, other: &Self) -> Self {
        self.plus(other, &-BigInt::one())
    }

    fn scaled(&self, factor: &BigInt) -> Self {
        Self::known(&BigInt::zero()).plus(self, factor)
    }

    /// Puts an expression in place of an unknown.
    pub(super) fn replace(&mut self, u: usize, by: &Self) {
        if let Some(n) = self.terms.remove(&u) {
            *self = self.plus(by, &n);
        }
    }

    /// The unknown that makes this zero, and its value.
    pub(super) fn solve(&self) -> Option<(usize, Self)> {
        let u = *self.terms.last_key_value()?.0;
        Some((u, self.isolate(u)))
    }

    /// The value of `u` that makes this zero.
    pub(super) fn isolate(&self, u: usize) -> Self {
        let mut rest = self.clone();
        match rest.terms.remove(&u) {
            Some(n) => rest.scaled(&-inverse(&n)),
            None => rest,
        }
    }

    /// The value of unknown `u` for which this is `value`, if it has no other unknowns.
    pub(super) fn preimage(&self, value: &BigInt) -> Option<BigInt> {
        let (_, n) = self.terms.first_key_value()?;
        (self.terms.len() == 1).then(|| reduce(&((value - &self.constant) * inverse(n))))
    }
}

/// Where a cell lies: the frame, or the segment of a builtin, numbered as the arguments are.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Segment {
    Frame,
    Builtin(usize),
}

pub(super) type At = (Segment, i64);

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Value {
    Felt(Linear),
    Pointer(usize, i64),
}

/// The run of one path. Constraints are on the unknowns.
#[derive(Debug, Clone)]
pub(super) struct Path {
    pub(super) branch: usize,
    pub(super) steps: usize,
    pub(super) ap: i64,
    pub(super) cells: BTreeMap<At, Value>,
    pub(super) unknowns: usize,
    pub(super) equations: Vec<Linear>,
    /// `a * b = c`.
    pub(super) products: Vec<[Linear; 3]>,
    pub(super) nonzero: Vec<Linear>,
    /// Values below a power of two.
    pub(super) ranges: Vec<(Linear, u32)>,
    /// The word of the instruction behind each of these.
    pub(super) checked: Vec<usize>,
    /// The cells of the branch's outputs.
    pub(super) outputs: Vec<Vec<Value>>,
    /// Frame cells that instructions use, with the word of the first.
    pub(super) touched: BTreeMap<i64, usize>,
    pc: usize,
    /// The instruction that runs.
    here: usize,
    /// It ended at an assertion that nothing can meet.
    stuck: bool,
}

impl Path {
    /// Cells between the old and the new `ap` that no instruction uses.
    pub(super) fn holes(&self) -> usize {
        (0..self.ap).filter(|i| !self.touched.contains_key(i)).count()
    }

    /// Cells written in a builtin's segment.
    pub(super) fn written(&self, builtin: usize) -> usize {
        self.cells.keys().filter(|(s, _)| *s == Segment::Builtin(builtin)).count()
    }

    fn fresh(&mut self) -> Linear {
        self.unknowns += 1;
        Linear::unknown(self.unknowns - 1)
    }
}

/// The code of an operation and what surrounds it.
pub(super) struct Code<'a> {
    pub(super) instructions: BTreeMap<usize, &'a CasmInstr>,
    /// The word at which each branch starts.
    pub(super) exits: Vec<usize>,
    /// The outputs of each branch, relative to `ap` there.
    pub(super) outputs: Vec<&'a [Vec<CellExpr>]>,
    /// The name of each builtin argument.
    pub(super) builtins: Vec<String>,
}

type Explored<T> = Result<T, String>;

/// `None` when the constraints contradict each other.
type Checked<T> = Explored<Option<T>>;

impl Code<'_> {
    /// Every path that leaves the code, for arguments that end just below the return address.
    pub(super) fn paths(&self, arguments: &[Option<Value>]) -> Explored<Vec<Path>> {
        let mut out = self.ways(arguments)?;
        out.retain(|p| !p.stuck);
        Ok(out)
    }

    /// Every path, also those that end at an assertion that nothing can meet.
    pub(super) fn ways(&self, arguments: &[Option<Value>]) -> Explored<Vec<Path>> {
        let mut start = Path {
            branch: 0,
            steps: 0,
            ap: 0,
            cells: BTreeMap::new(),
            unknowns: 0,
            equations: vec![],
            products: vec![],
            nonzero: vec![],
            ranges: vec![],
            checked: vec![],
            outputs: vec![],
            touched: BTreeMap::new(),
            pc: 0,
            here: 0,
            stuck: false,
        };
        let first = -2 - i64::try_from(arguments.len()).map_err(|e| e.to_string())?;
        for (at, value) in (first..).zip(arguments) {
            let value = value.clone().unwrap_or_else(|| Value::Felt(start.fresh()));
            start.cells.insert((Segment::Frame, at), value);
        }
        let mut open = vec![start];
        let mut out = Vec::new();
        while let Some(mut path) = open.pop() {
            loop {
                if path.stuck {
                    out.push(path);
                    break;
                }
                if let Some(branch) = self.exits.iter().position(|pc| *pc == path.pc) {
                    path.branch = branch;
                    if self.finish(&mut path)?.is_some() {
                        out.push(path);
                    }
                    break;
                }
                if out.len() + open.len() > 4096 || path.steps > 4096 {
                    return Err("the code has a loop or too many paths".into());
                }
                let (next, other) = self.step(path)?;
                path = next;
                open.extend(other);
            }
        }
        out.sort_by_key(|p| (p.branch, p.steps));
        Ok(out)
    }

    fn at(path: &Path, c: CellRef) -> At {
        let base = if c.register == Register::Ap { path.ap } else { 0 };
        (Segment::Frame, base + i64::from(c.offset))
    }

    /// Records a value and the check of the builtin behind the cell.
    fn write(&self, path: &mut Path, at: At, value: Value) -> Explored<()> {
        if let (Segment::Builtin(b), _) = at {
            let Value::Felt(v) = &value else {
                return Err("a pointer in a builtin's segment".into());
            };
            let bits = match self.builtins[b].as_str() {
                "RangeCheck" => Some(128),
                "RangeCheck96" => Some(96),
                _ => None,
            };
            if let Some(bits) = bits {
                path.ranges.push((v.clone(), bits));
                path.checked.push(path.here);
            }
        }
        path.cells.insert(at, value);
        Ok(())
    }

    fn read(&self, path: &mut Path, at: At) -> Explored<Value> {
        if let (Segment::Frame, i) = at {
            path.touched.entry(i).or_insert(path.here);
        }
        if let Some(v) = path.cells.get(&at) {
            return Ok(v.clone());
        }
        let value = Value::Felt(path.fresh());
        self.write(path, at, value.clone())?;
        Ok(value)
    }

    fn felt(&self, path: &mut Path, at: At) -> Explored<Linear> {
        match self.read(path, at)? {
            Value::Felt(v) => Ok(v),
            Value::Pointer(..) => Err("arithmetic on a pointer".into()),
        }
    }

    fn equate(path: &mut Path, a: &Value, b: &Value) -> Checked<()> {
        match (a, b) {
            (Value::Felt(a), Value::Felt(b)) => {
                let difference = a.minus(b);
                if difference.is_known() {
                    return Ok(difference.constant.is_zero().then_some(()));
                }
                path.equations.push(difference);
                Ok(Some(()))
            }
            (Value::Pointer(..), Value::Pointer(..)) => Ok((a == b).then_some(())),
            _ => Err("a pointer compared with a number".into()),
        }
    }

    fn double(&self, path: &mut Path, c: CellRef, k: i16) -> Explored<At> {
        match self.read(path, Self::at(path, c))? {
            Value::Pointer(b, offset) => Ok((Segment::Builtin(b), offset + i64::from(k))),
            Value::Felt(_) => Err("a read through a pointer that is not a builtin's".into()),
        }
    }

    fn operand(&self, path: &mut Path, d: &DerefOrImm) -> Explored<Value> {
        match d {
            DerefOrImm::Deref(c) => self.read(path, Self::at(path, *c)),
            DerefOrImm::Imm(n) => Ok(Value::Felt(Linear::known(n))),
        }
    }

    fn combine(path: &mut Path, op: Operation, a: Value, b: Value) -> Explored<Value> {
        Ok(match (op, a, b) {
            (Operation::Add, Value::Felt(a), Value::Felt(b)) => {
                Value::Felt(a.plus(&b, &BigInt::one()))
            }
            (Operation::Add, Value::Pointer(s, at), Value::Felt(n)) if n.is_known() => {
                let n = i64::try_from(&n.constant).map_err(|_| "a pointer out of range")?;
                Value::Pointer(s, at + n)
            }
            (Operation::Mul, Value::Felt(a), Value::Felt(b)) => {
                if a.is_known() {
                    Value::Felt(b.scaled(&a.constant))
                } else if b.is_known() {
                    Value::Felt(a.scaled(&b.constant))
                } else {
                    let c = path.fresh();
                    path.products.push([a, b, c.clone()]);
                    Value::Felt(c)
                }
            }
            _ => return Err("arithmetic on a pointer".into()),
        })
    }

    /// `[at] = res`.
    fn assert(&self, path: &mut Path, at: At, res: &ResOperand) -> Checked<()> {
        if let (Segment::Frame, i) = at {
            path.touched.entry(i).or_insert(path.here);
        }
        let source = match res {
            ResOperand::Deref(c) => Some(Self::at(path, *c)),
            ResOperand::DoubleDeref(c, k) => Some(self.double(path, *c, *k)?),
            _ => None,
        };
        let value = if let Some(source) = source {
            // Whichever cell is known gives the other its value.
            if let Some(known) = path.cells.get(&at).cloned()
                && !path.cells.contains_key(&source)
            {
                if let (Segment::Frame, i) = source {
                    path.touched.entry(i).or_insert(path.here);
                }
                self.write(path, source, known)?;
                return Ok(Some(()));
            }
            self.read(path, source)?
        } else {
            match res {
                ResOperand::Imm(n) => Value::Felt(Linear::known(n)),
                ResOperand::BinOp(op, a, b) => {
                    let a = self.read(path, Self::at(path, *a))?;
                    let b = self.operand(path, b)?;
                    Self::combine(path, *op, a, b)?
                }
                _ => return Err("unexpected operand".into()),
            }
        };
        match path.cells.get(&at).cloned() {
            Some(old) => Self::equate(path, &old, &value),
            None => self.write(path, at, value).map(Some),
        }
    }

    /// Runs one instruction. A jump on an unknown condition gives two paths.
    fn step(&self, mut path: Path) -> Explored<(Path, Option<Path>)> {
        let Some(instruction) = self.instructions.get(&path.pc) else {
            return Err(format!("the code leaves the operation at word {}", path.pc));
        };
        let here = path.pc;
        path.here = here;
        path.steps += 1;
        path.pc += instruction.size();
        let jump = |target: &DerefOrImm| match target {
            DerefOrImm::Imm(n) => i64::try_from(n)
                .ok()
                .and_then(|n| here.checked_add_signed(isize::try_from(n).ok()?))
                .ok_or_else(|| "a jump out of range".to_owned()),
            DerefOrImm::Deref(_) => Err("a computed jump".to_owned()),
        };
        let mut other = None;
        match &instruction.body {
            Body::AssertEq(dst, res) => {
                let at = Self::at(&path, *dst);
                path.stuck = self.assert(&mut path, at, res)?.is_none();
            }
            Body::AddAp(ResOperand::Imm(n)) => {
                path.ap += i64::try_from(n).map_err(|e| e.to_string())?;
            }
            Body::Jump { relative: true, target } => path.pc = jump(target)?,
            Body::Jnz { condition, target } => {
                let at = Self::at(&path, *condition);
                let condition = self.felt(&mut path, at)?;
                let target = jump(target)?;
                if condition.is_known() {
                    if !condition.constant.is_zero() {
                        path.pc = target;
                    }
                } else {
                    let mut taken = path.clone();
                    taken.pc = target;
                    taken.ap += i64::from(instruction.inc_ap);
                    taken.nonzero.push(condition.clone());
                    other = Some(taken);
                    path.equations.push(condition);
                }
            }
            _ => return Err("an instruction that this search does not model".into()),
        }
        path.ap += i64::from(instruction.inc_ap);
        Ok((path, other))
    }

    fn finish(&self, path: &mut Path) -> Checked<()> {
        for cells in self.outputs[path.branch] {
            let mut values = Vec::new();
            for cell in cells {
                values.push(match cell {
                    CellExpr::Deref(c) => self.read(path, Self::at(path, *c))?,
                    CellExpr::DoubleDeref(c, k) => {
                        let at = self.double(path, *c, *k)?;
                        self.read(path, at)?
                    }
                    CellExpr::Imm(n) => Value::Felt(Linear::known(n)),
                    CellExpr::BinOp(op, a, b) => {
                        let a = self.read(path, Self::at(path, *a))?;
                        let b = self.operand(path, b)?;
                        match (op, a, b) {
                            (CellOperator::Add, a, b) => Self::combine(path, Operation::Add, a, b)?,
                            (CellOperator::Mul, a, b) => Self::combine(path, Operation::Mul, a, b)?,
                            (CellOperator::Sub, Value::Felt(a), Value::Felt(b)) => {
                                Value::Felt(a.minus(&b))
                            }
                            (CellOperator::Div, Value::Felt(a), Value::Felt(b)) => {
                                let q = Value::Felt(path.fresh());
                                let back =
                                    Self::combine(path, Operation::Mul, q.clone(), Value::Felt(b))?;
                                if Self::equate(path, &back, &Value::Felt(a))?.is_none() {
                                    return Ok(None);
                                }
                                q
                            }
                            _ => return Err("arithmetic on a pointer".into()),
                        }
                    }
                });
            }
            path.outputs.push(values);
        }
        Ok(Some(()))
    }
}
