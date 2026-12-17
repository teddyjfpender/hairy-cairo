// Enums with payloads driving a small stack machine.
#[derive(Drop, Copy)]
enum Op {
    Push: u64,
    Add,
    Mul,
    Neg: bool,
}

#[inline(never)]
fn eval(ops: Span<Op>) -> u64 {
    let mut stack: Array<u64> = array![];
    let mut top: u64 = 0;
    for op in ops {
        match *op {
            Op::Push(v) => {
                stack.append(top);
                top = v;
            },
            Op::Add => { top += stack.pop_front().unwrap(); },
            Op::Mul => { top *= stack.pop_front().unwrap(); },
            Op::Neg(flag) => { if flag {
                top = 1000 - top;
            } },
        }
    }
    top
}

fn main() -> u64 {
    eval(array![Op::Push(3), Op::Push(4), Op::Add, Op::Push(5), Op::Mul, Op::Neg(true)].span())
}
