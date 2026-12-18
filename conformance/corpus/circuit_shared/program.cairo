use core::circuit::{
    AddInputResultTrait, CircuitElement, CircuitInput, CircuitInputs, CircuitModulus,
    CircuitOutputsTrait, EvalCircuitTrait, circuit_sub, circuit_add, circuit_mul, u384, u96,
};

#[inline(never)]
fn eval(a: u384, b: u384) -> u384 {
    let in0 = CircuitElement::<CircuitInput<0>> {};
    let in1 = CircuitElement::<CircuitInput<1>> {};
    let diff = circuit_sub(in0, in1);
    let product = circuit_mul(diff, in0);
    let out = circuit_add(product, diff);
    let modulus = TryInto::<_, CircuitModulus>::try_into([7919, 0, 0, 0]).unwrap();
    let outputs = (out,).new_inputs().next(a).next(b).done().eval(modulus).unwrap();
    outputs.get_output(out)
}

fn main() -> u96 {
    let r = eval(
        u384 { limb0: 1234, limb1: 0, limb2: 0, limb3: 0 },
        u384 { limb0: 5678, limb1: 0, limb2: 0, limb3: 0 },
    );
    r.limb0
}
