use core::qm31::{QM31Trait, m31, m31_ops, qm31, qm31_const};

#[inline(never)]
fn polynomial(a: qm31, b: qm31) -> [m31; 4] {
    let [x, y, z, w] = a.unpack();
    let u = m31_ops::add(x, y);
    let v = m31_ops::sub(z, w);
    let s = m31_ops::mul(u, v);
    let t = m31_ops::div(s, 17);
    let c = QM31Trait::new(t, u, v, s);
    let d: qm31 = w.into();
    (((a + b) * c - d) / b).unpack()
}

fn main() -> [m31; 4] {
    polynomial(qm31_const::<1, 17, 3, 42>(), qm31_const::<5, 7, 11, 13>())
}
