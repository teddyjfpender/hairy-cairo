// Census: the same loop with u32 counter and accumulator (checked arithmetic).
#[inline(never)]
fn sum(n: u32) -> u32 {
    let mut acc: u32 = 0;
    let mut i: u32 = 0;
    while i != n {
        acc = acc + i;
        i = i + 1;
    }
    acc
}

fn main() -> u32 {
    sum(1000)
}
