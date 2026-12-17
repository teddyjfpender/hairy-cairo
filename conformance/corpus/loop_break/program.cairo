// loop with break values and nested loops.
#[inline(never)]
fn first_factor_pair(target: u32) -> u32 {
    let mut i: u32 = 2;
    loop {
        let mut j: u32 = i;
        let found = loop {
            if j > 50 {
                break false;
            }
            if i * j == target {
                break true;
            }
            j += 1;
        };
        if found {
            break i * 100 + target / i;
        }
        i += 1;
        if i > 50 {
            break 0;
        }
    }
}

fn main() -> u32 {
    first_factor_pair(391)
}
