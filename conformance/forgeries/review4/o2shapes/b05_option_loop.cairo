// n: 0,1,2,3,7,40
fn main(n: u32) -> (u32, u32) {
    let mut best: Option<u32> = Option::None;
    let mut cnt: u32 = 0;
    for i in 0..n {
        let v = (i * 37 + 11) % 101;
        match best {
            Option::Some(b) => { if v > b { best = Option::Some(v); cnt += 1; } },
            Option::None => { best = Option::Some(v); },
        }
    }
    (best.unwrap_or(999), cnt)
}
