const SAME: bool = 7_u8 == 7_u8;
const DIFFERENT: bool = 7_u8 == 8_u8;

fn main() -> (bool, bool, bool, bool) {
    (SAME, DIFFERENT, 7_u8 == 7_u8, 7_u8 == 8_u8)
}
