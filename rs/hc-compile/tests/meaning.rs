//! The extra blocks of a workbench file: what stays for the backends, what the reference function
//! says, and its Lean form.

use std::collections::BTreeMap;

use hc_compile::describe::meaning::{Names, Number, read, split};
use hc_compile::describe::{Descriptions, TEXT};
use num_bigint::BigInt;

const FILE: &str = "\
extension sample
op half()
  in a: u8
code

for N in 8 ; 16
meaning half{N}
  like u{N}_eq
  given a != 3
  let h = a / 2
  # A comment.
  take @Odd if a % 2 == 1 => h, _
  take => h, 1
try half{N}()
done
for N in 1
fn after{N} = N
done
";

fn shipped() -> Descriptions {
    Descriptions::read(TEXT).expect("shipped descriptions")
}

fn input(a: i64) -> Names {
    BTreeMap::from([("a".to_owned(), Number::Int(BigInt::from(a)))])
}

#[test]
fn a_file_splits_without_moving_lines() {
    let (plain, extra) = split(FILE);
    let lines = |t: &str| t.lines().map(str::to_owned).collect::<Vec<_>>();
    let (plain, extra) = (lines(&plain), lines(&extra));
    let all: Vec<_> = FILE.lines().collect();
    assert_eq!((plain.len(), extra.len()), (all.len(), all.len()));
    for (i, line) in all.iter().enumerate() {
        let ours = (5..=14).contains(&i);
        let (kept, blank) = if ours { (&extra, &plain) } else { (&plain, &extra) };
        assert_eq!((kept[i].as_str(), blank[i].as_str()), (*line, ""), "line {}", i + 1);
    }
}

#[test]
fn the_reference_function_takes_the_first_row_that_applies() {
    let ds = shipped();
    let extra = read(&split(FILE).1, &ds).expect("blocks");
    let meaning = &extra.meanings["half8"];
    assert_eq!(meaning.like.map(|(_, name)| name), Some("u8_eq"));
    assert_eq!(extra.instances.len(), 2);
    let run = |a| meaning.evaluate(&ds, &input(a), &BTreeMap::new()).expect("a value");
    let odd = run(7).expect("a defined input");
    assert_eq!((odd.label, odd.line), ("Odd", 12));
    assert_eq!(odd.cells, [Some(BigInt::from(3)), None]);
    let even = run(-6).expect("a defined input");
    assert_eq!((even.label, even.cells[0].clone()), ("", Some(BigInt::from(-3))));
    assert_eq!(run(3), None);
}

#[test]
fn mistakes_name_their_line() {
    let ds = shipped();
    let says = |text: &str| read(text, &ds).expect_err("a refusal");
    assert!(says("meaning a\n  take 1").contains(":2:"));
    assert!(says("meaning a\n  take\nmeaning a\n  take").contains(":3: a second meaning"));
    let extra = read("meaning a\n  take => b", &ds).expect("blocks");
    let missing = extra.meanings["a"].evaluate(&ds, &input(1), &BTreeMap::new());
    assert_eq!(missing, Err((2, "unknown name b".to_owned())));
}

#[test]
fn the_lean_form_excludes_the_rows_above() {
    let ds = shipped();
    let extra = read(&split(FILE).1, &ds).expect("blocks");
    let lean = extra.meanings["half8"]
        .lean(&ds, &Names::new(), &BTreeMap::new(), &["", "Odd"])
        .expect("a Lean form");
    assert_eq!(lean.given, ["((«a» ≠ 3))"]);
    let [main, odd] = lean.branches.as_slice() else { panic!("two branches") };
    assert!(odd[0].1.contains("((«a» % 2) = 1)"), "{odd:?}");
    assert!(main[0].1.contains("¬"), "{main:?}");
}
