// A type with its own text, and a generic function that prints any such type.
use core::fmt::{Display, Error, Formatter};

#[derive(Copy, Drop)]
struct Fraction {
    top: u32,
    bottom: u32,
}

impl FractionDisplay of Display<Fraction> {
    fn fmt(self: @Fraction, ref f: Formatter) -> Result<(), Error> {
        write!(f, "{}/{}", self.top, self.bottom)
    }
}

fn show<T, +Display<T>, +Drop<T>>(values: Array<T>) {
    for value in values {
        println!("{}", value);
    }
}

fn main() {
    show(array![Fraction { top: 1, bottom: 2 }, Fraction { top: 3, bottom: 4 }]);
}
