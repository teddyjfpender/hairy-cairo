// Prints a struct and an enum with `{:?}`.
#[derive(Copy, Drop, Debug, PartialEq)]
enum Fuel {
    Diesel,
    Electric: u32,
}

#[derive(Copy, Drop, Debug)]
struct Car {
    fuel: Fuel,
    seats: u8,
}

fn main() {
    let cars = [Car { fuel: Fuel::Diesel, seats: 5 }, Car { fuel: Fuel::Electric(80), seats: 2 }];
    for car in cars.span() {
        println!("{:?}", car);
    }
}
