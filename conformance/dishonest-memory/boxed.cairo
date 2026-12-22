fn shared(x: felt252) -> (Box<(felt252, felt252)>, Box<felt252>, Array<felt252>) {
    let pair = BoxTrait::new((x, x));
    let one = BoxTrait::new(x);
    let mut a = array![];
    a.append(x);
    (pair, one, a)
}
