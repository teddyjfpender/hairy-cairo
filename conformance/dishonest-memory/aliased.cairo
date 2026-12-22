fn twice(x: felt252) -> (Array<felt252>, Array<felt252>) {
    let mut a = array![];
    a.append(x);
    let mut b = array![];
    b.append(x);
    (a, b)
}
