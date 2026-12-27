// Counts votes in a dictionary, and prints them.
use core::dict::Felt252Dict;

fn main() {
    let mut votes: Felt252Dict<u64> = Default::default();
    for name in array!['ada', 'grace', 'ada'] {
        votes.insert(name, votes.get(name) + 1);
    }
    println!("ada has {} votes, grace has {}", votes.get('ada'), votes.get('grace'));
}
