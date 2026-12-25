//! Signatures that the search makes itself.
//!
//! No value that is drawn has a valid signature, so nothing behind the check of one would ever run. The
//! host sees what a run gives to `check_ecdsa_signature` of the core library. From that this finds the
//! places of the input that the public key and the signature come from, puts a key of its own there and
//! signs the hash. Both versions still check the signature as they always do. The keys are public, so
//! such an input says what the holder of a key can do, and not what everybody can.

use std::collections::HashMap;
use std::sync::{Arc, LazyLock};

use anyhow::Result;
use cairo_lang_runnable_utils::builder::{EntryCodeConfig, RunnableBuilder};
use cairo_lang_runner::casm_run::HintsDict;
use cairo_lang_sierra::program::{Function, GenericArg, Program, Statement, StatementIdx};
use cairo_vm::Felt252;
use cairo_vm::serde::deserialize_program::{ApTracking, FlowTrackingData, HintParams};
use cairo_vm::vm::vm_core::VirtualMachine;
use serde_json::{Value, json};

use super::host::{Call, Input};
use super::run::hex;

/// Checks of one run that get a signature.
const CHECKS: usize = 4;
/// Places of an input that are tried for one value.
const PLACES: usize = 48;
/// Inputs without success after which only a few more are tried.
const HOPELESS: usize = 30;
/// The first private key. The others follow it.
const SECRET: u64 = 0x5ec_4e7;
/// The random number of the first key, which has to be secret for a real one.
const NONCE: u64 = 0x4a11_0ce5;
/// Number of points of the curve.
const ORDER: &str = "0x800000000000010ffffffffffffffffb781126dcae7b2321e66a241adc64d2f";

/// What a run gave to the check of a signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Check {
    pub(super) hash: Felt252,
    pub(super) key: Felt252,
    pub(super) r: Felt252,
    pub(super) s: Felt252,
}

impl Check {
    /// The arguments of the function that a run is about to begin.
    pub(super) fn read(vm: &VirtualMachine) -> Option<Self> {
        // The last argument is three cells below the frame.
        let cell = |back: usize| {
            let at = (vm.get_fp() - (3 + back)).ok()?;
            vm.get_integer(at).ok().map(std::borrow::Cow::into_owned)
        };
        Some(Self { hash: cell(3)?, key: cell(2)?, r: cell(1)?, s: cell(0)? })
    }

    /// Whether this is a signature of the search. It makes only one for a key and a hash.
    pub(super) fn signed(&self) -> bool {
        owner(self.key).and_then(|key| signature(key, self.hash)) == Some([self.r, self.s])
    }

    const fn part(&self, part: Part) -> Felt252 {
        match part {
            Part::Key => self.key,
            Part::R => self.r,
            Part::S => self.s,
        }
    }

    pub(super) fn show(&self) -> Value {
        // With this key a reader can write a test.
        let own = owner(self.key).map(|key| hex(&secret(key)));
        json!({ "hash": hex(&self.hash), "public_key": hex(&self.key), "private_key": own,
            "r": hex(&self.r), "s": hex(&self.s), "signed": self.signed() })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Part {
    Key,
    R,
    S,
}

fn secret(key: usize) -> Felt252 {
    Felt252::from(SECRET) + Felt252::from(key)
}

/// Which key of the search has this public key.
fn owner(public: Felt252) -> Option<usize> {
    static KEYS: LazyLock<[Felt252; CHECKS]> =
        LazyLock::new(|| std::array::from_fn(|key| starknet_crypto::get_public_key(&secret(key))));
    KEYS.iter().position(|key| *key == public)
}

fn public(key: usize) -> Felt252 {
    starknet_crypto::get_public_key(&secret(key))
}

/// The signature of a hash. With `s` the negative of `s` is valid too, and some contracts accept only the
/// smaller one.
fn signature(key: usize, hash: Felt252) -> Option<[Felt252; 2]> {
    let nonce = Felt252::from(NONCE) + Felt252::from(key);
    let signature = starknet_crypto::sign(&secret(key), &hash, &nonce).ok()?;
    let other = Felt252::from_hex(ORDER).ok()? - signature.s;
    Some([signature.r, signature.s.min(other)])
}

/// A hint at the start of a function that checks a signature. It only reads.
#[derive(Clone, Copy, Debug)]
pub(super) struct Watch;

impl Watch {
    pub(super) const NAME: &'static str = "hc: check of a signature";
}

/// Where a program checks signatures.
#[derive(Clone, Debug, Default)]
pub(super) struct Functions {
    /// First words of these functions in the code of the program.
    starts: Vec<usize>,
    /// Words that the runner puts before that code, for each entry point.
    before: HashMap<usize, usize>,
}

impl Functions {
    /// `entries` are the positions of the functions behind the entry points.
    pub(super) fn of(
        program: &Program,
        built: &RunnableBuilder,
        entries: impl Iterator<Item = usize>,
    ) -> Result<Self> {
        let places = &built.casm_program().debug_info.sierra_statement_info;
        let found = checkers(program).into_iter().filter_map(|at| places.get(at.0));
        let starts: Vec<usize> = found.map(|place| place.start_offset).collect();
        let mut before = HashMap::new();
        if !starts.is_empty() {
            for entry in entries {
                let config = EntryCodeConfig::testing();
                let header = built.create_wrapper_info(&program.funcs[entry], config)?.header;
                before.insert(entry, header.iter().map(|word| word.body.op_size()).sum());
            }
        }
        Ok(Self { starts, before })
    }

    /// Adds the hint to a program that starts with this entry point.
    pub(super) fn watch(&self, entry: usize, hints: &mut HintsDict) {
        let Some(before) = self.before.get(&entry) else { return };
        for start in &self.starts {
            hints.entry(before + start).or_default().push(HintParams {
                code: Watch::NAME.into(),
                accessible_scopes: vec![],
                flow_tracking_data: FlowTrackingData {
                    ap_tracking: ApTracking::new(),
                    reference_ids: HashMap::new(),
                },
            });
        }
    }
}

/// The functions of a program that have the form of `check_ecdsa_signature`: they get a hash, a key and two
/// numbers, use the curve and return yes or no. A wrong guess costs time and nothing else, because it is
/// only a proposal for an input.
fn checkers(program: &Program) -> Vec<StatementIdx> {
    let ops: HashMap<_, _> = program
        .libfunc_declarations
        .iter()
        .map(|op| (&op.id, op.long_id.generic_id.0.as_str()))
        .collect();
    let types: HashMap<_, _> =
        program.type_declarations.iter().map(|ty| (&ty.id, &ty.long_id)).collect();
    let answers = |f: &Function| {
        let last = f.signature.ret_types.last().and_then(|id| types.get(id));
        last.is_some_and(|ty| {
            let variants = ty.generic_args.iter().filter(|arg| matches!(arg, GenericArg::Type(_)));
            ty.generic_id.0 == "Enum" && variants.count() == 2
        })
    };
    let fits = |f: &&Function| {
        let params = f.signature.param_types.iter();
        let params: Vec<&str> =
            params.map(|id| types.get(id).map_or("", |ty| ty.generic_id.0.as_str())).collect();
        params.ends_with(&["felt252"; 4])
            && params[..params.len() - 4].contains(&"EcOp")
            && answers(f)
    };
    let points = |f: &&Function| {
        let next = program.funcs.iter().map(|f| f.entry_point.0).filter(|at| *at > f.entry_point.0);
        let end = next.min().unwrap_or(program.statements.len());
        let body = &program.statements[f.entry_point.0..end];
        let count = |wanted: &str| {
            let ops = body.iter().filter(|statement| match statement {
                Statement::Invocation(call) => ops.get(&call.libfunc_id) == Some(&wanted),
                Statement::Return(_) => false,
            });
            ops.count()
        };
        count("ec_point_from_x_nz") == 2 && count("ec_state_add_mul") == 3
    };
    program.funcs.iter().filter(fits).filter(points).map(|f| f.entry_point).collect()
}

/// A place of an input that holds one value.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Place {
    /// A felt of the arguments.
    Argument(usize),
    Storage(Felt252),
    /// A felt that another contract returns.
    Answer(Call, usize),
    /// A felt of a field of the execution info, such as the signature of a transaction.
    Info(&'static str, usize),
    /// A felt of the arguments of a call that came before.
    Before(usize, usize),
}

/// All places that hold this value.
fn places(input: &Input, value: Felt252) -> Vec<Place> {
    let at = |felts: &mut dyn Iterator<Item = &Felt252>| -> Vec<usize> {
        felts.enumerate().filter(|(_, felt)| **felt == value).map(|(at, _)| at).collect()
    };
    let mut out = Vec::new();
    for (name, felts) in &input.info {
        out.extend(at(&mut felts.iter()).into_iter().map(|at| Place::Info(name, at)));
    }
    out.extend(at(&mut input.args.iter().flatten()).into_iter().map(Place::Argument));
    if let Some(steps) = &input.before {
        // The storage comes from these calls.
        for (step, input) in steps.iter().map(|step| &step.input).enumerate() {
            let found = at(&mut input.args.iter().flatten());
            out.extend(found.into_iter().map(|at| Place::Before(step, at)));
        }
    } else {
        let keys = input.storage.iter().filter(|(_, held)| **held == value);
        out.extend(keys.map(|(key, _)| Place::Storage(*key)));
    }
    for (call, answer) in input.answers.iter().filter(|(_, answer)| !answer.fails) {
        out.extend(
            at(&mut answer.data.iter()).into_iter().map(|at| Place::Answer(call.clone(), at)),
        );
    }
    out
}

fn put(input: &mut Input, place: &Place, value: Felt252) {
    let felt = match place {
        Place::Argument(at) => input.args.iter_mut().flatten().nth(*at),
        Place::Storage(key) => input.storage.get_mut(key),
        Place::Answer(call, at) => {
            input.answers.get_mut(call).and_then(|answer| answer.data.get_mut(*at))
        }
        Place::Info(name, at) => input.info.get_mut(name).and_then(|felts| felts.get_mut(*at)),
        Place::Before(step, at) => input
            .before
            .as_mut()
            .and_then(|steps| Arc::make_mut(steps).get_mut(*step))
            .and_then(|step| step.input.args.iter_mut().flatten().nth(*at)),
    };
    if let Some(felt) = felt {
        *felt = value;
    }
}

/// Runs a class on an input and gives the checks that it came to. Nothing if the input does not work.
pub(super) type Look<'l> = dyn FnMut(&mut Input) -> Option<Vec<Check>> + 'l;

/// Signs inputs for one entry point. It remembers where the values were.
#[derive(Debug, Default)]
pub(super) struct Signer {
    known: HashMap<(usize, Part), Place>,
    failed: usize,
}

impl Signer {
    /// Whether another try is worth its time.
    pub(super) const fn hopes(&self, input: usize) -> bool {
        self.failed < HOPELESS || input.is_multiple_of(HOPELESS)
    }

    /// The input with a signature for each check that a run comes to. Nothing if that is not possible, for
    /// example because the program has the key, or if nothing changes.
    pub(super) fn sign(&mut self, input: &Input, look: &mut Look<'_>) -> Option<Input> {
        let signed = self.all(input.clone(), look);
        self.failed = if signed.is_some() { 0 } else { self.failed + 1 };
        signed
    }

    fn all(&mut self, mut input: Input, look: &mut Look<'_>) -> Option<Input> {
        let mut seen = look(&mut input)?;
        let mut changed = false;
        for at in 0..CHECKS {
            let Some(check) = seen.get(at) else { break };
            if check.signed() {
                continue;
            }
            // Two checks can have the same key.
            let key = owner(check.key).unwrap_or(at);
            seen = self.set(&mut input, seen, (at, Part::Key), public(key), look)?;
            let [r, s] = signature(key, seen.get(at)?.hash)?;
            seen = self.set(&mut input, seen, (at, Part::R), r, look)?;
            seen = self.set(&mut input, seen, (at, Part::S), s, look)?;
            // The hash can cover the signature.
            if !seen.get(at)?.signed() {
                return None;
            }
            changed = true;
        }
        changed.then_some(input)
    }

    /// Changes the place that one part of a check comes from. A place is right if the check gets the new
    /// value.
    fn set(
        &mut self,
        input: &mut Input,
        seen: Vec<Check>,
        what: (usize, Part),
        value: Felt252,
        look: &mut Look<'_>,
    ) -> Option<Vec<Check>> {
        let (at, part) = what;
        let now = seen.get(at)?.part(part);
        if now == value {
            return Some(seen);
        }
        let mut list = places(input, now);
        if let Some(known) =
            self.known.get(&what).and_then(|known| list.iter().position(|p| p == known))
        {
            list.swap(0, known);
        }
        for place in list.into_iter().take(PLACES) {
            let mut other = input.clone();
            put(&mut other, &place, value);
            if let Some(seen) = look(&mut other)
                && seen.get(at).is_some_and(|check| check.part(part) == value)
            {
                *input = other;
                self.known.insert(what, place);
                return Some(seen);
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_signature_of_the_search_is_valid_and_has_the_small_number() {
        for (key, hash) in [(0, 0_u64), (0, 1), (1, 0x1234_5678), (3, u64::MAX)] {
            let hash = Felt252::from(hash);
            let [r, s] = signature(key, hash).expect("a signature");
            assert_eq!(starknet_crypto::verify(&public(key), &hash, &r, &s).ok(), Some(true));
            assert!(s < Felt252::from_hex(ORDER).expect("a number") - s);
            let check = Check { hash, key: public(key), r, s };
            assert!(check.signed());
            assert!(!Check { hash: hash + Felt252::ONE, ..check }.signed());
            assert!(!Check { key: Felt252::ONE, ..check }.signed());
        }
    }

    /// A run that hashes the first argument and the stored key, and finds the signature in the arguments
    /// from the third one on.
    fn run(input: &mut Input) -> Option<Vec<Check>> {
        let felts: Vec<_> = input.args.iter().flatten().copied().collect();
        let key = *input.storage.get(&Felt252::from(5))?;
        Some(vec![Check { hash: felts[0] + key, key, r: felts[2], s: felts[3] }])
    }

    #[test]
    fn the_places_are_found_by_trial() {
        let one = Felt252::ONE;
        let mut input = Input { args: vec![vec![one, one], vec![one, one]], ..Input::default() };
        // Another place has the same value as the key.
        input.storage = [(3, one), (5, one)].map(|(key, value)| (Felt252::from(key), value)).into();
        let mut maker = Signer::default();
        let mut signed = maker.sign(&input, &mut run).expect("a signature");
        assert!(run(&mut signed).expect("a check")[0].signed());
        assert_eq!(signed.args[0], [one, one]);
        assert_eq!(signed.storage[&Felt252::from(3)], one);
        // Nothing is left to do.
        assert!(maker.sign(&signed, &mut run).is_none());
        // A hash that covers the signature cannot be signed.
        let mut covers = |input: &mut Input| {
            run(input).map(|checks| {
                checks.into_iter().map(|c| Check { hash: c.hash + c.r + c.s, ..c }).collect()
            })
        };
        assert!(maker.sign(&input, &mut covers).is_none());
    }
}
