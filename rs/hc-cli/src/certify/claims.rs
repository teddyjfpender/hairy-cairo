//! The words of the report. Each claim says what its theorem says, and what it leaves out.

use serde_json::{Value, json};

/// A result that a user can ask for by name with `--require`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, clap::ValueEnum)]
pub(crate) enum Claim {
    /// The compiler's own intermediate form matches the Sierra.
    LoweredToSierra,
    /// The CASM follows the Sierra. A certified program always has this claim.
    SierraToCasm,
    /// Every function has exactly one result for each admissible input.
    Typed,
    /// The same, except that addresses of new memory can differ.
    TypedFamily,
    /// Values keep their declared types.
    SafeTyping,
    /// No ill-typed invocation, assuming storage replies do not increase gas. Requires --casm.
    StorageSafe,
    /// The Sierra follows the Cairo source.
    SourceToSierra,
    /// Exact debit-first u128 results on Sierra runs that record array appends. Requires --no-gas.
    SourceToSierraTransfer,
    /// Exact split-fee payment on recorded Sierra runs. Requires --no-gas.
    SourceToSierraSplit,
    /// Exact payment with surcharge on recorded Sierra runs. Requires --no-gas.
    SourceToSierraSurcharge,
    /// A weaker form of `source-to-casm`: only runs with an honest placement of memory.
    SourceToCasmHonest,
    /// The CASM follows the Cairo source in every accepted run, at any strength.
    SourceToCasm,
    /// The CASM follows the Cairo source in every accepted run, with exact results.
    SourceToCasmExact,
    /// Every entry point of a contract class is accepted against a model of a Starknet call, by a
    /// separate prover that you install.
    ContractClass,
    /// A single class entry under its stated premises. Requires --entry and --casm.
    ContractEntry,
    /// In every call of the class that ends, the CASM follows the Sierra. It does not say that a call ends.
    FinishedCalls,
    /// The same for the entry points that the report lists, and for no others.
    FinishedCallsListed,
    /// The CASM of this class does what the class of `--original` does, and never costs more.
    OptimizedToOriginal,
}

impl Claim {
    pub(super) const fn name(self) -> &'static str {
        match self {
            Self::LoweredToSierra => "lowered-to-sierra",
            Self::SierraToCasm => "sierra-to-casm",
            Self::Typed => "typed",
            Self::TypedFamily => "typed-family",
            Self::SafeTyping => "safe-typing",
            Self::StorageSafe => "storage-safe",
            Self::SourceToSierra => "source-to-sierra",
            Self::SourceToSierraTransfer => "source-to-sierra-transfer",
            Self::SourceToSierraSplit => "source-to-sierra-split",
            Self::SourceToSierraSurcharge => "source-to-sierra-surcharge",
            Self::SourceToCasmHonest => "source-to-casm-honest",
            Self::SourceToCasm => "source-to-casm",
            Self::SourceToCasmExact => "source-to-casm-exact",
            Self::ContractClass => "contract-class",
            Self::ContractEntry => "contract-entry",
            Self::FinishedCalls => "finished-calls",
            Self::FinishedCallsListed => "finished-calls-listed",
            Self::OptimizedToOriginal => "optimized-to-original",
        }
    }

    /// Whether the claim is about the text that the user wrote.
    pub(super) const fn covers_source(self) -> bool {
        matches!(
            self,
            Self::SourceToSierra
                | Self::SourceToSierraTransfer
                | Self::SourceToSierraSplit
                | Self::SourceToSierraSurcharge
        ) || self.reaches_casm()
    }

    /// Whether one proof goes from the text of the user to CASM.
    pub(super) const fn reaches_casm(self) -> bool {
        matches!(self, Self::SourceToCasmHonest | Self::SourceToCasm | Self::SourceToCasmExact)
    }
}

pub(super) const STORAGE_GAS: &str = "external_storage_gas";
/// The premise of `source-to-casm-honest`.
pub(super) const PLACEMENT: &str = "honest_placement";
/// The premise of the claims that have a headroom.
pub(super) const HEADROOM: &str = "gas_headroom";

/// What the check `source-casm` can give.
pub(super) const SOURCE_CASM: &[Claim] = CASM_EXACT.claims;

/// What one accepted check gives. `proved` and `limits` belong to its theorem.
#[derive(Debug, Clone, Copy)]
pub(super) struct Grant {
    /// The claims, strongest first. The others are weaker forms of the first one.
    pub(super) claims: &'static [Claim],
    pub(super) strength: &'static str,
    pub(super) proved: &'static str,
    pub(super) limits: &'static str,
}

pub(super) const LOWERED: Grant = Grant {
    claims: &[Claim::LoweredToSierra],
    strength: "exact",
    proved: "The Sierra matches the lowered form, which is the last form of the program inside the \
             compiler before Sierra.",
    limits: "It does not say that the lowered form matches the Cairo source.",
};

pub(super) const COMPLETE: Grant = Grant {
    claims: &[Claim::SierraToCasm],
    strength: "conditional",
    proved: "Take any function and any run of its CASM that returns and meets the assumptions \
             below. The cells it returns are a result that the Sierra function allows, or the \
             Sierra run reaches an operation with a value of the wrong type.",
    limits: "It does not say that a run exists or ends. Only the typed claims exclude the case \
             with a value of the wrong type.",
};

pub(super) const TYPED: Grant = Grant {
    claims: &[Claim::Typed, Claim::TypedFamily],
    strength: "deterministic",
    proved: "For every admissible input, each Sierra function has exactly one result, and no value \
             has the wrong type. A CASM run that returns and meets the assumptions gives that \
             result.",
    limits: "It does not say that a CASM run exists.",
};

pub(super) const FAMILY: Grant = Grant {
    claims: &[Claim::TypedFamily],
    strength: "exact-up-to-allocation",
    proved: "For every admissible input, the possible results of each Sierra function are known \
             exactly. They differ only in the addresses of new memory. A CASM run that returns \
             and meets the assumptions gives one of them.",
    limits: "It does not say that a CASM run exists. The addresses are not fixed, and this \
             includes the address of panic data.",
};

pub(super) const OUTCOMES: Grant = Grant {
    limits: "It does not say that a CASM run exists. The contents of panic data are not modelled.",
    ..FAMILY
};

pub(super) const SAFE: Grant = Grant {
    claims: &[Claim::SafeTyping],
    strength: "safe-typed-returns",
    proved: "For every admissible input, no Sierra operation gets a value of the wrong type, and \
             every result has the declared type.",
    limits: "It does not say that a result exists or that there is only one. Some types are \
             checked only for their size.",
};

pub(super) const STORAGE_SAFE: Grant = Grant {
    claims: &[Claim::StorageSafe],
    strength: "safe-typed-returns",
    proved: "For every admissible input of every function, if each reachable storage call respects \
             external_storage_gas, no invocation is ill-typed and all returns fit the checked shapes.",
    limits: "Some shapes check only cell counts. This gives no storage contents, termination, \
             uniqueness, source claim or proof of correct dispatch by a host.",
};

pub(super) const SOURCE_METERED: Grant = Grant {
    claims: &[Claim::SourceToCasmExact, Claim::SourceToCasm],
    strength: "exact",
    proved: "For every input, a CASM run of each function exists, it returns, and it gives the \
             result of the source. Any other run that returns and meets the assumptions gives the \
             same result.",
    limits: "The meaning of the source is the model of Cairo in this checker. Tests compare the \
             model with the official compiler on examples, and not on your program.",
};

/// The checker knows the bytes of a few files, and each has a specification of its own.
pub(super) const SOURCE_STORED: Grant = Grant {
    strength: "exact, stored file",
    proved: "This source file is, byte for byte, one of the few files that are stored in the \
             checker. For every input, a CASM run of each of its functions exists, it returns, and \
             it gives the result of the specification. Any other run that returns and meets the \
             assumptions gives the same result.",
    limits: "The checker did not work out the meaning of the source. It is a specification that we \
             wrote by hand for this one file. After any change, also of a comment, this proof no \
             longer applies.",
    ..SOURCE_METERED
};

pub(super) const SOURCE_CLOSED: Grant = Grant {
    claims: &[Claim::SourceToCasmExact, Claim::SourceToCasm],
    strength: "exact, one run",
    proved: "The program has no input. Its complete CASM run was replayed, and it returns the \
             result that the source has.",
    limits: "The meaning of the source is the model of Cairo in this checker. Tests compare the \
             model with the official compiler on examples, and not on your program.",
};

pub(super) const SIERRA_EXACT: Grant = Grant {
    claims: &[Claim::SourceToSierra],
    strength: "exact",
    proved: "The listed Sierra functions give the same results as the functions of the source.",
    limits: "The meaning of the source is the model of Cairo in this checker. This claim ends at \
             Sierra.",
};

pub(super) const SIERRA_PANIC: Grant = Grant {
    strength: "panic-results",
    proved: "The listed Sierra functions give the same results as the functions of the source. If \
             one panics, the other one panics.",
    limits: "The meaning of the source is the model of Cairo in this checker. The panic data is \
             not compared. This claim ends at Sierra.",
    ..SIERRA_EXACT
};

pub(super) const TRANSFER: Grant = Grant {
    claims: &[Claim::SourceToSierraTransfer],
    strength: "recorded-transfer-words",
    proved: "For each u128 payer, payee and amount, a Sierra run records each append in memory. \
             Every such run that returns agrees with the Cairo source model. The result is the \
             updated pair, or one panic word. Insufficient funds take priority over credit overflow.",
    limits: "Only the recognized unmetered transfer. The ordinary Sierra relation leaves the \
             appended memory unspecified. This claim ends at Sierra.",
};

const FEE_LIMITS: &str = "Only this unmetered u128 fee policy. A recorded run stores each appended \
    element in memory. Other Sierra runs can leave it unspecified. This claim ends at Sierra.";

pub(super) const SPLIT: Grant = Grant {
    claims: &[Claim::SourceToSierraSplit],
    strength: "recorded-split-fee",
    proved: "For every input a recorded run exists. Every recorded return agrees with the source \
             and gives the exact range-check stop. The payer spends the amount and the recipient \
             receives it less the fee. The collector receives the fee. The first failing check \
             determines the one panic word.",
    limits: FEE_LIMITS,
};

pub(super) const SURCHARGE: Grant = Grant {
    claims: &[Claim::SourceToSierraSurcharge],
    strength: "recorded-surcharge-fee",
    proved: "For every input a recorded run exists. Every recorded return agrees with the source \
             and gives the exact range-check stop. The payer spends the amount plus the fee. The \
             recipient receives the amount and the collector receives the fee. The first failing \
             check determines the one panic word.",
    limits: FEE_LIMITS,
};

pub(super) const SIERRA_SOUND: Grant = Grant {
    strength: "sound-only",
    proved: "If a listed Sierra function returns without a panic, its result is the result of the \
             source function.",
    limits: "A panic can stand for any panic of the source, or for a run that has no gas left, \
             also where the source returns a value. A run can only be out of gas if it started \
             with less than `gas_per_site` units, which the checker lists, for each place of the \
             source that asks for gas. The meaning of the source is the model of Cairo in this \
             checker. This claim ends at Sierra.",
    ..SIERRA_EXACT
};

/// The next three grants cover every accepted run at every placement of memory. They also give a run for
/// each input, at an honest placement (`Whole` in the Lean source).
pub(super) const CASM_EXACT: Grant = Grant {
    claims: &[Claim::SourceToCasmExact, Claim::SourceToCasm, Claim::SourceToCasmHonest],
    strength: "exact",
    proved: "For every input, a CASM run of each listed function exists, it returns, and it gives the \
             result of the source. Any other run that returns and meets the assumptions gives the \
             same result, wherever it puts its memory.",
    limits: "That a run exists is shown only for an honest placement of memory, with much room \
             between its parts. The meaning of the source is the model of Cairo in this checker. \
             Tests compare the model with the official compiler on examples, and not on your program.",
};

pub(super) const CASM_WORDS: Grant = Grant {
    strength: "exact-words",
    proved: "For every input, a CASM run of each listed function exists, it returns, and it gives the \
             result of the source. If the source panics, the run panics with the same words. Any \
             other run that returns and meets the assumptions gives the same result, wherever it \
             puts its memory.",
    ..CASM_EXACT
};

pub(super) const CASM_PANIC: Grant = Grant {
    claims: &[Claim::SourceToCasm, Claim::SourceToCasmHonest],
    strength: "panic-results",
    proved: "For every input, a CASM run of each listed function exists, it returns, and it gives the \
             result of the source. If the source panics, the run panics. Any other run that returns \
             and meets the assumptions does the same, wherever it puts its memory.",
    limits: "The panic data is not compared. That a run exists is shown only for an honest placement \
             of memory, with much room between its parts. The meaning of the source is the model of \
             Cairo in this checker.",
};

/// The weaker claim about honest placements, as a row of its own. Every row that has it is stronger, so the text
/// is true for each of them. Other programs read this row by its claim and its premise.
pub(super) const HONEST_EXACT: Grant = Grant {
    claims: &[Claim::SourceToCasmHonest],
    strength: "exact, honest placement",
    proved: "In runs with an honest placement of memory, the CASM of the listed functions gives the \
             same results as the functions of the source.",
    limits: "It does NOT cover every run that a verifier accepts. The claim source-to-casm in this report \
             does. The assumption `honest_placement` below says which runs are covered here. The meaning \
             of the source is the model of Cairo in this checker.",
};

pub(super) const HONEST_WORDS: Grant = Grant {
    strength: "exact-words, honest placement",
    proved: "In runs with an honest placement of memory, the CASM of the listed functions gives the \
             same results as the functions of the source. If one panics, the other one panics with \
             the same words.",
    ..HONEST_EXACT
};

pub(super) const HONEST_PANIC: Grant = Grant {
    strength: "panic-results, honest placement",
    proved: "In runs with an honest placement of memory, the CASM of the listed functions gives the \
             same results as the functions of the source. If one panics, the other one panics.",
    limits: "The panic data is not compared. It does NOT cover every run that a verifier accepts. The \
             claim source-to-casm in this report does. The assumption `honest_placement` below says \
             which runs are covered here. The meaning of the source is the model of Cairo in this checker.",
    ..HONEST_EXACT
};

/// The row about honest placements that belongs to a stronger grant.
pub(super) fn honest(grant: &Grant) -> Option<Grant> {
    if !grant.claims.contains(&Claim::SourceToCasmHonest) {
        return None;
    }
    [(CASM_EXACT, HONEST_EXACT), (CASM_WORDS, HONEST_WORDS), (CASM_PANIC, HONEST_PANIC)]
        .into_iter()
        .find(|(whole, _)| whole.strength == grant.strength)
        .map(|(_, honest)| honest)
}

/// The same about every accepted run, without a run (`EveryRun` in the Lean source).
pub(super) const CASM_EXACT_OPEN: Grant = Grant {
    claims: &[Claim::SourceToCasm],
    strength: "exact, no run shown",
    proved: "If the CASM of a listed function returns and the run meets the assumptions, its result is \
             the result of the source, wherever the run puts its memory.",
    limits: "It does not say that a run exists. The checker does not know how a prover finds the \
             values for some operation of this program. The meaning of the source is the model of \
             Cairo in this checker.",
};

pub(super) const CASM_WORDS_OPEN: Grant = Grant {
    strength: "exact-words, no run shown",
    proved: "If the CASM of a listed function returns and the run meets the assumptions, its result is \
             the result of the source, wherever the run puts its memory. If one panics, the other \
             one panics with the same words.",
    ..CASM_EXACT_OPEN
};

pub(super) const CASM_PANIC_OPEN: Grant = Grant {
    strength: "panic-results, no run shown",
    proved: "If the CASM of a listed function returns and the run meets the assumptions, its result is \
             the result of the source, wherever the run puts its memory. If one panics, the other \
             one panics.",
    limits: "The panic data is not compared. It does not say that a run exists. The checker does not \
             know how a prover finds the values for some operation of this program. The meaning of \
             the source is the model of Cairo in this checker.",
    ..CASM_EXACT_OPEN
};

pub(super) const CASM_SOUND_WORDS: Grant = Grant {
    claims: &[Claim::SourceToCasm],
    strength: "sound-only-words",
    proved: "If the CASM of a listed function returns without a panic, its result is the result of \
             the source function. If it panics, the source function panics with the same words, or \
             the words are `Out of gas`, the source function reaches a place that asks for gas, \
             and the run had less than `gas_per_site` units for each such place up to this one.",
    limits: "The checker lists `gas_per_site`, the most that one of these places takes. A run that \
             started with less than that for each place may panic with `Out of gas` although it \
             had enough, because the places take different amounts. It does not say that a run exists. \
             It holds for runs that meet the assumptions below and the premises of its theorem. \
             The gas counter must have the headroom that the checker lists. The meaning of the \
             source is the model of Cairo in this checker.",
};

pub(super) const CASM_SOUND: Grant = Grant {
    strength: "sound-only",
    proved: "If the CASM of a listed function returns without a panic, its result is the result of \
             the source function.",
    limits: "A panic can stand for any panic of the source, or for a run that started with less \
             than `gas_per_site` units for each place of the source that asks for gas, also where \
             the source returns a value. The checker lists `gas_per_site`. The claim does not say that \
             a run exists. It \
             holds for runs that meet the assumptions below and the premises of its theorem. The \
             gas counter must have the headroom that the checker lists. The meaning of the source \
             is the model of Cairo in this checker.",
    ..CASM_SOUND_WORDS
};

pub(super) const ENTRY: Grant = Grant {
    claims: &[Claim::ContractEntry],
    strength: "conditional",
    proved: "The external checker accepts the selected call on the supplied image in its stated domain.",
    limits: "Read the entry receipt for its theorem, input restrictions and assumptions. The external \
             checker and the model of network replies are trusted. This claim does not establish \
             typed Sierra refinement, other entries, histories, source or deployment identity.",
};

pub(super) const CLASS: Grant = Grant {
    claims: &[Claim::ContractClass],
    strength: "conditional",
    proved: "The checker accepts every entry point of the class, alone and together, against its \
             model of a Starknet call.",
    limits: "This call-model claim is separate from typed Sierra refinement. The external class \
             checker and its model of network replies are trusted. Its input digests and dispatch \
             table are checked. Source and deployment identity are separate.",
};

/// What the check `finished-calls` gives if it accepts every entry point. It has no progress, so it is
/// not the claim of `CLASS`.
pub(super) const FINISHED: Grant = Grant {
    claims: &[Claim::FinishedCalls, Claim::FinishedCallsListed],
    strength: "calls that end",
    proved: "Take any call of the class, with any entry point, calldata, caller and gas, and any CASM run \
             of it that ends and meets the assumptions. The Sierra program has a run with the same \
             system calls in the same order, with the same gas, arguments and replies, and with the \
             same result or panic.",
    limits: "It does not say that a call ends or succeeds. Code that never returns would satisfy it \
             too, and this command runs nothing. It starts at Sierra, so it does not cover the Cairo \
             source. The replies of Starknet are an assumption. We wrote the model of a call. Tests \
             compare it with the official test runner on examples, and not with the network.",
};

/// The claim about two programs. It never supports another claim, and no other claim supports it.
pub(super) const OPTIMIZED: Grant = Grant {
    claims: &[Claim::OptimizedToOriginal],
    strength: "same calls and result, never dearer, until out of gas",
    proved: "Take a run of the CASM of an entry point that returns and meets the assumptions below. \
             The original Sierra has a run with the same calls to Starknet and the same result. At \
             each of these places the CASM has at least as much gas left.",
    limits: "The claim stops at the place where the ORIGINAL runs out of gas. This means that it \
             cannot pay for its next part, or that a contract which it calls reports `Out of gas`. \
             After that place the new program can do anything: it can succeed where the original \
             fails, make other calls, or use more gas. The claim does not say that a run exists. It \
             does not compare the use of builtins, the length of the code, the fee or the ABI. It \
             starts at the original Sierra, so it does not cover the Cairo source.",
};

pub(super) const LISTED: Grant = Grant {
    claims: &[Claim::FinishedCallsListed],
    proved: "Take any call of an entry point that is listed here, with any calldata, caller and gas, and \
             any CASM run of it that ends and meets the assumptions. The Sierra program has a run with \
             the same system calls in the same order, with the same gas, arguments and replies, and \
             with the same result or panic.",
    limits: "It says NOTHING about the other entry points of the class. It does not say that a call \
             ends or succeeds. Code that never returns would satisfy it too, and this command runs \
             nothing. It starts at Sierra, so it does not cover the Cairo source. The replies of \
             Starknet are an assumption. We wrote the model of a call. Tests compare it with the \
             official test runner on examples, and not with the network.",
    ..FINISHED
};

/// The premises that the check `finished-calls` can name, in its order. The ones with a dot are contracts of the
/// trust base. The first four belong to every entry point.
pub(super) const PREMISES: [(&str, &str); 13] = [
    (
        "class_start",
        "Only for finished-calls and finished-calls-listed. Starknet starts the entry point with the code, the \
         arguments, the calldata and the gas in place, after it took 10000 gas, and it turns away an \
         unknown selector. For each step of the run there is room for 65536 cells below the address \
         2^64.",
    ),
    (
        "class_addresses",
        "Only for finished-calls and finished-calls-listed. Every address is a number of the field.",
    ),
    (
        "class_replies",
        "Only for finished-calls and finished-calls-listed. Each reply of Starknet fits its system call: it has the \
         right number of values, it returns no more gas than the call gave, and the execution \
         information is that of the call.",
    ),
    (
        "starknet_os.program_tail",
        "Only for finished-calls and finished-calls-listed. The word after the code is a return instruction.",
    ),
    (
        "air.range_check",
        "Only for finished-calls and finished-calls-listed. The call's range check pointers \
         satisfy P <= Q < 2^64. Every cell from P up to but excluding Q is below 2^128.",
    ),
    (
        "air.pedersen",
        "Only for finished-calls and finished-calls-listed. The call's records use one fixed \
         function F.pedersen. Its agreement with Pedersen is assumed.",
    ),
    (
        "air.poseidon",
        "Only for finished-calls and finished-calls-listed. The call's records use one fixed \
         function F.poseidon. Its agreement with the Poseidon permutation is assumed.",
    ),
    (
        "air.bitwise",
        "Only for finished-calls and finished-calls-listed. Each bitwise record of the call \
         gives the AND, XOR and OR of its inputs.",
    ),
    (
        "air.ec_op",
        "Only for finished-calls and finished-calls-listed. The call's records use one fixed \
         function F.ecOp. Its agreement with the elliptic curve operation is assumed.",
    ),
    (
        "air.range_check96",
        "Only for finished-calls and finished-calls-listed. Each cell of the call's RangeCheck96 \
         segment is below 2^96.",
    ),
    (
        "air.add_mod",
        "Only for finished-calls and finished-calls-listed. An AddMod pointer in the signature \
         requires a separate batch addition premise. These checks refuse circuit evaluation and failure proofs.",
    ),
    (
        "air.mul_mod",
        "Only for finished-calls and finished-calls-listed. A MulMod pointer in the signature \
         requires a separate batch multiplication premise. These checks refuse circuit evaluation and failure proofs.",
    ),
    (
        "class_prices",
        "Only for finished-calls and finished-calls-listed. The table of builtin prices has exactly the prices of the \
         official runner 2.22.0. With other prices this proof does not apply.",
    ),
];

/// The premises of every entry point.
pub(super) const ALWAYS: [&str; 4] =
    ["class_start", "class_addresses", "class_replies", "starknet_os.program_tail"];

/// An assumption with its name in the trust base, a count of the places that use it, and its text.
pub(super) struct Assumption {
    pub(super) name: String,
    count: Option<u64>,
    text: String,
}

impl Assumption {
    pub(super) fn json(&self) -> Value {
        json!({"name": self.name, "count": self.count, "text": self.text,
               "external": self.name.starts_with("external_"), "closed": null, "places": []})
    }

    pub(super) fn premise(name: &str) -> Self {
        Self::fixed(name, "Named by the check for contract classes.")
    }

    /// The number of statements that the premise is about.
    pub(super) fn counted(self, count: u64) -> Self {
        Self { count: Some(count), ..self }
    }

    fn fixed(name: &str, text: &str) -> Self {
        Self { name: name.to_owned(), count: None, text: text.to_owned() }
    }
}

fn scope(name: &str, class: bool) -> &'static str {
    match name {
        "allocation" => "New memory never overlaps memory that is in use.",
        "comparison_token" => "The result of a comparison is used as that operation requires.",
        "deferred" => "A later part of the program or its caller finishes a check.",
        "external_air" if class => {
            "Builtin records used by the function are valid. Hash and curve functions are fixed. \
             Their agreement with Starknet is assumed. For shared segments see O1 to O6."
        }
        "external_air" => {
            "Builtins such as Pedersen, Poseidon and bitwise compute correct results."
        }
        "external_arena" => "The table that lists all dictionaries is valid.",
        "external_boxed_guarantee" => {
            "The code that receives a returned block of words checks their range."
        }
        "external_cheatcode" => "The test host gives valid answers to cheatcodes.",
        "external_circuit" if class => {
            "Modular arithmetic needs separate batch checks for AddMod and MulMod. The checks \
             for finished calls refuse circuit evaluation and failure proofs."
        }
        "external_circuit" => "The builtins for modular arithmetic compute correct results.",
        "external_debug" => "Debug output is valid. It is not checked.",
        "external_dictionary" => {
            "Each dictionary keeps its own list of accesses, and the caller checks the table of all \
             dictionaries after the run. Without that check, a read can return a value from another \
             dictionary: we have an accepted run in which a new dictionary returns 42 where the \
             source gives 0."
        }
        "external_empty_enum" => "Nobody passes a value of a type that has no values.",
        "external_random" => "The runner chooses the start point of elliptic curve sums correctly.",
        "external_rc96" if class => {
            "Each RangeCheck96 cell used by the function is below 2^96. For shared segments see O1 to O6."
        }
        "external_rc96" => "The range check for 96-bit numbers is valid.",
        "external_squash" => "The runner supplies valid data when a dictionary is closed.",
        "external_system" => {
            "Starknet gives valid replies to system calls. Their effects are not checked."
        }
        "gas_metadata" => {
            "The gas charges agree with the declared gas model. With two or more dictionaries, the \
             official runner breaks one rule of this model in some runs, and the gas counter can \
             then be too high."
        }
        "range_check" if class => {
            "The function gets the right part of the range check segment and each cell in it is \
             below 2^128. For shared segments see O1 to O6."
        }
        "range_check" => {
            "Every cell of the range check builtin holds a number below 2^128, and the program gets \
             the right part of that memory."
        }
        "runtime_return" => "The runner continues correctly after the function returns.",
        "runtime_table" => "The runner supplies the correct table of builtin prices.",
        _ => "This version of hc has no text for this assumption. Read the trust base document.",
    }
}

/// A premise that only one claim of the report has. `more` says something about this program.
pub(super) fn special(name: &str, more: &str) -> Assumption {
    let text = match name {
        PLACEMENT => {
            "Only for the claim source-to-casm-honest. The code, the stack and the memory of the \
             range check builtin do not overlap, and the last two have room for 2^60 cells each. \
             The official runner starts like this, but it packs the memory closer together before \
             a proof. A verifier accepts that and other placements, and this claim says nothing \
             about such a run. Claims that do not list this assumption cover it."
        }
        STORAGE_GAS => {
            "Only for storage-safe. For every StorageRead or StorageWrite reachable on any \
             Sierra prefix from this entry and input, every matching reply at its System \
             pointer returns at most the request gas, including on failure."
        }
        HEADROOM => {
            "Only for the claim source-to-casm. When a function starts, its gas counter plus the \
             gas headroom that the report lists for it is below 2^64."
        }
        "same_network" => {
            "Only for the claim optimized-to-original. Both programs run on the same network, which \
             gives the same answers to the same calls. A contract that is called with more gas \
             answers the same and gives the extra gas back. A system call never gives back more gas \
             than it got."
        }
        "typed_caller" => {
            "Only for the claim optimized-to-original. The arguments are values of their declared \
             types, also in the memory that they point to, and the caller gives less than 2^127 gas. \
             The runner supplies the correct table of builtin prices."
        }
        "field_addresses" => {
            "Only for the claim optimized-to-original. Every address in the memory of the run is a \
             number of the field."
        }
        "operation_types" => {
            "Only for the claim optimized-to-original. The table of the types of all operations, from \
             hc-oracle, is correct. The checker compares it with the program where it can."
        }
        "open_types" => {
            "Only for the claim optimized-to-original. At some statements the checker has no rule \
             for the type of a result, or for the operands that the operation allows. The claim \
             assumes that the result has its declared type and that the operands are allowed. The \
             field `types` in the receipt lists the operations. An example is the \
             length of an array, which is assumed to be below 2^32."
        }
        "range_bounds" => {
            "Only for the claim optimized-to-original. The checker could not follow the range check \
             pointer through this program. Each checked cell is assumed below 2^128 at its \
             point of use. O1 to O6 alone do not establish these bounds."
        }
        "curve_points" => {
            "Only for the claim optimized-to-original. The builtin for elliptic curves returns points \
             of the curve."
        }
        "dictionary_refund" => {
            "Only for the claim optimized-to-original. The gas that comes back when a dictionary is \
             closed depends only on the operands of that operation."
        }
        _ => PREMISES
            .iter()
            .find(|(known, _)| *known == name)
            .map_or("This version of hc has no text for this premise.", |(_, text)| *text),
    };
    Assumption::fixed(name, &format!("{text}{more}"))
}

/// The premises of every accepted lowering, then the ones that the checker counted.
pub(super) fn assumptions(scopes: &Value, metered: bool, class: bool) -> Vec<Assumption> {
    let mut rows = vec![
        Assumption::fixed(
            "run",
            "The Cairo VM runs exactly this CASM. The function starts at its entry with its \
             arguments in place, and it returns. Addresses and the length of the run stay below \
             the limits in the theorem.",
        ),
        Assumption::fixed(
            "checker",
            "The program hc-check does what its Lean source says. Its rules are proved in Lean. \
             Its binary, the Lean compiler and your computer are not.",
        ),
    ];
    if class {
        rows.push(Assumption::fixed(
            "class",
            "hc reads the Sierra program and the entry points from the class file correctly. \
             hc-oracle reads the file too, and this run stops if the two differ. The checker sees \
             only the result.",
        ));
    }
    if metered {
        rows.push(Assumption::fixed(
            "costs",
            "The gas costs from hc-oracle are correct. It contains the official Cairo compiler.",
        ));
    }
    rows.extend(scopes.as_object().into_iter().flatten().map(|(name, count)| Assumption {
        name: name.clone(),
        count: count.as_u64(),
        text: scope(name, class).to_owned(),
    }));
    rows
}

/// Say in plain words what a known refusal means. The checker's own text is always shown too.
pub(super) fn explain(reason: &str) -> Option<&'static str> {
    const TEXTS: &[(&str, &str)] = &[
        (
            "OBL-SRC-SCOPE",
            "The checker can read only a small part of Cairo, and it knows a few stored files by \
             their exact text. This program is neither. It is not a fault in your program.",
        ),
        (
            "cannot list the functions of the source",
            "The names in this file cannot be compared with the compiled functions, for example \
             because it has a module of its own. It is not a fault in your program.",
        ),
        (
            "OBL-SRC-NAMES",
            "The compiled functions are not exactly the functions of your source, with the same \
             names and in the same order. If your file is named core.cairo, give it another name: \
             this check takes its functions for the core library. Otherwise the front end hc-hs is \
             at fault, or a program that replaced it.",
        ),
        (
            "OBL-SRC-FRAGMENT",
            "This check accepts only a small part of Cairo. It is not a fault in your program.",
        ),
        (
            "the source reader refuses the file",
            "The checker reads only a part of Cairo. The text names the first thing in your file that \
             it cannot read. It is not a fault in your program.",
        ),
        (
            "do not match the source arguments",
            "The check cannot compare these parameters yet, such as an enum with several forms.",
        ),
        ("no typing rule", "The checker has no rule for this operation yet."),
        (
            "unsupported parameter or return type",
            "The checker has no rule for a type in the signature.",
        ),
        (
            "callee return type",
            "A function that is called here returns a type that this check does not know. Often it is a \
             function that can panic. It is not a fault in your program.",
        ),
        ("unsupported result layout", "The checker has no rule for this result type."),
        ("incorrect inputs for", "The checker could not follow the types of these values."),
        ("incomplete instruction list", "This check does not read all instructions in this CASM."),
        ("unsupported charged program", "The gas proof does not support this program yet."),
        (
            "no known bound",
            "The checker found no limit for the gas counter at this point. In a contract this happens \
             in a loop with a system call, because the gas comes back from outside.",
        ),
        ("HOST-TYPE", "The checker cannot show that every value there has the right type."),
        (
            "HOST-CLASS",
            "The model of a Starknet call does not cover this code. It is not a fault in your contract.",
        ),
        (
            "OBL-SIERRA-FORMAT",
            "This check cannot read this form of Sierra. A contract class has no names for its \
             functions and types, and some checks need them.",
        ),
        (
            "OBL-IMPROVE",
            "The checker did not find that this program never costs more than the original. The \
             original may be another program, or the change may make one path dearer.",
        ),
        (
            "OBL-JOIN",
            "The checker cannot compare this CASM with the original Sierra. It is not a fault in \
             your program.",
        ),
        ("OBL-COMPLETE", "The compiler has no proof rule for these operations."),
    ];
    TEXTS.iter().find(|(key, _)| reason.contains(key)).map(|&(_, text)| text)
}

/// The same text without the sentence that the program has no fault.
pub(super) fn without_excuse(text: &'static str) -> &'static str {
    text.split_once(" It is not a fault in your ").map_or(text, |(before, _)| before)
}
