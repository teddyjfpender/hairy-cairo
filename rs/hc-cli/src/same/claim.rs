//! What the checker can prove about two entry points, and the name of each answer. A proof that leaves
//! something out has another name, because it says less. The user asks for it.

use serde_json::Value;

use super::Options;

/// The claim without anything left out.
pub(super) const SAME: &str = "same";
const READS: &str = "Same apart from reads means: the same, but the two programs may read other storage, more \
    of it or in another order, and may ask for the execution info at other times. The proof takes it that a \
    storage read succeeds and changes nothing, that its value depends only on the address and on the other system calls \
    before it, and that the execution info stays the same during the call.";
const PANICS: &str = "Same apart from panic data means: the same, but if a call panics, the data of the panic can \
    differ. Both programs panic for the same calls, after the same system calls. A contract or a client that reads the \
    data of the panic can act in another way.";

const GAS: &str = "Same apart from running out of gas means: the same for all calls in which no withdrawal of \
    gas fails. The two versions may ask for gas at other places, so with too little gas one can stop where the \
    other one goes on, or stop with another error. A compiler of another version can move these places.";

/// What a proof leaves out.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Scope {
    reads: bool,
    panics: bool,
    gas: bool,
}

const fn scope(reads: bool, panics: bool, gas: bool) -> Scope {
    Scope { reads, panics, gas }
}

/// All of them. One that leaves out less comes before the ones that leave out more.
pub(super) const ALL: [Scope; 8] = [
    scope(false, false, false),
    scope(false, false, true),
    scope(true, false, false),
    scope(false, true, false),
    scope(true, false, true),
    scope(false, true, true),
    scope(true, true, false),
    scope(true, true, true),
];

impl Scope {
    /// The answer of the checker and of the report.
    pub(super) fn word(self) -> &'static str {
        match (self.reads, self.panics, self.gas) {
            (false, false, false) => SAME,
            (true, false, false) => "same apart from reads",
            (false, true, false) => "same apart from panic data",
            (true, true, false) => "same apart from reads and panic data",
            (false, false, true) => "same apart from running out of gas",
            (true, false, true) => "same apart from reads and running out of gas",
            (false, true, true) => "same apart from panic data and running out of gas",
            (true, true, true) => "same apart from reads, panic data and running out of gas",
        }
    }

    /// What `hc-check sierra-same` wants to hear.
    pub(super) fn arguments(self) -> impl Iterator<Item = &'static str> {
        let words = [
            (self.reads, "steady-reads"),
            (self.panics, "any-panic-data"),
            (self.gas, "enough-gas"),
        ];
        words.into_iter().filter_map(|(is, word)| is.then_some(word))
    }

    /// What can differ, for the row of a table.
    pub(super) fn differs(self) -> String {
        let words = [
            (self.reads, "the storage reads can differ"),
            (self.panics, "the data of a panic can differ"),
            (self.gas, "with too little gas the end can differ"),
        ];
        let words: Vec<_> = words.into_iter().filter_map(|(is, word)| is.then_some(word)).collect();
        if words.is_empty() {
            return "proved".into();
        }
        format!("proved, but {}", words.join(", and "))
    }

    /// The scope of an answer that the checker proved.
    pub(super) fn of(row: &Value) -> Option<Self> {
        ALL.into_iter().find(|scope| row["result"] == scope.word())
    }

    /// The scopes that the user accepts, in the order of `ALL`.
    pub(super) fn wanted(options: &Options) -> impl Iterator<Item = Self> {
        let (reads, panics) = (options.ignore_reads, options.ignore_panic_data);
        let gas = options.ignore_out_of_gas;
        ALL.into_iter().filter(move |scope| {
            (reads || !scope.reads) && (panics || !scope.panics) && (gas || !scope.gas)
        })
    }

    /// The next weaker scope that can cover an obstacle, with the option that asks for it, unless the user has
    /// given this option.
    pub(super) fn weaker(options: &Options, reason: &str) -> Option<(&'static str, Self)> {
        let given =
            scope(options.ignore_reads, options.ignore_panic_data, options.ignore_out_of_gas);
        let reads = ["storage_read_syscall", "get_execution_info"];
        // Two system calls with other names have answers that no proof takes for equal.
        let versions = reason.matches("get_execution_info").count() > 1;
        if !given.gas && reason.contains("withdraw_gas") {
            Some(("--ignore-out-of-gas", Self { gas: true, ..given }))
        } else if !given.reads && !versions && reads.iter().any(|read| reason.contains(read)) {
            Some(("--ignore-reads", Self { reads: true, ..given }))
        } else if !given.panics && reason.starts_with("both panic") {
            Some(("--ignore-panic-data", Self { panics: true, ..given }))
        } else {
            None
        }
    }

    /// The scope of several answers together.
    pub(super) fn and(self, other: Self) -> Self {
        Self {
            reads: self.reads || other.reads,
            panics: self.panics || other.panics,
            gas: self.gas || other.gas,
        }
    }
}

/// The fields of the report that say what a weaker answer means.
pub(super) const MEANINGS: [&str; 3] = [
    "claim_apart_from_reads",
    "claim_apart_from_panic_data",
    "claim_apart_from_running_out_of_gas",
];

/// What the weaker answers mean that the user accepts.
pub(super) fn meanings(
    options: &Options,
) -> impl Iterator<Item = (&'static str, Option<&'static str>)> {
    let texts = [
        options.ignore_reads.then_some(READS),
        options.ignore_panic_data.then_some(PANICS),
        options.ignore_out_of_gas.then_some(GAS),
    ];
    MEANINGS.into_iter().zip(texts)
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn each_scope_has_a_name_of_its_own() {
        for scope in ALL {
            assert_eq!(Scope::of(&json!({ "result": scope.word() })), Some(scope));
        }
        assert_eq!(Scope::of(&json!({ "result": "different" })), None);
        // The name of several answers says all that can differ.
        assert_eq!(ALL[2].and(ALL[3]), ALL[6]);
        assert_eq!(ALL[0].and(ALL[2]), ALL[2]);
        assert_eq!(ALL[1].and(ALL[6]), ALL[7]);
        for (at, scope) in ALL.iter().enumerate() {
            let parts = |scope: &Scope| scope.arguments().count();
            assert!(ALL[at..].iter().all(|later| parts(later) >= parts(scope)));
            assert_eq!(scope.differs() == "proved", parts(scope) == 0);
        }
    }
}
