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

/// What a proof leaves out.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Scope {
    reads: bool,
    panics: bool,
}

/// All of them, the strongest first.
pub(super) const ALL: [Scope; 4] = [
    Scope { reads: false, panics: false },
    Scope { reads: true, panics: false },
    Scope { reads: false, panics: true },
    Scope { reads: true, panics: true },
];

impl Scope {
    /// The answer of the checker and of the report.
    pub(super) fn word(self) -> &'static str {
        match (self.reads, self.panics) {
            (false, false) => SAME,
            (true, false) => "same apart from reads",
            (false, true) => "same apart from panic data",
            (true, true) => "same apart from reads and panic data",
        }
    }

    /// What `hc-check sierra-same` wants to hear.
    pub(super) fn arguments(self) -> impl Iterator<Item = &'static str> {
        let words = [(self.reads, "steady-reads"), (self.panics, "any-panic-data")];
        words.into_iter().filter_map(|(is, word)| is.then_some(word))
    }

    /// What can differ, for the row of a table.
    pub(super) fn differs(self) -> &'static str {
        match (self.reads, self.panics) {
            (false, false) => "proved",
            (true, false) => "proved, but the storage reads can differ",
            (false, true) => "proved, but the data of a panic can differ",
            (true, true) => "proved, but the storage reads and the data of a panic can differ",
        }
    }

    /// The scope of an answer that the checker proved.
    pub(super) fn of(row: &Value) -> Option<Self> {
        ALL.into_iter().find(|scope| row["result"] == scope.word())
    }

    /// The scopes that the user accepts, the strongest first.
    pub(super) fn wanted(options: &Options) -> impl Iterator<Item = Self> {
        let (reads, panics) = (options.ignore_reads, options.ignore_panic_data);
        ALL.into_iter().filter(move |scope| (reads || !scope.reads) && (panics || !scope.panics))
    }

    /// The next weaker scope that can cover an obstacle, with the option that asks for it, unless the user has
    /// given this option.
    pub(super) fn weaker(options: &Options, reason: &str) -> Option<(&'static str, Self)> {
        let given = Self { reads: options.ignore_reads, panics: options.ignore_panic_data };
        let reads = ["storage_read_syscall", "get_execution_info"];
        if !given.reads && reads.iter().any(|read| reason.contains(read)) {
            Some(("--ignore-reads", Self { reads: true, ..given }))
        } else if !given.panics && reason.starts_with("both panic") {
            Some(("--ignore-panic-data", Self { panics: true, ..given }))
        } else {
            None
        }
    }

    /// The scope of several answers together.
    pub(super) fn and(self, other: Self) -> Self {
        Self { reads: self.reads || other.reads, panics: self.panics || other.panics }
    }
}

/// What the weaker answers mean that the user accepts.
pub(super) fn meanings(options: &Options) -> [(&'static str, Option<&'static str>); 2] {
    [
        ("claim_apart_from_reads", options.ignore_reads.then_some(READS)),
        ("claim_apart_from_panic_data", options.ignore_panic_data.then_some(PANICS)),
    ]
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
        assert_eq!(ALL[1].and(ALL[2]), ALL[3]);
        assert_eq!(ALL[0].and(ALL[2]), ALL[2]);
    }
}
