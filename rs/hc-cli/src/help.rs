//! The overview of `hc --help`. It groups the commands by what a user wants to do.
//!
//! The one line for each command is the one that its own help starts with, so the two never differ.

use std::fmt::Write;

use clap::Command;

const SINGLE_STEPS: &str = "Single steps, for people who need more control";

/// Every command is in one group, and a test names the ones that are missing.
const GROUPS: [(&str, &[&str]); 4] = [
    (
        "Run a program, know what is proved, and what a change does",
        &[
            "run",
            "certify",
            "diff",
            "same",
            "upgrade-check",
            "review",
            "facts",
            "panics",
            "explain",
        ],
    ),
    ("Use less gas", &["gas", "advise", "bound", "optimize", "verify"]),
    ("Work on the compiler", &["op", "rule"]),
    (
        SINGLE_STEPS,
        &[
            "os",
            "build",
            "compile",
            "compile-cairo",
            "compile-closed",
            "verify-closed",
            "closed-witness",
            "assemble-ir",
            "sierra-text",
            "sierra-sections",
            "decode",
            "version",
        ],
    ),
];

const END: &str = "\
Exit codes: 0 yes or complete, 1 no, 2 error, 3 unknown. The single steps use 1 for every error.
";

/// A command with its page, and its common uses. The first one is the shortest that works for most users.
type Examples = (&'static str, &'static str, &'static [(&'static str, &'static str)]);

/// The commands with a report. The tests of this file read each line as a command line.
const EXAMPLES: [Examples; 16] = [
    (
        "run",
        "docs/guide/first-program.md",
        &[
            ("hc run total.cairo", "run the function main"),
            ("hc run shop.cairo --entry price 7 true", "run one function with two values"),
            ("hc run .", "run main of the Scarb project in this directory"),
        ],
    ),
    (
        "certify",
        "docs/guide/README.md",
        &[
            ("hc certify total.cairo", "a program in one file"),
            ("hc certify .", "the Scarb project in this directory"),
            (
                "hc certify target/dev/vault_Vault.contract_class.json",
                "a contract, after `scarb build`",
            ),
        ],
    ),
    (
        "diff",
        "docs/diff.md",
        &[
            ("hc diff old/target/dev new/target/dev", "all contracts of two builds"),
            ("hc diff old.contract_class.json new.contract_class.json", "one contract"),
        ],
    ),
    (
        "same",
        "docs/same.md",
        &[
            ("hc same old/target/dev new/target/dev", "all contracts of two builds"),
            (
                "hc same old.contract_class.json new.contract_class.json --entry deposit",
                "one entry point of one contract",
            ),
        ],
    ),
    (
        "upgrade-check",
        "docs/upgrade-check.md",
        &[
            ("hc upgrade-check deployed-version new-version", "two directories with a Scarb.toml"),
            ("hc upgrade-check deployed-version new-version --only Vault", "one contract"),
        ],
    ),
    (
        "review",
        "docs/guide/review-a-pull-request.md",
        &[
            ("hc review old new", "two Scarb projects, after `scarb --release build` in both"),
            ("hc review old new --markdown page.md", "also a page for the pull request"),
        ],
    ),
    (
        "facts",
        "docs/facts.md",
        &[
            ("hc facts target/dev", "all contracts, after `scarb build`"),
            (
                "hc facts target/dev/vault_Vault.contract_class.json --entry deposit",
                "one entry point",
            ),
        ],
    ),
    (
        "panics",
        "docs/facts.md#panics",
        &[
            ("hc panics target/dev", "all contracts, after `scarb build`"),
            (
                "hc panics target/dev/vault_Vault.contract_class.json --entry deposit",
                "one entry point",
            ),
        ],
    ),
    (
        "gas",
        "docs/gas.md",
        &[
            ("hc gas --run", "run the tests of this package, and show their gas"),
            ("hc gas --entry deposit", "one entry point, from the saved run"),
            ("hc gas diff ../old . --run", "compare with another version"),
        ],
    ),
    (
        "gas diff",
        "docs/gas.md",
        &[
            ("hc gas diff ../old . --run", "run the tests of both versions, and compare"),
            ("hc gas diff ../old . --max-increase 1%", "fail if a call costs more"),
        ],
    ),
    (
        "advise",
        "docs/advise.md",
        &[
            ("hc advise --run", "run the tests of this package, and propose patches"),
            ("hc advise --patches patches", "write the patches into a new directory"),
            ("hc advise --measure --limit 3", "try three patches. This runs the tests for each"),
        ],
    ),
    (
        "bound",
        "docs/bound.md",
        &[
            ("hc bound target/dev/vault_Vault.contract_class.json", "all entry points"),
            (
                "hc bound target/dev/vault_Vault.contract_class.json --entry deposit --max 500000",
                "fail if a limit is higher",
            ),
        ],
    ),
    (
        "optimize",
        "docs/guide/optimize.md",
        &[
            (
                "hc optimize target/dev/vault_Vault.contract_class.json --contract -o cheaper",
                "a contract",
            ),
            (
                "hc optimize total.cairo --no-gas -o cheaper",
                "a program that you run without a gas counter",
            ),
        ],
    ),
    (
        "verify",
        "docs/guide/optimize.md",
        &[
            (
                "hc verify cheaper --against target/dev/vault_Vault.contract_class.json --contract",
                "a contract",
            ),
            ("hc verify cheaper --against total.cairo --no-gas", "with the option of hc optimize"),
        ],
    ),
    (
        "op",
        "docs/operation-workbench.md",
        &[("hc op conformance/operations/recreated.sierra-ops", "operations of this repository")],
    ),
    (
        "rule",
        "docs/optimization-lab.md",
        &[(
            "hc rule conformance/rules/samples.rules --on lab.sierra.json",
            "rules of this repository on one program",
        )],
    ),
];

/// The names of all commands.
pub(crate) fn names() -> impl Iterator<Item = &'static str> {
    GROUPS.iter().flat_map(|(_, names)| names.iter().copied())
}

pub(crate) fn is_command(name: &str) -> bool {
    names().any(|known| known == name) || name == "gas diff"
}

/// The command with this name, if it has a report.
pub(crate) fn reporting(name: &str) -> Option<&'static str> {
    EXAMPLES.iter().map(|(command, ..)| *command).find(|command| *command == name)
}

/// The most common use of a command, for the kind of file that the arguments name.
pub(crate) fn example(command: &str, arguments: &[String]) -> Option<&'static str> {
    let (.., lines) = EXAMPLES.iter().find(|(name, ..)| *name == command)?;
    let same = |line: &&(&str, &str)| {
        let ends = [".cairo", crate::same::SUFFIX];
        ends.iter().any(|end| line.0.contains(end) && arguments.iter().any(|a| a.ends_with(end)))
    };
    Some(lines.iter().find(same).unwrap_or(&lines[0]).0)
}

/// The end of the help of a command.
fn examples((command, page, lines): &Examples) -> String {
    let mut out = String::from("Examples:\n");
    for (line, what) in *lines {
        let _ = writeln!(out, "  {line}\n      {what}");
    }
    if matches!(*command, "optimize" | "verify") {
        out += "\nChoose one of --contract, --no-gas and --preserve-gas. ";
        let _ = write!(out, "{page} says which.");
    } else {
        let _ = write!(out, "\nMore: {page}");
    }
    out
}

fn overview(command: &Command) -> String {
    let mut out = String::from(
        "hc checks, compares and improves programs for Cairo 2.22.0. It is experimental, and not audited.\n\
         Usage: hc COMMAND [OPTIONS]. `hc COMMAND --help` has options and examples. See docs/guide.\n",
    );
    for (title, names) in GROUPS {
        let _ = writeln!(out, "\n{title}:");
        if title == SINGLE_STEPS {
            for row in names.chunks(6) {
                let _ = writeln!(out, "  {}", row.join(", "));
            }
            continue;
        }
        for name in names {
            let about = command.find_subcommand(name).and_then(Command::get_about);
            let about = about.map(ToString::to_string).unwrap_or_default();
            let _ = writeln!(out, "  {name:<13} {about}");
        }
    }
    out + "\n" + END
}

/// The command line with the grouped overview as its help.
pub(crate) fn grouped(command: Command) -> Command {
    let text = overview(&command);
    let mut command = command.override_help(text);
    for row in EXAMPLES {
        let end = examples(&row);
        command = match row.0.split_once(' ') {
            None => command.mut_subcommand(row.0, |command| command.after_help(end)),
            Some((outer, inner)) => command.mut_subcommand(outer, |command| {
                command.mut_subcommand(inner, |command| command.after_help(end))
            }),
        };
    }
    command
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use clap::{Arg, CommandFactory};

    use super::*;

    /// `hc explain` prints a text for people, and no answer about a program.
    const NO_REPORT: &str = "explain";

    /// The commands with a report. They share their options, exit codes and words.
    fn with_report(command: &Command) -> Vec<&Command> {
        let groups = GROUPS.iter().filter(|(title, _)| *title != SINGLE_STEPS);
        let names = groups.flat_map(|(_, names)| *names).filter(|name| **name != NO_REPORT);
        let mut out: Vec<_> = names.filter_map(|name| command.find_subcommand(name)).collect();
        let nested: Vec<_> = out.iter().flat_map(|command| command.get_subcommands()).collect();
        out.extend(nested);
        out
    }

    #[test]
    fn every_command_has_one_group() {
        let command = crate::Cli::command();
        let listed: Vec<&str> = GROUPS.iter().flat_map(|(_, names)| *names).copied().collect();
        let known: BTreeSet<&str> = command.get_subcommands().map(Command::get_name).collect();
        assert_eq!(listed.iter().copied().collect::<BTreeSet<_>>(), known);
        assert_eq!(listed.len(), known.len());
    }

    #[test]
    fn every_command_with_a_report_has_examples_that_it_accepts() {
        let command = crate::Cli::command();
        let with: BTreeSet<&str> =
            EXAMPLES.iter().map(|(name, ..)| name.split(' ').next_back().unwrap_or(name)).collect();
        let known: BTreeSet<&str> =
            with_report(&command).into_iter().map(Command::get_name).collect();
        assert_eq!(with, known);
        for (name, page, lines) in EXAMPLES {
            for (line, what) in lines {
                assert!(
                    line.starts_with(&format!("hc {}", name.split(' ').next().unwrap_or(name)))
                );
                let words = line.split(' ');
                assert!(crate::Cli::command().try_get_matches_from(words).is_ok(), "{line}");
                assert!(what.len() <= 80, "{what}");
            }
            let file = page.split('#').next().unwrap_or(page);
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
            assert!(root.join(file).is_file(), "{page}");
        }
    }

    #[test]
    fn the_example_fits_the_file() {
        let line = |file: &str| example("optimize", &["optimize".into(), file.into()]);
        assert!(line("a.cairo").is_some_and(|line| line.contains("--no-gas")));
        assert!(line("a.contract_class.json").is_some_and(|line| line.contains("--contract")));
        assert_eq!(example("deploy", &[]), None);
    }

    #[test]
    fn the_overview_is_short() {
        let text = overview(&crate::Cli::command());
        assert!(text.lines().count() <= 30, "{text}");
        for line in text.lines() {
            assert!(line.len() <= 100, "{line}");
        }
    }

    #[test]
    fn an_option_means_the_same_in_every_command() {
        let command = crate::Cli::command();
        let mut seen: BTreeMap<String, (String, String)> = BTreeMap::new();
        // These say in each command what they apply to.
        let free = ["entry", "limit", "inputs", "out", "help", "timeout", "frontend"];
        for command in with_report(&command) {
            for arg in command.get_arguments().filter(|arg| arg.get_long().is_some()) {
                let long = arg.get_long().unwrap_or_default().to_owned();
                let help = arg.get_help().map(ToString::to_string).unwrap_or_default();
                let shape = |arg: &Arg| {
                    let names = arg.get_value_names().unwrap_or_default();
                    let names: Vec<&str> = names.iter().map(clap::builder::Str::as_str).collect();
                    let value = if arg.get_action().takes_values() {
                        names.join(" ")
                    } else {
                        String::new()
                    };
                    format!("{:?} {value}", arg.get_short())
                };
                let help = if free.contains(&long.as_str()) { String::new() } else { help };
                let now = (shape(arg), help);
                let before = seen.entry(long.clone()).or_insert_with(|| now.clone());
                assert_eq!(*before, now, "--{long} of hc {}", command.get_name());
            }
        }
    }

    #[test]
    fn every_command_with_a_report_can_write_json() {
        let command = crate::Cli::command();
        for command in with_report(&command) {
            for option in ["json", "report"] {
                let found = command.get_arguments().any(|arg| arg.get_long() == Some(option));
                assert!(found, "hc {} has no --{option}", command.get_name());
            }
        }
    }

    #[test]
    fn a_value_has_a_readable_name() {
        // With one list, the same kind of value has the same name everywhere.
        let allowed = [
            "FILE",
            "DIR",
            "PATH",
            "SOURCE",
            "NAME",
            "COUNT",
            "SECONDS",
            "NUMBER",
            "GAS",
            "TEXT",
            "VERSION",
            "CLAIM",
            "RULE",
            "RULES",
            "ARGS",
            "NAME=VALUE",
            "SPEC",
            "LIMIT",
        ];
        let command = crate::Cli::command();
        let mut other = BTreeSet::new();
        for command in with_report(&command) {
            let options = command.get_arguments().filter(|arg| !arg.is_positional());
            for arg in options.filter(|arg| arg.get_action().takes_values()) {
                let names = arg.get_value_names().unwrap_or_default().iter();
                let strange = names.filter(|name| !allowed.contains(&name.as_str()));
                other
                    .extend(strange.map(|name| {
                        format!("hc {} --{} {name}", command.get_name(), arg.get_id())
                    }));
            }
        }
        assert!(other.is_empty(), "{other:#?}");
    }
}
