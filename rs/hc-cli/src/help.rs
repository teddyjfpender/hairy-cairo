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
        &["run", "certify", "diff", "same", "upgrade-check", "review", "facts", "panics"],
    ),
    (
        "Use less gas",
        &["gas", "advise", "bound", "optimize", "tune", "explore", "campaign", "verify"],
    ),
    ("Work on the compiler", &["op", "rule"]),
    (
        SINGLE_STEPS,
        &[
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
`hc COMMAND --help` lists the options. Which command? See docs/guide/README.md in the repository.
";

fn overview(command: &Command) -> String {
    let mut out = String::from(
        "hc checks, compares and improves programs for Cairo 2.22.0. It is experimental, and not audited.\n\
         Usage: hc COMMAND [OPTIONS]\n",
    );
    for (title, names) in GROUPS {
        if title != SINGLE_STEPS && title != GROUPS[0].0 {
            out.push('\n');
        }
        let _ = writeln!(out, "{title}:");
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
    out + END
}

/// The command line with the grouped overview as its help.
pub(crate) fn grouped(command: Command) -> Command {
    let text = overview(&command);
    command.override_help(text)
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use clap::{Arg, CommandFactory};

    use super::*;

    /// The commands with a report. They share their options, exit codes and words.
    fn reporting(command: &Command) -> Vec<&Command> {
        let groups = GROUPS.iter().filter(|(title, _)| *title != SINGLE_STEPS);
        let names = groups.flat_map(|(_, names)| *names);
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
        for command in reporting(&command) {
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
        for command in reporting(&command) {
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
        for command in reporting(&command) {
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
