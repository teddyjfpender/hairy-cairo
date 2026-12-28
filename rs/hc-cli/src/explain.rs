//! `hc explain CODE`: what an error or a word of a report means, and what to do.
//!
//! The text is in the tables of the documentation and nowhere else. This file only finds a row.

use std::fmt::Write;
use std::process::ExitCode;

use crate::exit::ERROR;
use crate::near;
use crate::problem::{self, Code, Problem};
use crate::report;

/// The first page has the codes. The others have the refusals and the words of `hc certify`.
const PAGES: [(&str, &str); 3] = [
    ("docs/errors.md", include_str!("../../../docs/errors.md")),
    ("docs/guide/read-a-report.md", include_str!("../../../docs/guide/read-a-report.md")),
    ("docs/guide/troubleshooting.md", include_str!("../../../docs/guide/troubleshooting.md")),
];
/// A table whose first column has one of these titles explains the words in that column.
const TITLES: [&str; 8] =
    ["Code", "Text", "Message", "Text in the report", "Claim", "Strength", "State", "First line"];
const WIDTH: usize = 96;

#[derive(Debug, clap::Args)]
pub(crate) struct Options {
    /// A code such as `stale-class` or `OBL-COMPLETE`, a claim such as `typed-family`, or a message in
    /// quotes. Without it, the command lists the codes of errors.
    code: Option<String>,
}

/// One row of a table.
struct Row {
    page: &'static str,
    /// The last heading above the table, without the title of the page.
    section: &'static str,
    titles: Vec<&'static str>,
    cells: Vec<&'static str>,
}

/// The cells of a line of a table. A `|` in a code span or after a backslash belongs to the text.
fn cells(line: &'static str) -> Option<Vec<&'static str>> {
    let line = line.strip_prefix('|')?.trim_end().strip_suffix('|')?;
    let (mut out, mut start, mut code, mut before) = (vec![], 0, false, ' ');
    for (at, c) in line.char_indices() {
        match c {
            '`' => code = !code,
            '|' if !code && before != '\\' => {
                out.push(line[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
        before = c;
    }
    out.push(line[start..].trim());
    Some(out)
}

/// The rows that explain something, in the order of the pages.
fn rows() -> Vec<Row> {
    let mut out = vec![];
    for (page, text) in PAGES {
        let (mut section, mut titles) = ("", None);
        for line in text.lines() {
            if let Some(heading) = line.strip_prefix("##") {
                section = heading.trim_start_matches('#').trim();
            }
            let Some(cells) = cells(line) else {
                titles = None;
                continue;
            };
            match &titles {
                None => titles = Some(cells),
                Some(titles) if TITLES.contains(&titles[0]) && !cells[0].starts_with("--") => {
                    out.push(Row { page, section, titles: titles.clone(), cells });
                }
                Some(_) => {}
            }
        }
    }
    out
}

/// The words in the first cell, which stand in code spans.
fn keys(row: &Row) -> impl Iterator<Item = &'static str> {
    row.cells[0].split('`').skip(1).step_by(2)
}

/// Whether the text has the parts of this key in their order. `...` in a key stands for any text.
fn has(text: &str, key: &str) -> bool {
    key.split("...").try_fold(text, |rest, part| Some(rest.split_once(part)?.1)).is_some()
}

/// How well a row fits, or `None`. The whole word is best, then the code at the start of a message
/// together with the row for all codes of its kind, then the longest part.
fn fit(row: &Row, wanted: &str) -> Option<usize> {
    let whole = |key: &str| key.eq_ignore_ascii_case(wanted);
    let code = |key: &str| {
        key.split_once(':').is_some_and(|(code, _)| whole(code))
            || key
                .strip_suffix('*')
                .is_some_and(|start| wanted.starts_with(start) && !wanted.contains([' ', ':']))
    };
    let part = |key: &str| {
        let found = if let Some(start) = key.strip_suffix('*') {
            wanted.split([' ', ':']).any(|word| word.starts_with(start))
        } else {
            // A short word such as `other` is in many messages.
            let long = key.replace("...", "").len() > 6;
            long && (key.contains([' ', '-', '_']) || key.contains("...")) && has(wanted, key)
        };
        found.then_some(key.len())
    };
    if keys(row).any(whole) {
        Some(usize::MAX)
    } else if keys(row).any(code) {
        Some(usize::MAX - 1)
    } else {
        keys(row).filter_map(part).max()
    }
}

/// The rows that fit best.
fn find(wanted: &str) -> Vec<Row> {
    let mut rows: Vec<_> =
        rows().into_iter().filter_map(|row| Some((fit(&row, wanted)?, row))).collect();
    let best = rows.iter().map(|(fit, _)| *fit).max();
    rows.retain(|(fit, _)| Some(*fit) == best);
    rows.into_iter().map(|(_, row)| row).collect()
}

/// A code of a check in a reason, such as `OBL-COMPLETE`, if a page explains it.
pub(crate) fn code_in(reason: &str) -> Option<&str> {
    let part = |c: char| !(c.is_ascii_uppercase() || c.is_ascii_digit() || c == '-');
    let mut words = reason.split(part).map(|word| word.trim_end_matches('-'));
    words.find(|word| {
        ["OBL-", "FE-"].iter().any(|start| word.starts_with(start)) && !find(word).is_empty()
    })
}

/// Where a link of a page leads, from the root of the repository.
fn target(page: &str, link: &str) -> String {
    if link.contains("://") {
        return link.to_owned();
    }
    if link.starts_with('#') {
        return format!("{page}{link}");
    }
    let mut parts: Vec<&str> = page.split('/').collect();
    parts.pop();
    for part in link.split('/') {
        if part == ".." {
            parts.pop();
        } else {
            parts.push(part);
        }
    }
    parts.join("/")
}

/// The text of a cell without the marks for bold text, and with the target of each link in brackets.
fn plain(page: &str, cell: &str) -> String {
    let (mut out, mut rest) = (String::new(), cell);
    while let Some((before, after)) = rest.split_once('[') {
        let link = after.split_once("](").and_then(|(text, after)| {
            let (link, after) = after.split_once(')')?;
            Some((text, link, after))
        });
        let Some((text, link, after)) = link.filter(|(text, ..)| !text.contains('[')) else {
            out += before;
            out.push('[');
            rest = after;
            continue;
        };
        let _ = write!(out, "{before}{text} ({})", target(page, link));
        rest = after;
    }
    (out + rest).replace("**", "").replace("\\|", "|")
}

/// Lines of at most `WIDTH` characters, all but the first with this indentation.
fn wrapped(first: &str, indent: usize, text: &str) -> String {
    let (mut out, mut width) = (first.to_owned(), first.chars().count());
    let mut fresh = true;
    for word in text.split_whitespace() {
        let long = word.chars().count();
        if !fresh && width + 1 + long > WIDTH {
            out += "\n";
            out += &" ".repeat(indent);
            width = indent;
            fresh = true;
        }
        if !fresh {
            out.push(' ');
            width += 1;
        }
        out += word;
        width += long;
        fresh = false;
    }
    out + "\n"
}

fn text(rows: &[Row]) -> String {
    let mut out = String::new();
    for row in rows {
        if !out.is_empty() {
            out.push('\n');
        }
        let _ = writeln!(out, "{}", plain(row.page, row.cells[0]).replace('`', ""));
        for (title, cell) in row.titles.iter().zip(&row.cells).skip(1) {
            if !cell.is_empty() {
                out += &wrapped(&format!("  {title}: "), 4, &plain(row.page, cell));
            }
        }
        let section =
            if row.section.is_empty() { String::new() } else { format!(", {}", row.section) };
        let _ = writeln!(out, "  From {}{section}", row.page);
    }
    out
}

/// The codes of errors, each with its meaning.
fn list() -> String {
    let mut out = String::from("The codes of errors. `hc explain CODE` says what to do.\n\n");
    for row in rows().iter().filter(|row| row.titles[0] == "Code") {
        let code = keys(row).next().unwrap_or_default();
        out += &wrapped(&format!("  {code:<20} "), 23, &plain(row.page, row.cells[1]));
    }
    out + "\nIt also explains a code of a check, such as OBL-COMPLETE, and a claim, such as typed-family.\n"
}

pub(crate) fn run(options: &Options) -> ExitCode {
    let wanted = options.code.as_deref().map(str::trim).filter(|word| !word.is_empty());
    let Some(wanted) = wanted else { return show(&list()) };
    let found = find(wanted);
    if !found.is_empty() {
        return show(&text(&found));
    }
    let all = rows();
    let near = near::nearest(wanted, all.iter().flat_map(keys));
    let next = near.map_or_else(
        || "`hc explain` lists the codes of errors. For another message, search in docs/guide/troubleshooting.md".to_owned(),
        |near| format!("use `hc explain {}`, if you mean this one", crate::process::word(near)),
    );
    let problem = Problem::new(Code::Usage, format!("no page explains {wanted}"), next);
    problem::print("explain", false, ERROR, &problem.into())
}

fn show(text: &str) -> ExitCode {
    match report::show(text) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            problem::print("explain", false, ERROR, &anyhow::Error::new(error).context("writing"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_code_of_an_error_is_explained() {
        for code in Code::ALL {
            // `refused` is a word of a report too, and the error comes first.
            let rows = find(code.name());
            let ours = rows.iter().filter(|row| row.page == PAGES[0].0);
            assert_eq!((ours.count(), rows[0].page), (1, PAGES[0].0), "{}", code.name());
            assert_eq!(rows[0].cells.len(), 3, "{}", code.name());
        }
        assert_eq!(rows().iter().filter(|row| row.titles[0] == "Code").count(), Code::ALL.len());
    }

    #[test]
    fn a_word_finds_its_most_exact_row() {
        let first = |word: &str| find(word).first().map(|row| row.cells[0]);
        assert_eq!(first("OBL-COMPLETE"), Some("`OBL-COMPLETE`"));
        assert_eq!(first("obl-complete"), Some("`OBL-COMPLETE`"));
        assert_eq!(first("FE-SYN-3"), Some("`FE-SYN-*`"));
        assert_eq!(first("FE-SEM-1: unresolved identifier y"), Some("`FE-SEM-1`"));
        assert!(first("OBL-SRC-NAMES").is_some_and(|cell| cell == "`OBL-SRC-NAMES`"));
        assert!(!find("typed-family").is_empty());
        assert!(find("nothing like that").is_empty());
        assert_eq!(
            code_in("refused at Scarb project: OBL-PROJECT-PLUGIN: x"),
            Some("OBL-PROJECT-PLUGIN")
        );
        assert_eq!(code_in("no code at all"), None);
    }

    #[test]
    fn a_part_of_a_message_finds_its_row() {
        let all = |word: &str| find(word).iter().map(|row| row.cells[0]).collect::<Vec<_>>();
        assert_eq!(all("E3001"), ["`E3001: use after move`"]);
        assert_eq!(all("FE-SYN-6"), ["`FE-SYN-*`", "`FE-SYN-6: the file ... does not exist`"]);
        assert_eq!(all("FE-SYN-6: the file x.cairo does not exist"), all("FE-SYN-6")[1..]);
        assert_eq!(all("NOT CERTIFIED"), ["`NOT CERTIFIED`"]);
        assert_eq!(all("CERTIFIED").len(), 2);
        assert_eq!(all("CERTIFIED: Cairo source to CASM (exact)").len(), 1);
        assert_eq!(
            all("the required claim typed was not reached"),
            ["`the required claim ... was not reached`"]
        );
        assert!(has("a b c", "a ... c") && !has("c b a", "a ... c"));
    }

    /// `hc explain` prints one row, so no cell can lean on the row above it.
    #[test]
    fn every_row_stands_on_its_own() {
        for row in rows() {
            for cell in &row.cells {
                let leans = cell.starts_with("The same")
                    && !cell.starts_with("The same results as")
                    || ["As the line", "That other"].iter().any(|start| cell.starts_with(start))
                    || [
                        "line above",
                        "row above",
                        "this table",
                        "Do the same",
                        "[above]",
                        "[below]",
                    ]
                    .iter()
                    .any(|text| cell.contains(text));
                assert!(!leans, "{}, {}: {cell}", row.page, row.cells[0]);
            }
        }
    }

    #[test]
    fn links_lead_to_files_of_the_repository() {
        assert_eq!(
            plain("docs/guide/a.md", "**See** [x](../b.md#c), [y](#z) or `[1]`"),
            "See x (docs/b.md#c), y (docs/guide/a.md#z) or `[1]`"
        );
        assert_eq!(cells("| `a|b` | c \\| d |"), Some(vec!["`a|b`", "c \\| d"]));
    }
}
