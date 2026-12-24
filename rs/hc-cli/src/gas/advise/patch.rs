//! Edits as new file contents and as a patch that `git apply` and `patch -p1` accept.

use std::collections::BTreeMap;
use std::fmt::Write;

use super::cost::Range;
use super::suggest::Edit;

const CONTEXT: usize = 3;

/// Lines of the old text, from the first to before the last, and what replaces them.
struct Block {
    lines: Range,
    text: String,
}

/// Do two sets of edits change the same text? Two new variables can go before one statement.
pub(super) fn overlap(one: &[Edit], two: &[Edit]) -> bool {
    let declares = |edit: &Edit| edit.range.0 == edit.range.1 && edit.text.starts_with("let ");
    one.iter().any(|a| {
        two.iter().any(|b| {
            let apart = a.range.1 < b.range.0
                || b.range.1 < a.range.0
                || (a.range == b.range && declares(a) && declares(b));
            a.file == b.file && !apart && a != b
        })
    })
}

/// A removed statement takes its line with it.
fn whole_line(text: &str, edit: &Edit) -> Range {
    let (start, end) = edit.range;
    let from = text[..start].rfind('\n').map_or(0, |at| at + 1);
    let to = text[end..].find('\n').map_or(text.len(), |at| end + at + 1);
    let blank = |part: &str| part.trim().is_empty();
    if edit.text.is_empty() && blank(&text[from..start]) && blank(&text[end..to]) {
        return (from, to);
    }
    (start, end)
}

/// Edits of one file in order. Two equal edits count once.
fn sorted<'a>(text: &str, edits: &[&'a Edit]) -> Vec<(Range, &'a str)> {
    let mut sorted: Vec<(Range, &str)> =
        edits.iter().map(|edit| (whole_line(text, edit), edit.text.as_str())).collect();
    sorted.sort_by_key(|&(range, _)| range);
    sorted.dedup();
    sorted
}

pub(super) fn by_file(edits: &[Edit]) -> BTreeMap<usize, Vec<&Edit>> {
    let mut files: BTreeMap<usize, Vec<&Edit>> = BTreeMap::new();
    for edit in edits {
        files.entry(edit.file).or_default().push(edit);
    }
    files
}

pub(super) fn apply(text: &str, edits: &[&Edit]) -> String {
    let (mut out, mut at) = (String::with_capacity(text.len()), 0);
    for ((start, end), new) in sorted(text, edits) {
        out.push_str(&text[at..start]);
        out.push_str(new);
        at = end;
    }
    out + &text[at..]
}

/// Lines with their end, as in the file.
fn lines(text: &str) -> Vec<&str> {
    text.split_inclusive('\n').collect()
}

fn blocks(text: &str, edits: &[&Edit]) -> Vec<Block> {
    let starts: Vec<usize> = std::iter::once(0)
        .chain(text.match_indices('\n').map(|(at, _)| at + 1))
        .filter(|&at| at < text.len())
        .collect();
    let line = |at: usize| starts.partition_point(|&start| start <= at) - 1;
    let mut groups: Vec<(Range, Vec<&Edit>)> = Vec::new();
    for &edit in edits {
        let (start, end) = whole_line(text, edit);
        groups.push(((line(start), line(end.saturating_sub(1).max(start)) + 1), vec![edit]));
    }
    groups.sort_by_key(|(lines, _)| *lines);
    let mut merged: Vec<(Range, Vec<&Edit>)> = Vec::new();
    for (lines, edits) in groups {
        match merged.last_mut() {
            Some((last, all)) if lines.0 < last.1 => {
                last.1 = last.1.max(lines.1);
                all.extend(edits);
            }
            _ => merged.push((lines, edits)),
        }
    }
    merged
        .into_iter()
        .map(|(lines, edits)| {
            let from = starts[lines.0];
            let to = starts.get(lines.1).copied().unwrap_or(text.len());
            let tail = text.len() - to;
            let new = apply(text, &edits);
            trim(text, &starts, lines, &new[from..new.len() - tail])
        })
        .collect()
}

/// Leave out lines at the start and the end that stay the same.
fn trim(old: &str, starts: &[usize], (mut from, mut to): Range, new: &str) -> Block {
    let line = |at: usize| &old[starts[at]..starts.get(at + 1).copied().unwrap_or(old.len())];
    let mut new = lines(new);
    while from < to && new.first() == Some(&line(from)) {
        new.remove(0);
        from += 1;
    }
    while from < to && new.last() == Some(&line(to - 1)) {
        new.pop();
        to -= 1;
    }
    Block { lines: (from, to), text: new.concat() }
}

fn write_lines(out: &mut String, sign: char, lines: &[&str]) {
    for line in lines {
        let _ = write!(out, "{sign}{line}");
        if !line.ends_with('\n') {
            out.push_str("\n\\ No newline at end of file\n");
        }
    }
}

/// The changes of one file in the unified format.
pub(super) fn unified(name: &str, text: &str, edits: &[&Edit]) -> String {
    let old = lines(text);
    let mut out = format!("--- a/{name}\n+++ b/{name}\n");
    let mut hunks: Vec<Vec<Block>> = Vec::new();
    for block in blocks(text, edits) {
        match hunks.last_mut() {
            Some(hunk)
                if hunk.last().is_some_and(|last| block.lines.0 <= last.lines.1 + 2 * CONTEXT) =>
            {
                hunk.push(block);
            }
            _ => hunks.push(vec![block]),
        }
    }
    let mut shift = 0_isize;
    for hunk in hunks {
        let from = hunk[0].lines.0.saturating_sub(CONTEXT);
        let to = hunk.last().map_or(from, |last| (last.lines.1 + CONTEXT).min(old.len()));
        let (mut body, mut at, mut new) = (String::new(), from, 0);
        for block in &hunk {
            let added = lines(&block.text);
            write_lines(&mut body, ' ', &old[at..block.lines.0]);
            write_lines(&mut body, '-', &old[block.lines.0..block.lines.1]);
            write_lines(&mut body, '+', &added);
            new += block.lines.0 - at + added.len();
            at = block.lines.1;
        }
        write_lines(&mut body, ' ', &old[at..to]);
        new += to - at;
        let start = from.saturating_add_signed(shift) + 1;
        let _ = writeln!(out, "@@ -{},{} +{start},{new} @@", from + 1, to - from);
        out.push_str(&body);
        shift += new.cast_signed() - (to - from).cast_signed();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edit(range: Range, text: &str) -> Edit {
        Edit { file: 0, range, text: text.into() }
    }

    #[test]
    fn writes_a_patch() {
        let text = "a\nb\nc\nd\ne\n  gone;\ng";
        let edits =
            [edit((2, 2), "new\n"), edit((2, 3), "B"), edit((12, 17), ""), edit((18, 19), "G")];
        let edits: Vec<&Edit> = edits.iter().collect();
        assert_eq!(apply(text, &edits), "a\nnew\nB\nc\nd\ne\nG");
        assert_eq!(
            unified("x.cairo", text, &edits),
            "--- a/x.cairo\n+++ b/x.cairo\n@@ -1,7 +1,7 @@\n a\n-b\n+new\n+B\n c\n d\n e\n-  gone;\n-g\n\
             \\ No newline at end of file\n+G\n\\ No newline at end of file\n"
        );
    }

    #[test]
    fn finds_edits_of_the_same_text() {
        let (a, b, c) = (edit((2, 5), "x"), edit((4, 6), "y"), edit((9, 9), "z"));
        assert!(overlap(std::slice::from_ref(&a), std::slice::from_ref(&b)));
        assert!(!overlap(&[a], std::slice::from_ref(&c)));
        // Two declarations before one statement are fine, and two other insertions have no order.
        let new = [edit((9, 9), "let a = b;\n"), edit((9, 9), "let c = d;\n")];
        assert!(!overlap(&new[..1], &new[1..]));
        assert!(overlap(&new[..1], &[c]));
    }
}
