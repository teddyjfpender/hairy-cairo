//! What a user most probably meant: the closest name to one that nothing has.

use std::path::{Component, Path, PathBuf};

/// Edits between two words: a letter more, less or changed, or two neighbours that changed places.
fn edits(a: &str, b: &str) -> usize {
    let [a, b] = [a, b].map(|word| word.to_lowercase().chars().collect::<Vec<char>>());
    let mut rows = vec![(0..=b.len()).collect::<Vec<usize>>()];
    for i in 1..=a.len() {
        let mut row = vec![i];
        for j in 1..=b.len() {
            let change = rows[i - 1][j - 1] + usize::from(a[i - 1] != b[j - 1]);
            let mut least = change.min(rows[i - 1][j] + 1).min(row[j - 1] + 1);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                least = least.min(rows[i - 2][j - 2] + 1);
            }
            row.push(least);
        }
        rows.push(row);
    }
    rows[a.len()][b.len()]
}

/// The name that is closest to `word`, if one is close enough to be a slip of the hand. A name that
/// only goes on after the word counts too, if it is the only one.
pub(crate) fn nearest<'a>(word: &str, names: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let names: Vec<&str> = names.into_iter().collect();
    let close = names.iter().map(|name| (edits(word, name), *name)).min();
    let most = (word.chars().count() / 3).max(1);
    // Every name of one letter is one edit away from every other one.
    let long = word.chars().count() > 1;
    if let Some((_, name)) = close.filter(|(edits, _)| long && *edits <= most) {
        return Some(name);
    }
    let mut longer = names.into_iter().filter(|name| word.len() > 2 && name.starts_with(word));
    longer.next().filter(|_| longer.next().is_none())
}

/// The closest name of a file. An ending that both names share is no sign that they are close.
fn file(wanted: &str, names: &[String]) -> Option<String> {
    let names = || names.iter().map(String::as_str);
    if let Some(at) = wanted.find('.').filter(|at| *at > 0) {
        let (stem, end) = wanted.split_at(at);
        let same = names().filter_map(|name| name.strip_suffix(end));
        if let Some(name) = nearest(stem, same) {
            return Some(format!("{name}{end}"));
        }
        let others = names().filter(|name| !name.ends_with(end));
        return nearest(wanted, others).map(str::to_owned);
    }
    nearest(wanted, names()).map(str::to_owned)
}

/// A path that exists and differs from `wanted` in a few letters, or in a missing extension. A path that the
/// command line names too is another input, such as the other one of two versions.
pub(crate) fn path(wanted: &Path) -> Option<PathBuf> {
    let given = std::env::args_os().skip(1).filter_map(|word| Path::new(&word).canonicalize().ok());
    path_except(wanted, &given.collect::<Vec<_>>())
}

/// The same without the paths in `given`, which are canonical.
fn path_except(wanted: &Path, given: &[PathBuf]) -> Option<PathBuf> {
    let free = |path: &Path| path.canonicalize().map_or(true, |path| !given.contains(&path));
    let mut found = PathBuf::new();
    for part in wanted.components() {
        let next = found.join(part);
        if next.exists() {
            found = next;
            continue;
        }
        let Component::Normal(part) = part else { return None };
        let part = part.to_str()?;
        let here = if found.as_os_str().is_empty() { Path::new(".") } else { &found };
        let names: Vec<String> = here
            .read_dir()
            .ok()?
            .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
            .filter(|name| !name.starts_with('.') || part.starts_with('.'))
            .filter(|name| free(&found.join(name)))
            .collect();
        found.push(file(part, &names)?);
    }
    (!found.as_os_str().is_empty() && found != wanted && free(&found)).then_some(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_slip_of_the_hand_finds_its_name() {
        let commands = ["optimize", "op", "compile", "run", "certify", "review"];
        for (word, name) in [
            ("optimise", Some("optimize")),
            ("runn", Some("run")),
            ("certfiy", Some("certify")),
            ("opt", Some("op")),
            ("cert", Some("certify")),
            ("deploy", None),
            ("x", None),
        ] {
            assert_eq!(nearest(word, commands), name, "{word}");
        }
        assert_eq!(nearest("mian", ["other", "main"]), Some("main"));
        assert_eq!(nearest("bala", ["balance", "balances"]), None);
    }

    #[test]
    fn a_path_is_corrected_in_each_part() -> std::io::Result<()> {
        let root = std::env::temp_dir().join(format!("hc-near-{}", std::process::id()));
        std::fs::create_dir_all(root.join("target/dev"))?;
        std::fs::write(root.join("target/dev/total.cairo"), "")?;
        let real = Some(root.join("target/dev/total.cairo"));
        for wrong in ["target/dev/total.cario", "tarjet/dev/total.cairo", "target/dev/total"] {
            assert_eq!(path(&root.join(wrong)), real, "{wrong}");
        }
        assert_eq!(path(&root.join("target/dev/shop.cairo")), None);
        std::fs::write(root.join("base.contract_class.json"), "")?;
        assert_eq!(path(&root.join("gone.contract_class.json")), None);
        assert_eq!(
            path(&root.join("bsae.contract_class.json")),
            Some(root.join("base.contract_class.json"))
        );
        // The other version of two is not what the user meant.
        for name in ["proj", "proj2/target"] {
            std::fs::create_dir_all(root.join(name))?;
        }
        let given = [root.join("proj").canonicalize()?];
        assert_eq!(path_except(&root.join("proj3"), &[]), Some(root.join("proj")));
        assert_eq!(path_except(&root.join("proj3"), &given), Some(root.join("proj2")));
        let given = [root.join("proj2/target").canonicalize()?];
        assert_eq!(path_except(&root.join("proj2/tarjet"), &given), None);
        std::fs::remove_dir_all(root)
    }
}
