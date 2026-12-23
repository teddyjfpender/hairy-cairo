//! The described signatures as goals in Lean (ADR 0051).

use std::fs;
use std::path::Path;

use anyhow::{Context, Result, anyhow};
use hc_compile::describe::{Descriptions, TEXT, goals};

/// The definitions go between these lines. The text around them belongs to the Lean file.
const BEGIN: &str = "-- begin generated\n";
const END: &str = "-- end generated\n";

/// The module with new definitions between its two marks.
fn fill(module: &str, definitions: &str) -> Result<String> {
    let (head, rest) = module.split_once(BEGIN).ok_or_else(|| anyhow!("no `{}`", BEGIN.trim()))?;
    let (_, tail) = rest.split_once(END).ok_or_else(|| anyhow!("no `{}`", END.trim()))?;
    Ok(format!("{head}{BEGIN}{definitions}{END}{tail}"))
}

/// Writes the module, or compares the committed one with the descriptions.
pub fn run(lean: &Path, check: bool) -> Result<usize> {
    let descriptions = Descriptions::read(TEXT).map_err(|e| anyhow!(e))?;
    let total = descriptions.ids().count();
    let (definitions, missing) = goals(&descriptions);
    println!("{} of {total} operations have a goal in Lean", total - missing.len());
    let committed =
        fs::read_to_string(lean).with_context(|| format!("reading {}", lean.display()))?;
    let text = fill(&committed, &definitions).with_context(|| lean.display().to_string())?;
    if !check {
        fs::write(lean, text).with_context(|| format!("writing {}", lean.display()))?;
        return Ok(0);
    }
    if committed == text {
        return Ok(0);
    }
    let line = committed.lines().zip(text.lines()).take_while(|(a, b)| a == b).count() + 1;
    eprintln!(
        "{}:{line}: differs from the descriptions; run `make described-goals`",
        lean.display()
    );
    Ok(1)
}

#[cfg(test)]
mod tests {
    use super::fill;

    #[test]
    fn only_the_marked_part_changes() {
        let module = "import A\n-- begin generated\nold\n-- end generated\nend\n";
        let new = "import A\n-- begin generated\nnew\n-- end generated\nend\n";
        assert_eq!(fill(module, "new\n").unwrap(), new);
        assert!(fill("import A\n", "new\n").is_err());
        assert!(fill("-- begin generated\n", "new\n").is_err());
    }
}
