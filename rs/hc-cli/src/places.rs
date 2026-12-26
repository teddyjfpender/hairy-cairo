//! The setting that puts source places into a class, for the profile that built the class.

use std::path::Path;

/// The Scarb profile that built a class: `dev` for `target/dev/app.contract_class.json`.
pub(crate) fn profile(class: &Path) -> Option<String> {
    let mut parts = class.parent()?.iter().rev();
    let name = parts.next()?.to_str()?;
    (parts.next()? == "target").then(|| name.to_owned())
}

/// The lines for `Scarb.toml`. They change only debug data.
pub(crate) fn setting(class: &Path) -> String {
    let profile = profile(class).unwrap_or_else(|| "dev".into());
    format!("[profile.{profile}.cairo]\nunstable-add-statements-code-locations-debug-info = true")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_setting_is_for_the_profile_of_the_class() {
        let shown = |path: &str| setting(Path::new(path));
        assert!(
            shown("a/target/release/x.contract_class.json")
                .starts_with("[profile.release.cairo]\n")
        );
        assert!(shown("x.contract_class.json").starts_with("[profile.dev.cairo]\n"));
        assert_eq!(profile(Path::new("build/release/x.json")), None);
    }
}
