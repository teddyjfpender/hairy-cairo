//! Locating the Cairo core library that matches the pinned compiler.
//!
//! `make setup` extracts `corelib/` from the matching upstream source archive into
//! a cache outside the repository (see `tools/fetch_corelib.py`). The download that
//! `make dist` builds has its own copy next to the programs.

use std::path::PathBuf;

use anyhow::{Result, bail};

// The release and the default cache must follow the actual compiled
// Cairo dependency.
const ARCHIVE: (&str, &str) = match crate::UPSTREAM_VERSION.as_bytes() {
    b"2.22.0" => (
        "https://github.com/starkware-libs/cairo/archive/refs/tags/v2.22.0.tar.gz",
        "0654131f07c77329e1664d853852f95b4e7c0d5795149e34135a78c8bd77699d",
    ),
    _ => panic!("pin the matching Cairo source archive"),
};

/// The source archive from which the matching corelib is extracted.
pub const CORELIB_ARCHIVE_URL: &str = ARCHIVE.0;
/// SHA-256 of the archive verified by `tools/fetch_corelib.py`.
pub const CORELIB_ARCHIVE_SHA256: &str = ARCHIVE.1;

/// Environment variable that overrides the corelib location (must point at `corelib/src`).
pub const CORELIB_ENV: &str = "HC_CORELIB";

/// Default cache location of the extracted corelib.
pub fn default_corelib() -> Option<PathBuf> {
    let home = std::env::var_os("HOME")?;
    Some(
        PathBuf::from(home)
            .join(format!(".cache/hairy-cairo/cairo-{}/corelib/src", crate::UPSTREAM_VERSION)),
    )
}

/// The copy in the download: `lib/` is next to the directory of this program.
fn shipped_corelib() -> Option<PathBuf> {
    let program = std::env::current_exe().ok()?.canonicalize().ok()?;
    let path = program
        .parent()?
        .parent()?
        .join(format!("lib/cairo-{}/corelib/src", crate::UPSTREAM_VERSION));
    path.is_dir().then_some(path)
}

/// Resolves the corelib `src/` directory: explicit argument, then `HC_CORELIB`, then the copy in the
/// download, then the cache.
pub fn resolve(explicit: Option<PathBuf>) -> Result<PathBuf> {
    let candidate = explicit
        .or_else(|| std::env::var_os(CORELIB_ENV).map(PathBuf::from))
        .or_else(shipped_corelib)
        .or_else(default_corelib);
    match candidate {
        Some(path) if path.join("lib.cairo").is_file() => Ok(path),
        Some(path) => bail!(
            "corelib not found at {} (run `make setup`, or set {CORELIB_ENV} to corelib/src)",
            path.display()
        ),
        None => bail!("cannot locate corelib: set {CORELIB_ENV}"),
    }
}
