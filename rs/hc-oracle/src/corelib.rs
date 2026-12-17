//! Locating the Cairo core library that matches the pinned compiler.
//!
//! The crates.io packages do not ship `corelib/`, so `make setup` extracts it from the upstream
//! v2.19.6 source archive into a cache outside the repository (see `tools/fetch_corelib.py`).

use std::path::PathBuf;

use anyhow::{Result, bail};

/// Upstream source archive the corelib is extracted from.
pub const CORELIB_ARCHIVE_URL: &str =
    "https://github.com/starkware-libs/cairo/archive/refs/tags/v2.19.6.tar.gz";

/// SHA-256 of [`CORELIB_ARCHIVE_URL`] as downloaded on 2026-12-17 (`shasum -a 256`).
pub const CORELIB_ARCHIVE_SHA256: &str =
    "01ac598df1c936012649a2c59db69a242cd03ca9f282620adcbf9d031eba692e";

/// Environment variable that overrides the corelib location (must point at `corelib/src`).
pub const CORELIB_ENV: &str = "HC_CORELIB";

/// Default cache location of the extracted corelib.
pub fn default_corelib() -> Option<PathBuf> {
    let home = std::env::var_os("HOME")?;
    Some(PathBuf::from(home).join(".cache/hairy-cairo/cairo-2.19.6/corelib/src"))
}

/// Resolves the corelib `src/` directory: explicit argument, then `HC_CORELIB`, then the cache.
pub fn resolve(explicit: Option<PathBuf>) -> Result<PathBuf> {
    let candidate = explicit
        .or_else(|| std::env::var_os(CORELIB_ENV).map(PathBuf::from))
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
