//! Keep all working files private until verification succeeds. The replay
//! reader derives every filename from the fixed pipeline, never the manifest.

use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail, ensure};
use serde_json::Value;

use crate::exit::No;
use crate::problem;
use crate::scratch::Scratch;

pub(crate) fn absent(path: &Path) -> Result<bool> {
    match path.symlink_metadata() {
        Ok(_) => Ok(false),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(true),
        Err(e) => Err(e.into()),
    }
}

pub(super) fn encode(v: &Value) -> Result<Vec<u8>> {
    let mut bytes = serde_json::to_vec(v)?;
    bytes.push(b'\n');
    Ok(bytes)
}

pub(crate) struct Store {
    scratch: Scratch,
    // A snapshot avoids checking a different set of bytes from the ones hashed.
    supplied: Option<BTreeMap<String, Vec<u8>>>,
    files: BTreeMap<String, Vec<u8>>,
}

impl Store {
    pub(crate) fn open(bundle: &Path, verify: bool) -> Result<Self> {
        let (parent, supplied) = if verify {
            let found = bundle.symlink_metadata();
            let found = found.with_context(|| format!("opening {}", bundle.display()))?;
            ensure!(found.is_dir(), "{} is not the directory of a bundle", bundle.display());
            let mut files = BTreeMap::new();
            for item in bundle.read_dir()? {
                let item = item?;
                let name =
                    item.file_name().into_string().ok().context("invalid bundle filename")?;
                if !item.file_type()?.is_file()
                    || Path::new(&name).extension() != Some(std::ffi::OsStr::new("json"))
                {
                    bail!(No::because(format!("unexpected file in the bundle: {name}")));
                }
                files.insert(name, fs::read(item.path())?);
            }
            (std::env::temp_dir(), Some(files))
        } else {
            if !absent(bundle)? {
                return Err(problem::taken(bundle).into());
            }
            let dst = std::path::absolute(bundle)?;
            (dst.parent().context("missing parent directory")?.canonicalize()?, None)
        };
        let scratch = Scratch::new(&parent)?;
        Ok(Self { scratch, supplied, files: BTreeMap::new() })
    }

    pub(super) fn verifying(&self) -> bool {
        self.supplied.is_some()
    }

    pub(crate) fn supplied(&self, name: &str) -> Option<&[u8]> {
        self.supplied.as_ref()?.get(name).map(Vec::as_slice)
    }

    /// Original snapshot, independent of the files given to subprocesses.
    pub(crate) fn bytes(&self, name: &str) -> Result<&[u8]> {
        self.files.get(name).map(Vec::as_slice).with_context(|| format!("missing {name}"))
    }

    pub(crate) fn path(&self, name: &str) -> PathBuf {
        self.scratch.path(name)
    }

    pub(crate) fn put(&mut self, name: &str, bytes: Vec<u8>) -> Result<()> {
        if let Some(input) = &self.supplied {
            ensure!(input.get(name) == Some(&bytes), "missing or different {name}");
        }
        ensure!(!self.files.contains_key(name), "duplicate output {name}");
        fs::write(self.path(name), &bytes)?;
        self.files.insert(name.to_owned(), bytes);
        Ok(())
    }

    pub(crate) fn json(&mut self, name: &str, v: &Value) -> Result<()> {
        self.put(name, encode(v)?)
    }

    pub(super) fn remove_stage(&mut self, stage: &str) {
        let prefix = format!("{stage}.");
        self.files.retain(|name, _| !name.starts_with(&prefix));
    }

    pub(crate) fn hashes(&self) -> BTreeMap<&str, String> {
        self.files.iter().map(|(name, b)| (name.as_str(), hc_core::sha256_hex(b))).collect()
    }

    pub(crate) fn finish(self, dir: &Path) -> Result<()> {
        if let Some(input) = &self.supplied {
            ensure!(input.keys().eq(self.files.keys()), "unexpected files in bundle");
        } else {
            let publish = self.path("bundle");
            fs::create_dir(&publish)?;
            for (name, bytes) in &self.files {
                ensure!(fs::read(self.path(name))? == *bytes, "stage modified {name}");
                fs::write(publish.join(name), bytes)?;
            }
            ensure!(absent(dir)?, "destination already exists");
            fs::rename(publish, dir).context("publishing checked artifacts")?;
        }
        Ok(())
    }
}
