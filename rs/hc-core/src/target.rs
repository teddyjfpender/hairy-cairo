//! Exact compiler profiles for Sierra lowering and verifier metadata.
use std::{fmt, str::FromStr};

/// A version identifies the lowering rules and the cost table together.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CairoTarget {
    /// Legacy profile with Sierra 1.9.
    V2_19_6,
    /// Sierra 1.10 and `enum_match_v2`.
    V2_22_0,
}

impl CairoTarget {
    /// Profile used by an invocation without an explicit version.
    pub const DEFAULT: Self = Self::V2_19_6;

    /// Historical default for unversioned Sierra. Callers with a declared
    /// target must use that profile instead of inferring from libfunc names.
    pub const fn infer(uses_sierra_extensions: bool) -> Self {
        if uses_sierra_extensions { Self::V2_22_0 } else { Self::DEFAULT }
    }

    /// Exact version as accepted by the CLI.
    pub const fn version(self) -> &'static str {
        match self {
            Self::V2_19_6 => "2.19.6",
            Self::V2_22_0 => "2.22.0",
        }
    }

    /// Canonical certificate and wallet identifier.
    pub const fn upstream(self) -> &'static str {
        match self {
            Self::V2_19_6 => "cairo-lang-2.19.6",
            Self::V2_22_0 => "cairo-lang-2.22.0",
        }
    }
}

impl FromStr for CairoTarget {
    type Err = &'static str;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "2.19.6" => Ok(Self::V2_19_6),
            "2.22.0" => Ok(Self::V2_22_0),
            _ => Err("expected Cairo 2.19.6 or 2.22.0"),
        }
    }
}

impl fmt::Display for CairoTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.version())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_profiles_only() {
        for target in [CairoTarget::V2_19_6, CairoTarget::V2_22_0] {
            assert_eq!(target.to_string().parse::<CairoTarget>(), Ok(target));
            assert_eq!(target.upstream(), format!("cairo-lang-{target}"));
        }
        for version in ["", "latest", "2.22", "v2.22.0", "2.23.0-rc.1", " 2.19.6"] {
            assert!(version.parse::<CairoTarget>().is_err());
        }
    }
}
