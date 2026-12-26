//! `--max-increase`: how much dearer a call may become.
//!
//! A call that ends with a panic in both versions can have a limit of its own, `panics=LIMIT`. Without
//! it, the limits hold for these calls too.

use std::fmt;

use anyhow::{Result, bail};

use crate::problem::{Code, Problem};

/// The name of the limit for calls that end with a panic.
const PANICS: &str = "panics";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Amount {
    Gas(i64),
    /// Millionths of the old total.
    Share(i64),
}

/// `1%`, `5000`, or one of them for a single entry point: `Token.transfer=20%`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Limit {
    /// As in `--entry`.
    name: Option<String>,
    amount: Amount,
    /// The amount as the user wrote it.
    text: String,
}

fn amount(text: &str) -> Option<Amount> {
    let digits = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
    let Some(share) = text.strip_suffix('%') else {
        return Some(text).filter(|text| digits(text))?.parse().ok().map(Amount::Gas);
    };
    let (whole, part) = share.split_once('.').unwrap_or((share, "0"));
    if !digits(whole) || !digits(part) || part.len() > 4 {
        return None;
    }
    let part: i64 = format!("{part:0<4}").parse().ok()?;
    whole.parse::<i64>().ok()?.checked_mul(10_000)?.checked_add(part).map(Amount::Share)
}

pub(super) fn limit(text: &str) -> Result<Limit, String> {
    let (name, value) = match text.split_once('=') {
        Some((name, value)) => (Some(name.trim()), value.trim()),
        None => (None, text),
    };
    match amount(value) {
        Some(amount) if name != Some("") => {
            Ok(Limit { name: name.map(str::to_owned), amount, text: value.to_owned() })
        }
        _ => Err(format!(
            "`{text}` is not a limit. Write `5000` for gas, `1%` or `0.25%`, or \
             `Token.transfer=20%` for one entry point, or `panics=20%` for calls that end with a panic"
        )),
    }
}

impl fmt::Display for Limit {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.text)
    }
}

impl Limit {
    pub(super) fn exceeded(&self, old: i64, new: i64) -> bool {
        match self.amount {
            Amount::Gas(gas) => new - old > gas,
            Amount::Share(share) => {
                i128::from(new - old) * 1_000_000 > i128::from(old) * i128::from(share)
            }
        }
    }

    fn is_for_panics(&self) -> bool {
        self.name.as_deref() == Some(PANICS)
    }

    fn is_for(&self, entry: &str) -> bool {
        !self.is_for_panics()
            && self.name.as_ref().is_some_and(|name| {
                entry
                    .strip_suffix(name.as_str())
                    .is_some_and(|rest| rest.is_empty() || rest.ends_with('.'))
            })
    }

    /// The limit of an entry point. A limit with its name comes before the one for all.
    pub(super) fn of<'a>(limits: &'a [Self], entry: &str) -> Option<&'a Self> {
        let own = limits.iter().find(|limit| limit.is_for(entry));
        own.or_else(|| limits.iter().find(|limit| limit.name.is_none()))
    }

    /// The limit of a call that ends with a panic in both versions.
    pub(super) fn of_panics<'a>(limits: &'a [Self], entry: &str) -> Option<&'a Self> {
        limits.iter().find(|limit| limit.is_for_panics()).or_else(|| Self::of(limits, entry))
    }

    /// Two limits for the same calls, or one for no call, are a mistake that a gate must not hide.
    pub(super) fn check(limits: &[Self], entries: &[&str]) -> Result<()> {
        if limits.iter().filter(|limit| limit.name.is_none()).count() > 1 {
            bail!("--max-increase has two limits for all entry points");
        }
        if limits.iter().filter(|limit| limit.is_for_panics()).count() > 1 {
            bail!("--max-increase has two limits for calls that end with a panic");
        }
        for limit in limits {
            let Some(name) = limit.name.as_ref().filter(|_| !limit.is_for_panics()) else {
                continue;
            };
            if !entries.iter().any(|entry| limit.is_for(entry)) {
                return Err(Problem::new(
                    Code::UnknownEntryPoint,
                    format!(
                        "--max-increase names `{name}`, and no compared call has this entry point"
                    ),
                    "use a name from the report without this limit, or remove it",
                )
                .into());
            }
        }
        for entry in entries {
            if limits.iter().filter(|limit| limit.is_for(entry)).count() > 1 {
                bail!("--max-increase has two limits for {entry}");
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_limits() {
        assert_eq!(amount("5000"), Some(Amount::Gas(5000)));
        assert_eq!(amount("1%"), Some(Amount::Share(10_000)));
        assert_eq!(amount("0.25%"), Some(Amount::Share(2500)));
        for wrong in
            ["", "%", "-1", "1.5", "+3", "1.00001%", ".5%", "1.%", "1,5%", "9999999999999999999"]
        {
            assert!(amount(wrong).is_none(), "{wrong}");
        }
        assert!(limit("=1%").is_err() && limit("transfer=").is_err() && limit("transfer").is_err());
    }

    #[test]
    fn compares_with_the_limit() {
        let exceeded = |text: &str, old, new| limit(text).unwrap().exceeded(old, new);
        assert!(!exceeded("1%", 1000, 1010));
        assert!(exceeded("1%", 1000, 1011));
        assert!(!exceeded("0", 1000, 1000));
        assert!(exceeded("0", 1000, 1001));
    }

    #[test]
    fn a_limit_with_a_name_comes_first() {
        let limits = ["1%", "transfer=20%", "Pool.swap=500"].map(|text| limit(text).unwrap());
        let of = |entry: &str| Limit::of(&limits, entry).unwrap().to_string();
        assert_eq!(of("Token.transfer"), "20%");
        assert_eq!(of("Pool.swap"), "500");
        assert_eq!(of("Other.swap"), "1%");
        assert_eq!(of("Token.safe_transfer"), "1%");
        assert_eq!(Limit::of(&limits[1..], "Other.swap"), None);
        assert!(Limit::check(&limits, &["Token.transfer", "Pool.swap"]).is_ok());
        assert!(Limit::check(&limits, &["Pool.swap"]).is_err());
        let panics = ["1%", "panics=0"].map(|text| limit(text).unwrap());
        assert_eq!(Limit::of(&panics, "A.panics").unwrap().to_string(), "1%");
        assert_eq!(Limit::of_panics(&panics, "A.f").unwrap().to_string(), "0");
        assert_eq!(Limit::of_panics(&limits, "Pool.swap").unwrap().to_string(), "500");
        assert!(Limit::check(&panics, &["A.f"]).is_ok());
        for two in [["1%", "2%"], ["swap=1%", "Pool.swap=2%"], ["panics=1%", "panics=2%"]] {
            let two = two.map(|text| limit(text).unwrap());
            assert!(Limit::check(&two, &["Pool.swap"]).is_err());
        }
    }
}
