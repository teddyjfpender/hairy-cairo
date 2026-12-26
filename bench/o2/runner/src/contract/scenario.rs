//! Decode local call fixtures before execution. Never convert a JSON float to a felt.
use super::*;
use num_bigint::BigUint;

pub(super) fn word(value: &Value, path: &str) -> Result<Felt> {
    if let Some(n) = value.as_u64() {
        return Ok(Felt::from(n));
    }
    ensure!(
        !value.is_number(),
        "{path}: JSON numbers must be unsigned integers fitting u64. Use a quoted decimal or hexadecimal (0x...) string for larger felts"
    );
    let s = value
        .as_str()
        .with_context(|| format!("{path}: expected felt"))?;
    if let Some(name) = s.strip_prefix("selector:") {
        return Ok(selector(name));
    }
    let (digits, radix, negative) = if let Some(hex) = s.strip_prefix("0x") {
        (hex, 16, false)
    } else {
        (s.strip_prefix('-').unwrap_or(s), 10, s.starts_with('-'))
    };
    ensure!(
        !digits.is_empty() && digits.chars().all(|c| c.is_digit(radix)),
        "{path}: expected a decimal or hexadecimal felt"
    );
    let n = BigUint::parse_bytes(digits.as_bytes(), radix)
        .with_context(|| format!("{path}: bad felt"))?;
    ensure!(
        n <= Felt::MAX.to_biguint(),
        "{path}: felt outside the field"
    );
    let magnitude = Felt::from_bytes_be_slice(&n.to_bytes_be());
    Ok(if negative { -magnitude } else { magnitude })
}

fn cells(value: &Value, path: &str) -> Result<Vec<Felt>> {
    value
        .as_array()
        .with_context(|| format!("{path}: expected a list of felts"))?
        .iter()
        .enumerate()
        .map(|(i, value)| word(value, &format!("{path}[{i}]")))
        .collect()
}

pub(super) struct Request {
    pub name: String,
    pub selector: Felt,
    pub address: Felt,
    pub caller: Felt,
    pub timestamp: Felt,
    pub block: Felt,
    pub transaction_hash: Felt,
    pub signature: Vec<Felt>,
    pub calldata: Vec<Felt>,
    pub seed: Vec<(Felt, Felt)>,
    pub budget: usize,
    pub expect: Option<Vec<Felt>>,
    pub status: Option<String>,
    pub isolated: bool,
    pub profile: bool,
}

impl Request {
    pub fn nested(
        &self,
        address: Felt,
        selector: Felt,
        calldata: Vec<Felt>,
        budget: usize,
    ) -> Self {
        Self {
            name: selector.to_string(),
            selector,
            address,
            caller: self.address,
            block: self.block,
            timestamp: self.timestamp,
            transaction_hash: self.transaction_hash,
            signature: self.signature.clone(),
            calldata,
            seed: vec![],
            budget,
            expect: None,
            status: None,
            isolated: false,
            profile: false,
        }
    }

    pub fn execution_context(&self, active: Felt) -> Value {
        json!({
            "format": "o2-execution-context/v1",
            "contract_address": self.address.to_string(),
            "caller_address": self.caller.to_string(),
            "entry_point_selector": active.to_string(),
            "block_number": self.block.to_string(),
            "block_timestamp": self.timestamp.to_string(),
            "transaction_hash": self.transaction_hash.to_string(),
            "signature": self.signature.iter().map(ToString::to_string).collect::<Vec<_>>(),
        })
    }

    pub fn parse(step: &Value, index: usize) -> Result<Self> {
        let path = format!("calls[{index}]");
        let field = |key: &str| -> Result<Felt> {
            step.get(key)
                .map(|v| word(v, &format!("{path}.{key}")))
                .transpose()
                .map(Option::unwrap_or_default)
        };
        let list = |key: &str| -> Result<Option<Vec<Felt>>> {
            step.get(key)
                .map(|v| cells(v, &format!("{path}.{key}")))
                .transpose()
        };
        let mut seed = vec![];
        if let Some(pairs) = step.get("seed") {
            let pairs = pairs
                .as_array()
                .with_context(|| format!("{path}.seed: expected storage pairs"))?;
            for (i, pair) in pairs.iter().enumerate() {
                let at = format!("{path}.seed[{i}]");
                let Some([key, v]) = pair.as_array().map(Vec::as_slice) else {
                    bail!("{at}: expected key, value")
                };
                seed.push((
                    host::storage_key(key, &format!("{at}[0]"))?,
                    word(v, &format!("{at}[1]"))?,
                ));
            }
        }
        let expect = list("expect")?;
        let status = if step["probe_status"] == true {
            ensure!(expect.is_none(), "cannot assert a probe outcome");
            None
        } else {
            Some(
                step.get("status")
                    .and_then(Value::as_str)
                    .unwrap_or("success")
                    .to_owned(),
            )
        };
        let isolated = step["probe_only"] == true;
        ensure!(
            !isolated || (status.is_none() && step.get("gas").is_some()),
            "isolated probes require an explicit budget and probe_status"
        );
        let name = step["name"].as_str().context("missing name")?.to_owned();
        Ok(Self {
            selector: selector(&name),
            name,
            address: field("address")?,
            caller: field("caller")?,
            block: field("block")?,
            timestamp: field("timestamp")?,
            transaction_hash: field("transaction_hash")?,
            signature: list("signature")?.unwrap_or_default(),
            calldata: cells(&step["calldata"], &format!("{path}.calldata"))?,
            seed,
            budget: step
                .get("gas")
                .map(number)
                .transpose()?
                .unwrap_or(1usize << 40),
            expect,
            status,
            isolated,
            profile: step["profile"] == true,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lossless_words() -> Result<()> {
        let limit = u64::MAX;
        assert_eq!(word(&json!(limit), "word")?, Felt::from(limit));
        for n in [u128::from(limit), u128::from(limit) + 1, u128::MAX] {
            assert_eq!(word(&json!(n.to_string()), "word")?, Felt::from(n));
            assert_eq!(word(&json!(format!("0x{n:x}")), "word")?, Felt::from(n));
            let unquoted: Value = serde_json::from_str(&n.to_string())?;
            assert_eq!(word(&unquoted, "word").is_ok(), n <= u128::from(limit));
        }
        let p = Felt::MAX.to_biguint() + 1u32;
        assert!(word(&json!(p.to_string()), "word").is_err());
        assert!(word(&json!(format!("0x{p:x}")), "word").is_err());
        assert_eq!(word(&json!("-1"), "word")?, -Felt::ONE);
        Ok(())
    }

    #[test]
    fn locate_large_numbers() -> Result<()> {
        let big: Value = serde_json::from_str(&u128::MAX.to_string())?;
        for (field, bad, suffix) in [
            ("address", big.clone(), ""),
            ("caller", big.clone(), ""),
            ("calldata", json!([big, 0]), "[0]"),
            ("expect", json!([1, big]), "[1]"),
            ("signature", json!([big]), "[0]"),
            ("seed", json!([[["key", big], 0]]), "[0][0][1]"),
            ("seed", json!([[1, big]]), "[0][1]"),
        ] {
            let mut step = json!({"name":"test", "calldata":[]});
            step[field] = bad;
            let message = Request::parse(&step, 3)
                .err()
                .context("accepted invalid number")?
                .to_string();
            assert!(
                message.starts_with(&format!("calls[3].{field}{suffix}:")),
                "{message}"
            );
            assert!(message.contains("u64") && message.contains("quoted decimal or hexadecimal"));
        }
        Ok(())
    }
}
