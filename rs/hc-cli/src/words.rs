//! Names for hashes. The network knows a storage variable, an entry point and an event only by the hash of its
//! name. A word from the ABI, the debug data or the source counts as the name only if it has this hash.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use num_bigint::BigUint;
use serde_json::Value;

use crate::names;

/// The largest distance between the first felt of a value in storage and another one.
pub(crate) const WIDTH: u32 = 255;
/// Longer words are data and no names.
const LONGEST: usize = 256;

/// Storage variables and entry points of common libraries and tokens. A class from the network has no source, and its
/// ABI does not name the variables. A word here that is wrong or missing only leaves a hash without a name.
const COMMON: &str = "\
    ERC20_name ERC20_symbol ERC20_decimals ERC20_total_supply ERC20_balances ERC20_allowances name symbol decimals \
    total_supply balances allowances initial_supply domain_hash permitted_minter \
    Ownable_owner Ownable_pending_owner owner pending_owner Ownable_transfer_ownership_delay \
    AccessControl_role_admin AccessControl_role_member AccessControl_role_grant role_admin role_members \
    SRC5_supported_interfaces Initializable_initialized Pausable_paused paused ReentrancyGuard_entered Nonces_nonces \
    ERC721_name ERC721_symbol ERC721_owners ERC721_balances ERC721_token_approvals ERC721_operator_approvals \
    ERC721_base_uri ERC721_token_uri ERC1155_balances ERC1155_operator_approvals ERC1155_uri ERC4626_asset \
    ERC2981_default_royalty_info ERC2981_token_royalty_info Votes_delegatee Votes_delegate_checkpoints \
    Votes_total_checkpoints TimelockController_timestamps TimelockController_min_delay Governor_proposals \
    Account_public_key EthAccount_public_key signer guardian implementation _implementation _owner admin \
    upgrade_delay impl_activation_time impl_expiration_time finalized initialized reclaim_disabled \
    legacy_role_reclaim_disabled ROLE_GOVERNANCE_ADMIN ROLE_UPGRADE_GOVERNOR ROLE_APP_GOVERNOR \
    ROLE_APP_ROLE_ADMIN ROLE_OPERATOR ROLE_TOKEN_ADMIN ROLE_SECURITY_ADMIN ROLE_SECURITY_AGENT SECURITY_ADMIN SECURITY_AGENT GOVERNANCE_ADMIN UPGRADE_GOVERNOR OPERATOR \
    TOKEN_ADMIN APP_GOVERNOR APP_ROLE_ADMIN DEFAULT_ADMIN_ROLE MINTER_ROLE PAUSER_ROLE UPGRADER_ROLE \
    transfer transfer_from transferFrom approve allowance balance_of balanceOf totalSupply mint burn \
    permissioned_mint permissioned_burn permissionedMint permissionedBurn safe_transfer_from safeTransferFrom \
    safe_batch_transfer_from on_erc721_received onERC721Received on_erc1155_received supports_interface \
    supportsInterface is_valid_signature isValidSignature owner_of ownerOf token_uri tokenURI deposit withdraw \
    redeem upgrade eic_initialize on_receive on_flash_loan locked lock execute __execute__ __validate__ \
    __validate_declare__ __validate_deploy__ get_price get_data_median";

/// Words by their hash.
#[derive(Debug, Default)]
pub(crate) struct Words(BTreeMap<BigUint, String>);

/// Words that a class may use although nothing about it says so.
pub(crate) fn common<'a>() -> impl Iterator<Item = &'a str> {
    COMMON.split_whitespace()
}

/// The identifiers in a text.
fn identifiers(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|word| word.starts_with(|c: char| !c.is_ascii_digit()) && word.len() < LONGEST)
}

/// The identifiers in all names of an ABI.
fn named<'a>(value: &'a Value, out: &mut BTreeSet<&'a str>) {
    match value {
        Value::Array(rows) => rows.iter().for_each(|row| named(row, out)),
        Value::Object(row) => {
            out.extend(row.get("name").and_then(Value::as_str).into_iter().flat_map(identifiers));
            row.values().for_each(|part| named(part, out));
        }
        _ => {}
    }
}

impl Words {
    fn new<'a>(words: impl IntoIterator<Item = &'a str>) -> Self {
        let hash = |word: &str| {
            let hash = names::selector(word);
            BigUint::parse_bytes(hash.trim_start_matches("0x").as_bytes(), 16)
        };
        Self(words.into_iter().filter_map(|word| Some((hash(word)?, word.to_owned()))).collect())
    }

    /// The words of an ABI, of names in the debug data, and of source files on this computer.
    pub(crate) fn of<'a, const N: usize>(
        abis: [&Value; N],
        labels: impl Iterator<Item = &'a str>,
        files: &BTreeSet<PathBuf>,
    ) -> Self {
        let labels: Vec<&str> = labels.collect();
        let texts: Vec<String> =
            files.iter().filter_map(|file| std::fs::read_to_string(file).ok()).collect();
        let mut words = BTreeSet::new();
        for abi in abis {
            named(abi, &mut words);
        }
        words.extend(labels.iter().flat_map(|label| identifiers(label)));
        words.extend(texts.iter().flat_map(|text| identifiers(text)));
        Self::new(words)
    }

    /// The word with this hash.
    pub(crate) fn word(&self, hash: &BigUint) -> Option<&str> {
        self.0.get(hash).map(String::as_str)
    }

    /// The storage variable at an address, and the position in its value.
    pub(crate) fn variable(&self, at: &BigUint) -> Option<(&str, u32)> {
        let (base, name) = self.0.range(..=at).next_back()?;
        let offset = u32::try_from(at - base).ok().filter(|offset| *offset <= WIDTH)?;
        Some((name, offset))
    }
}

#[cfg(test)]
mod tests {
    use serde_json::json;

    use super::*;

    #[test]
    fn only_a_word_with_the_right_hash_is_a_name() {
        let abi =
            json!([{ "type": "struct", "name": "a::Entry", "members": [{ "name": "owner" }] }]);
        let words = Words::of([&abi], ["a::b::<c>::total_2"].into_iter(), &BTreeSet::new());
        let hash = |name: &str| {
            let hash = names::selector(name);
            BigUint::parse_bytes(&hash.as_bytes()[2..], 16).expect("a hash")
        };
        assert_eq!(words.word(&hash("owner")), Some("owner"));
        assert_eq!(words.word(&hash("Entry")), Some("Entry"));
        assert_eq!(words.variable(&(hash("total_2") + 3u8)), Some(("total_2", 3)));
        assert_eq!(words.variable(&(hash("owner") + 256u32)), None);
        assert_eq!(
            (words.word(&hash("supply")), words.variable(&BigUint::from(5u8))),
            (None, None)
        );
    }
}
