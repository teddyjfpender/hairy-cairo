# ERC20Upgradeable of OpenZeppelin Contracts for Cairo

`tools/check_contract_source.py` compares this contract, as written in Cairo, with its compiled class. See
[section 24.8](../../../docs/spec/24-source-to-sierra.md#248-entry-points-of-contracts).

- `packages/` has 25 files of [OpenZeppelin/cairo-contracts](https://github.com/OpenZeppelin/cairo-contracts), unchanged and at
  their places there, from commit `bba6a71b15b2cd9b9a215b145aa49af8a6043a45` (version 4.0.1). These are the files that the checker reads. They
  are not enough to compile the contract.
- `ERC20Upgradeable.contract_class.json` is the class that Scarb 2.22.0 with Cairo 2.22.0 made from that commit with
  `scarb --release build --ignore-cairo-version -p openzeppelin_presets`. Its class hash is
  `0x02dd4ae358341029b8f2d5a4dee3a36a9ae6a13aecf37a27c98754d57d0f9b3f`.
- [`LICENSE`](LICENSE) is the MIT License of these files.
