# ERC20Upgradeable of OpenZeppelin Contracts for Cairo

`tools/check_contract_source.py` compares this contract, as written in Cairo, with its compiled class. See
[section 24.8](../../../docs/spec/24-source-to-sierra.md#248-entry-points-of-contracts).

- `packages/` has 25 files of [OpenZeppelin/cairo-contracts](https://github.com/OpenZeppelin/cairo-contracts), unchanged and at
  their places there, from commit `bba6a71b15b2cd9b9a215b145aa49af8a6043a45` (version 4.0.1). These are the files that the checker reads. They
  are not enough to compile the contract.
- The compiled class is [`conformance/openzeppelin-erc20/class.json`](../../openzeppelin-erc20/README.md). The proofs about properties of
  this contract use the same file. That page says how it was built.
- [`LICENSE`](LICENSE) is the MIT License of these files.
