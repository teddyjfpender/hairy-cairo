"""Supplementary entry-point scenarios for release classes in bench/ecosystem/outputs.jsonl."""


def workloads(step, text) -> dict:
    # Short Cairo strings are single big-endian felts. ByteArray values use text().
    def short(s):
        return "0x" + s.encode("ascii").hex()

    # Provable-Games/number-guess, contracts/packages/number_guess/src/number_guess.cairo.
    # The configuration and objective registries are public and start empty. These
    # entry points don't require the external token dispatcher used during play.
    challenge = text("Expert") + text("Find the number in at most twelve guesses.")
    goal = text("Fast") + text("Succeed within five guesses")
    number_guess = [
        step("settings_count", [], [0]),
        step("create_settings", challenge + [10, 4095, 12], [1]),
        step("create_settings", text("Easy") + text("Practice") + [1, 9, 4], [2]),
        step("settings_count", [], [2]),
        step("settings_exist_batch", [4, 2, 3, 1, 0], [4, 1, 0, 1, 0]),
        step("settings_details", [1], challenge + [
            3, short("Range Min"), short("10"), short("Range Max"), short("4095"),
            short("Max Attempts"), short("12"),
        ]),
        step("create_objective", goal + [2, 5], [1]),
        step("objectives_count", [], [1]),
        step("objective_exists_batch", [2, 1, 2], [2, 1, 0]),
        step("objectives_details", [1], goal + [
            2, short("type"), short("WinWithinN"), short("threshold"), short("5"),
        ]),
    ]

    # Provable-Games/golden-token, src/lib.cairo. ERC2981 uses 10,000 basis
    # points. A per-token setting survives changes to the collection default.
    golden_token = [
        step("constructor", text("Golden") + text("GLD") + [11, 101, 22, 500], []),
        step("royalty_info", [7, 0, 12345, 0], [22, 617, 0]),
        step("set_token_royalty", [7, 0, 33, 1250], []),
        step("royalty_info", [7, 0, 12345, 0], [33, 1543, 0]),
        step("transfer_ownership", [44], []),
        step("owner", [], [44]),
        step("set_default_royalty", [55, 250], [], caller=44),
        step("royalty_info", [8, 0, 12345, 0], [55, 308, 0]),
        step("royalty_info", [7, 0, 12345, 0], [33, 1543, 0]),
        step("reset_token_royalty", [7, 0], [], caller=44),
        step("royalty_info", [7, 0, 12345, 0], [55, 308, 0]),
    ]

    # OpenZeppelin/cairo-contracts, packages/presets/src/account.cairo.
    # Public test vector and changed-message case from the Cairo 2.22.0
    # corelib, src/test/ec_test.cairo, test_ecdsa. SRC6 returns 'VALID' or 0.
    message = "0x503f4bea29baee10b22a7f10bdc82dda071c977c1f25b8f3973d34e6b03b2c"
    key = "0x7b7454acbe7845da996377f85eb0892044d75ae95d04d3325a391951f35d2ec"
    signature = [
        2,
        "0xbe96d72eb4f94078192c2e84d5230cde2a70f4b45c8797e2c907acff5060bb",
        "0x677ae6bba6daf00d2631fab14c8acf24be6579f9d9e98f67aa7f2770e57a1f5",
    ]
    account = [
        step("constructor", [key], []),
        step("get_public_key", [], [key]),
        step("is_valid_signature", [message] + signature, [short("VALID")]),
        step("is_valid_signature", [hex(int(message, 16) + 1)] + signature, [0]),
        step("is_valid_signature", [message, 1, signature[1]], [0]),
    ]

    # OpenZeppelin/cairo-contracts, packages/presets/src/erc721.cairo. Two
    # IDs have the same low limb. Only one moves under the operator grant.
    uri = "ipfs://collection/"
    nft = [
        step("constructor", text("Items") + text("ITM") + text(uri)
             + [11, 3, 9, 0, 9, 1, 77, 0, 11], []),
        step("balance_of", [11], [3, 0]),
        step("token_uri", [9, 1], text(uri + str((1 << 128) + 9))),
        step("set_approval_for_all", [22, 1], []),
        step("is_approved_for_all", [11, 22], [1]),
        step("transfer_from", [11, 33, 9, 1], [], caller=22),
        step("owner_of", [9, 0], [11]),
        step("owner_of", [9, 1], [33]),
        step("balance_of", [11], [2, 0]),
        step("balance_of", [33], [1, 0]),
        step("set_approval_for_all", [22, 0], []),
        step("is_approved_for_all", [11, 22], [0]),
    ]

    # OpenZeppelin/cairo-contracts, packages/test_common/src/mocks/multisig.cairo
    # and packages/governance/src/multisig/multisig.cairo. The privileged calls
    # start at the wallet's self-call boundary. They do not simulate a vote.
    wallet = 12345
    multisig = [
        step("constructor", [2, 3, 11, 22, 33], []),
        step("get_quorum", [], [2]),
        step("is_signer", [44], [0]),
        step("add_signers", [3, 2, 44, 55], [], caller=wallet),
        step("get_quorum", [], [3]),
        step("is_signer", [44], [1]),
        step("replace_signer", [22, 66], [], caller=wallet),
        step("is_signer", [22], [0]),
        step("is_signer", [66], [1]),
        step("remove_signers", [2, 2, 11, 44], [], caller=wallet),
        step("is_signer", [11], [0]),
        step("is_signer", [44], [0]),
        step("is_signer", [55], [1]),
        step("get_quorum", [], [2]),
    ]

    return {
        "number-guess": ("number_guess::number_guess::NumberGuess", number_guess),
        "golden-token": ("golden_token::golden_token", golden_token),
        "openzeppelin-account": ("openzeppelin_presets::account::AccountUpgradeable", account),
        "openzeppelin-erc721": ("openzeppelin_presets::erc721::ERC721Upgradeable", nft),
        "openzeppelin-multisig": (
            "openzeppelin_test_common::mocks::multisig::MultisigWalletMock", multisig,
        ),
    }
