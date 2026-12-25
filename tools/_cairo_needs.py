"""Find every construct of a Cairo file that the source reader in Lean does not take.

The reader (spec/HairyCairoSpec/Cairo) stops at its first refusal. This module walks the syntax tree of the
pinned parser (`hc-parse-dump`) and lists all of them. Everything it does not know is an error, so a new
corelib name or syntax form cannot be missed in silence: it has to be given to one piece of work in the
tables below. `tools/source_frontier.py` compares the answer with the reader.

The types here are a light guess from annotations and signatures. They only tell apart methods with one
name, such as `unwrap` of `Option` and of `Result`. If the type is not known, a method that the reader takes for some type
counts as taken. The comparison with the reader finds a wrong guess.
"""
from __future__ import annotations

from collections import namedtuple
import re

Need = namedtuple("Need", "piece detail item")

INTS = {f"{s}{n}" for s in "ui" for n in (8, 16, 32, 64, 128)}
# One line for each piece of work. The key is stable, and the text is for the report.
PIECES = {
    "arrays": "`Array` and `Span`, `array!` and their methods",
    "array-arguments": "arrays and spans as arguments of a function that the claim speaks about",
    "fixed-arrays": "fixed-size arrays",
    "for": "`for` over a range, an array or a span, and iterators",
    "snapshots": "snapshots: `@T`, `@x` and `*x`",
    "moves": "types that do not derive both `Copy` and `Drop`",
    "u256": "`u256`: values, literals, arithmetic and comparison",
    "u512": "`u512` and wide division",
    "consts": "`const` declarations",
    "modules": "`mod`, `pub`, paths and imports of the program's own items",
    "aliases": "type and impl aliases",
    "generics": "generic functions and types, and explicit type arguments",
    "traits": "`trait` and `impl` declarations, methods and operators of user types",
    "attributes": "attributes other than `derive` and one `inline`",
    "patterns": "literal, nested, `|` and `..` patterns, `let`-`else`, `match` on numbers",
    "closures": "closures",
    "extern": "`extern` declarations, `implicits` and `nopanic`",
    "strings": "double-quoted strings, `ByteArray`, `bytes31` and formatting macros",
    "options": "more methods of `Option` and `Result`",
    "integers": "more integer functions of the corelib",
    "bounded": "`BoundedInt` and its helper traits",
    "gas": "functions that read or change the gas counter",
    "boxes": "`Box` and `Nullable`",
    "dictionaries": "`Felt252Dict`",
    "hashes": "Pedersen, Poseidon, Keccak, SHA-2 and BLAKE functions and hash states",
    "curves": "elliptic curve points and signatures",
    "circuits": "circuits and `u96`",
    "qm31": "`qm31` and `m31`",
    "serde": "`Serde`",
    "defaults": "`Default`, `Clone`, `Zero`, `One` and similar traits of the corelib",
    "syscalls": "Starknet types and system calls",
    "contracts": "contract modules: storage, events, components and entry points",
    "testing": "functions that exist only in tests",
    "ref-and-values": "value and `ref` parameters in one function, which only the step to Sierra refuses",
}

# ---------------------------------------------------------------------------------------------------------
# Names. Each one belongs to one piece.

TYPES = {
    "arrays": "Array Span ArrayIter SpanIter ToSpanTrait",
    "u256": "u256", "u512": "u512",
    "strings": "ByteArray bytes31 Formatter ByteSpan Bytes31",
    "boxes": "Box Nullable",
    "dictionaries": "Felt252Dict SquashedFelt252Dict Felt252DictEntry",
    "curves": "EcPoint NonZeroEcPoint EcState EcOp Secp256k1Point Secp256r1Point Signature_",
    "bounded": "BoundedInt UnitInt",
    "qm31": "qm31 m31",
    "for": "Range IntRange RangeIterator",
    "circuits": "u96 CircuitElement CircuitInput CircuitModulus CircuitDefinition U96Guarantee u384 AddInputResult "
                "CircuitData CircuitInputAccumulator MulModGate AddModGate SubModGate InverseGate EvalCircuitResult",
    "hashes": "HashState Blake2sState Blake2sInput Sha256StateHandle PoseidonTrait PedersenTrait",
    "syscalls": "ContractAddress ClassHash StorageAddress StorageBaseAddress EthAddress SyscallResult SystemState System "
                "ExecutionInfo TxInfo BlockInfo ResourceBounds ResourcesBounds Call StorageAccess",
    "contracts": "ContractState ComponentState Storage Event Map StoragePointer LegacyMap StoragePath StorageBase Vec",
    "extern": "RangeCheck Bitwise GasBuiltin Pedersen Poseidon SegmentArena Uninitialized BuiltinCosts never NonZeroPanic "
              "RangeCheck96 AddMod MulMod U128MulGuarantee PanicResult Panic",
    "gas": "GasReserve",
}
METHODS = {
    "arrays": "append append_span len at get pop_front pop_back span is_empty slice multi_pop_front multi_pop_back "
              "pop_front_consume concat",
    "strings": "append_byte append_word byte_array print fmt data to_byte_array byte_at",
    "dictionaries": "insert entry finalize squash into_entries",
    "boxes": "unbox deref as_snapshot match_nullable is_null deref_or",
    "hashes": "update update_with finalize_hash finalize_state",
    "options": "map ok_or ok is_ok is_err err unwrap_err expect_err and_then or_else ok_or_else is_none_or is_some_and "
               "unwrap_or_default unwrap_or_else map_or map_or_else take filter flatten and or xor",
    "for": "into_iter next iter zip collect fold enumerate map_iter sum product count all any find peekable nth last chain "
           "advance_by contains",
    "integers": "checked_add checked_sub checked_mul saturating_add saturating_sub saturating_mul sqrt pow "
                "overflow_wide_mul abs div_rem wide_square",
    "defaults": "clone default is_zero is_non_zero zero one is_one low high to_felt",
    "serde": "serialize deserialize",
    "syscalls": "unwrap_syscall write_syscall",
    "contracts": "emit read write selector address flat register_interface _transfer",
    "curves": "coordinates get_coordinates add_mul finalize_nz new_from_x x y mul add neg sub scalar_mul",
    "circuits": "new_inputs next next_2 done eval get_output",
    "qm31": "unpack",
}
# Functions and items by the last part of their path, or by the last two parts.
ITEMS = {
    "arrays": "ArrayTrait SpanTrait ToSpan ArrayToSpan array_new array_append array_len array_get array_pop_front "
              "array_slice array_snapshot_pop_front array_snapshot_pop_back",
    "fixed-arrays": "FixedSizeArrayTrait SpanTryIntoFixedSizeArray tuple_from_span",
    "for": "IntoIterator Iterator IntoIter FromIterator Peekable iter_range Item RangeTrait",
    "strings": "ByteArrayTrait bytes31_const bytes31_try_from_felt252 bytes31_to_felt252 Bytes31Trait print Display Debug "
               "FormatterTrait Error Write bytes31",
    "options": "OptionTrait ResultTrait",
    "integers": "Sqrt CheckedAdd CheckedSub CheckedMul SaturatingAdd SaturatingSub SaturatingMul Bounded Pow "
                "WideSquare u128_safe_divmod u128_sqrt u128_wide_mul u128_overflowing_add u128_overflowing_sub "
                "u64_wide_mul u64_as_non_zero u128_as_non_zero u128_try_as_non_zero u32_as_non_zero u64_safe_divmod "
                "u32_safe_divmod upcast downcast u128_byte_reverse u16_sqrt u32_sqrt u64_sqrt u8_sqrt u128_to_felt252 "
                "u32_wide_mul u8_wide_mul u16_wide_mul i8_wide_mul OverflowingMul_ gcd lcm egcd inv_mod Oneable Integer "
                "u32_overflowing_add u32_overflowing_sub u8_overflowing_add u64_overflowing_add u64_overflowing_sub "
                "u8_safe_divmod u16_safe_divmod u32_try_from_felt252 u128s_from_felt252 U128sFromFelt252Result MAX MIN "
                "u8_try_from_felt252 u16_try_from_felt252 u64_try_from_felt252 felt252_is_zero is_zero IsZeroResult "
                "i8_diff i128_diff SignedIntegerResult u128_mul_guarantee_verify u128_guarantee_mul u64_to_felt252 "
                "u32_to_felt252 u8_to_felt252 u16_to_felt252 u8_is_zero",
    "u256": "u256_overflowing_add u256_overflow_mul u256_overflow_sub u256_safe_div_rem u256_safe_divmod u256_sqrt "
            "u256_as_non_zero u256_try_as_non_zero u256_from_felt252 u256_inv_mod u256_div_mod_n u256_mul_mod_n "
            "u256_guarantee_inv_mod_n u256_overflowing_sub u256_checked_add u256_is_zero u256_wide_mul u256_wide_sqr "
            "u256_overflowing_mul u256_mul_inv_mod_n",
    "u512": "u512_safe_div_rem_by_u256 u512_safe_divmod_by_u256 u512",
    "gas": "get_available_gas get_unspent_gas withdraw_gas withdraw_gas_all redeposit_gas get_builtin_costs gas_reserve_create "
           "gas_reserve_utilize require_implicit",
    "bounded": "bounded_int constrain trim_min trim_max AddHelper SubHelper MulHelper DivRemHelper ConstrainHelper "
               "bounded_int_add bounded_int_sub bounded_int_mul bounded_int_div_rem bounded_int_constrain "
               "NegateHelper TrimMinHelper TrimMaxHelper BoundedIntTrait is_zero_bounded AddHelperImpl minus_1 upcast_bounded "
               "MinusOneHelper OptionRev nz_ty",
    "boxes": "BoxTrait NullableTrait BoxImpl match_nullable FromNullableResult null nullable_from_box into_box BoxDeref",
    "dictionaries": "Felt252DictTrait Felt252DictEntryTrait SquashedFelt252DictTrait Felt252DictValue felt252_dict_new "
                    "felt252_dict_squash dict_squash",
    "hashes": "pedersen poseidon_hash_span hades_permutation PoseidonTrait PedersenTrait HashStateTrait HashStateExTrait Hash "
              "LegacyHash PoseidonImpl keccak_u256s_le_inputs keccak_u256s_be_inputs cairo_keccak compute_keccak_byte_array "
              "compute_sha256_byte_array compute_sha256_u32_array sha256_process_block_syscall blake2s_compress "
              "blake2s_finalize sha256_state_handle_init sha256_state_handle_digest keccak_syscall selector "
              "sha512_process_block_syscall sha512_state_handle_init sha512_state_handle_digest compute_sha512_u64_array "
              "compute_sha512_byte_array Sha512StateHandle",
    "curves": "EcPointTrait EcStateTrait ec_point_from_x_nz ec_point_new ec_point_new_nz ec_point_unwrap ec_neg ec_point_zero "
              "check_ecdsa_signature recover_public_key Secp256Trait Secp256PointTrait is_signature_entry_valid "
              "is_eth_signature_valid verify_eth_signature signature_from_vrs public_key_point_to_eth_address "
              "is_valid_signature Signature",
    "circuits": "CircuitElement CircuitInput circuit_add circuit_sub circuit_mul circuit_inverse EvalCircuitTrait "
                "CircuitOutputsTrait CircuitInputs AddInputResultTrait CircuitModulus circuit u384 u96 CircuitData",
    "qm31": "QM31Trait qm31_const qm31 m31 m31_ops QM31Impl",
    "defaults": "Default Zero One Zeroable Clone TupleSize0Default Destruct PanicDestruct Into TryInto Felt252TryIntoU128 "
                "Add Sub Mul Div Rem Neg Not BitAnd BitOr BitXor PartialOrd PartialEq Index IndexView AddAssign SubAssign "
                "MulAssign Deref DerefMut Copy Drop min max minmax cmp swap replace internal",
    "serde": "Serde",
    "syscalls": "SyscallResultTrait ContractAddress ClassHash StorageAddress StorageBaseAddress EthAddress SyscallResult "
                "get_caller_address get_contract_address get_block_info get_block_timestamp get_block_number get_tx_info "
                "get_execution_info contract_address_const class_hash_const storage_address_from_base "
                "storage_address_from_base_and_offset storage_base_address_const storage_base_address_from_felt252 "
                "storage_read_syscall storage_write_syscall storage_address_to_felt252 storage_address_try_from_felt252 "
                "get_execution_info_v2_syscall get_execution_info_v3_syscall ExecutionInfo TxInfo BlockInfo VALIDATED Call "
                "Secp256k1Point Secp256r1Point contract_address_to_felt252 class_hash_to_felt252 "
                "contract_address_try_from_felt252 class_hash_try_from_felt252 storage_address_from_felt252 "
                "get_sequencer_address ResourcesBounds SyscallError",
    "testing": "cheatcode set_block_number set_block_timestamp set_caller_address set_contract_address pop_log "
               "set_nonce set_transaction_hash get_available_gas_test set_account_contract_address set_chain_id "
               "set_sequencer_address set_max_fee set_signature set_version pop_l2_to_l1_message pop_log_raw",
    "attributes": "generate_trait",
}
# Everything below these paths belongs to one piece, unless the name itself is in `ITEMS`.
PREFIXES = [
    ("starknet::testing", "testing"), ("core::testing", "gas"), ("core::gas", "gas"), ("starknet::storage", "contracts"),
    ("starknet::storage_access", "syscalls"), ("starknet::syscalls", "syscalls"), ("starknet::event", "contracts"),
    ("starknet::secp256", "curves"), ("starknet::secp256k1", "curves"), ("starknet::secp256r1", "curves"),
    ("starknet::secp256_trait", "curves"), ("starknet::eth_signature", "curves"), ("starknet::account", "syscalls"),
    ("starknet::contract_address", "syscalls"), ("starknet::class_hash", "syscalls"), ("starknet::info", "syscalls"),
    ("starknet::component", "contracts"), ("core::ec", "curves"), ("core::ecdsa", "curves"), ("core::circuit", "circuits"),
    ("core::qm31", "qm31"), ("core::blake", "hashes"), ("core::keccak", "hashes"), ("core::sha256", "hashes"),
    ("core::sha512", "hashes"), ("core::poseidon", "hashes"), ("core::pedersen", "hashes"), ("core::hash", "hashes"),
    ("core::dict", "dictionaries"), ("core::internal::bounded_int", "bounded"), ("core::fmt", "strings"),
    ("core::byte_array", "strings"), ("core::bytes_31", "strings"), ("core::to_byte_array", "strings"),
    ("core::iter", "for"), ("core::ops::range", "for"), ("core::array", "arrays"), ("core::box", "boxes"),
    ("core::nullable", "boxes"), ("core::serde", "serde"), ("core::option", "options"), ("core::result", "options"),
    ("core::integer", "integers"), ("core::num::traits", "integers"), ("core::math", "integers"),
    ("core::ops", "defaults"), ("core::traits", "defaults"), ("core::zeroable", "defaults"), ("core::cmp", "defaults"),
    ("core::clone", "defaults"), ("core::metaprogramming", "generics"), ("core::debug", "strings"),
    ("core::panics", "strings"), ("core::felt_252", "integers"), ("core::never", "extern"), ("core::internal", "extern"),
    ("starknet", "syscalls"),
]
DERIVES = {"Serde": "serde", "Hash": "hashes", "Debug": "strings", "Default": "defaults", "Clone": "defaults",
           "PartialOrd": "defaults", "Destruct": "dictionaries", "PanicDestruct": "defaults"}
MACROS = {"array": "arrays", "assert": "strings", "panic": "strings", "format": "strings", "print": "strings",
          "println": "strings", "write": "strings", "writeln": "strings", "assert_eq": "strings",
          "assert_ne": "strings", "assert_lt": "strings", "assert_le": "strings", "assert_gt": "strings",
          "assert_ge": "strings", "selector": "syscalls", "component": "contracts", "get_dep_component": "contracts",
          "get_dep_component_mut": "contracts", "hex": "strings"}
ATTRIBUTES = {
    "contracts": "abi external constructor l1_handler event substorage embeddable_as embeddable flat key data nested "
                 "storage starknet starknet::contract starknet::interface starknet::component starknet::storage_node "
                 "starknet::embeddable starknet::sub_pointers",
    "attributes": "feature allow available_gas doc cairofmt cairofmt::skip must_use deprecated unstable cfg internal "
                  "implicit_precedence test should_panic ignore generate_trait",
    "defaults": "default",
}
# What some functions and methods of the corelib return, to follow a chain of calls.
FLOW = {"PedersenTrait::new": ("HashState",), "PoseidonTrait::new": ("HashState",), "EcStateTrait::init": ("EcState",),
        "new_inputs": ("Circuit",), "next": ("Circuit",), "next_2": ("Circuit",), "done": ("Circuit",),
        "eval": ("Result", ("Circuit",)), "squash": ("SquashedFelt252Dict",), "into_entries": ("Array",),
        "ArrayTrait::new": ("Array",)}
READER_TRAITS = {"OverflowingAdd", "OverflowingSub", "OverflowingMul", "WrappingAdd", "WrappingSub", "WrappingMul",
                 "WideMul", "Sqrt"}
# Functions of the corelib that the reader takes, by their path, with their result.
READER_FUNCTIONS = {
    "core::felt252_div": ("felt252",), "core::math::u256_mul_mod_n": ("u256",),
    "core::math::u256_inv_mod": ("Option", ("NonZero", ("u256",))),
    "core::math::u256_div_mod_n": ("Option", ("u256",)),
    "core::integer::u512_safe_div_rem_by_u256": ("()", ("u512",), ("u256",)),
}
READER_IMPORTS = {*READER_FUNCTIONS, "core::integer::u512", *(f"core::num::traits::{x}" for x in READER_TRAITS)}
READER_METHODS = {"overflowing_add", "overflowing_sub", "overflowing_mul", "wrapping_add", "wrapping_sub",
                  "wrapping_mul", "wide_mul", "sqrt", "into", "try_into"}
METHOD_TRAITS = {f"{a}_{b}": f"{a.title()}{b.title()}" for a in ("overflowing", "wrapping") for b in ("add", "sub", "mul")}
METHOD_TRAITS |= {"wide_mul": "WideMul", "sqrt": "Sqrt"}
OPTION_METHODS = {"unwrap", "expect", "unwrap_or", "is_some", "is_none"}


def table(rows):
    found = {}
    for piece, names in rows.items():
        for name in names.split():
            found.setdefault(name, piece)
    return found


TYPE_OF, METHOD_OF, ITEM_OF, ATTRIBUTE_OF = map(table, (TYPES, METHODS, ITEMS, ATTRIBUTES))

# ---------------------------------------------------------------------------------------------------------
# The text

TOKEN = re.compile(r"""(?P<space>\s+|//[^\n]*)|(?P<string>"(?:\\.|[^"\\])*")|(?P<chars>'(?:\\.|[^'\\])*'(?:_\w+)?)"""
                   r"""|(?P<word>\w+)|(?P<sym>::|->|=>|==|!=|<=|>=|&&|\|\||\.\.=|\.\.|[-+*/%]=|.)""", re.S)
OPEN, CLOSE = "([{", ")]}"


def tokens(text):
    """Kind, text and position of every token that is not space or a comment."""
    return [(m.lastgroup, m.group(), m.start()) for m in TOKEN.finditer(text) if m.lastgroup != "space"]


def closing(toks, k):
    """The position of the bracket that closes the one at `k`."""
    depth = 0
    for j in range(k, len(toks)):
        if toks[j][0] == "sym":
            depth += (toks[j][1] in OPEN) - (toks[j][1] in CLOSE)
            if depth == 0:
                return j
    raise ValueError("a bracket without its end")


def expanded(text):
    """The text with `m![..]` in an expression as a call `macro__m(..)`, so that the parser reads the arguments."""
    toks, out = tokens(text), list(text)
    for k in range(len(toks) - 2):
        if toks[k][0] == "word" and toks[k + 1][1] == "!" and toks[k + 2][1] in OPEN and toks[k][1] != "component":
            end = closing(toks, k + 2)
            out[toks[k][2]] = "macro__" + out[toks[k][2]]
            out[toks[k + 1][2]] = ""
            out[toks[k + 2][2]], out[toks[end][2]] = "(", ")"
    return "".join(out)


def chunks(text):
    """The texts of the declarations at the top of a file, with their attributes."""
    toks, out, k = tokens(text), [], 0
    while k < len(toks):
        start = k
        while toks[k][1] == "#":
            k = closing(toks, k + 1 if toks[k + 1][1] == "[" else k + 2) + 1
        while toks[k][1] not in ("{", ";"):
            k = closing(toks, k) if toks[k][1] in ("(", "[") else k
            k += 1
        many = toks[k][1] == "{" and any(t[1] == "use" for t in toks[start:k])
        if toks[k][1] == "{":
            k = closing(toks, k)
        if many or k + 1 < len(toks) and toks[k + 1][1] == ";":
            k += 1
        end = toks[k][2] + len(toks[k][1])
        out.append(text[toks[start][2]:end])
        k += 1
    return out


Node = namedtuple("Node", "kind kids")


def tree(dump):
    """The tree of one line of `hc-parse-dump`. Names and literals are strings."""
    stack, k = [Node("", [])], 0
    while k < len(dump):
        c = dump[k]
        if c == " ":
            k += 1
        elif c == "(":
            end = re.compile(r"[ )]").search(dump, k + 1).start()
            node = Node(dump[k + 1:end], [])
            stack[-1].kids.append(node)
            stack.append(node)
            k = end
        elif c == ")":
            stack.pop()
            k += 1
        else:
            if c in "'\"":
                j = k + 1
                while dump[j] != c:
                    # A backslash of the source has two characters here, and the next one is part of the text.
                    j += (4 if dump[j + 2:j + 3] == "\\" else 3) if dump[j] == "\\" and dump[j + 1] == "\\" else 1
                end = re.compile(r"[ )]|$").search(dump, j + 1).start()
            else:
                end = re.compile(r"[ )]|$").search(dump, k).start()
            stack[-1].kids.append(dump[k:end])
            k = end
    [top] = stack[0].kids
    return top


# ---------------------------------------------------------------------------------------------------------
# The walk

LITERAL = re.compile(r"^(0x[0-9a-fA-F_]+?|0o[0-7_]+?|0b[01_]+?|[0-9][0-9_]*?)(?:_(felt252|[ui]\d+|usize))?$")


def mixed_functions(text):
    """The functions with value and `ref` parameters. The dump leaves out `ref`."""
    toks, out = tokens(text), []
    for k in range(len(toks) - 2):
        if toks[k][1] == "fn" and toks[k + 1][0] == "word":
            j = k + 2
            while toks[j][1] != "(":
                j += 1
            end, depth, starts = closing(toks, j), 0, [j + 1]
            for i in range(j + 1, end):
                depth += (toks[i][1] in ("(", "[", "<")) - (toks[i][1] in (")", "]", ">"))
                if toks[i][1] == "," and depth == 0:
                    starts.append(i + 1)
            kinds = {toks[i][1] == "ref" for i in starts if i < end}
            if len(kinds) == 2:
                out.append(toks[k + 1][1])
    return sorted(set(out))


def names_of(path):
    return [x for x in path.kids if isinstance(x, str)]


def dug(node, kind):
    return [x for x in node.kids if isinstance(x, Node) and x.kind == kind]


class File:
    """The needs of one file, item by item."""

    def __init__(self, dump, text):
        self.top = tree(dump)
        self.needs, self.unknown = [], set()
        self.uses, self.types, self.fns, self.own = {}, {}, {}, set()
        self.item, self.generic, self.vars, self.order = "", set(), [{}], []
        self.expected = None
        self.declare(self.top.kids)
        # The dump leaves out `pub`, which the reader does not take.
        toks = tokens(text)
        self.public = any(t[1] == "pub" for t in toks)
        for node in self.top.kids:
            self.order.append(self.name_of(node))
        for k, node in enumerate(self.top.kids):
            self.item = self.order[k]
            self.declaration(node, True)
        self.item = "the file"
        if self.public:
            self.need("modules", "`pub`")
        if any(ord(c) > 127 for c in text):
            self.need("strings", "a byte outside ASCII")

    def clean(self, text):
        """The declarations without a need that name no declaration with one. The reader must take them."""
        parts = chunks(text)
        if len(parts) != len(self.order):
            raise ValueError("the declarations of the text and of the tree differ")
        uses = [node.kind == "ItemUse" for node in self.top.kids]
        bad = {n.item for n in self.needs if n.item != "the file"}
        words = [{t[1] for t in tokens(part)} for part in parts]
        dirty = {k for k, name in enumerate(self.order) if name in bad and not uses[k]}
        while True:
            names = {self.order[k] for k in dirty}
            more = {k for k in range(len(parts)) if k not in dirty and not uses[k] and names & words[k]}
            if not more:
                break
            dirty |= more
        kept = [parts[k] for k in range(len(parts)) if k not in dirty and not uses[k]]
        seen = {t[1] for part in kept for t in tokens(part)}
        imports = {f"core::num::traits::{METHOD_TRAITS[w]}" for w in seen & set(METHOD_TRAITS)}
        imports |= {"::".join(path) for name, path in self.uses.items() if name in seen} & READER_IMPORTS
        return "".join(f"use {x};\n" for x in sorted(imports)) + "\n".join(kept)

    # -- results

    def need(self, piece, detail):
        found = Need(piece, detail, self.item)
        if found not in self.needs:
            self.needs.append(found)

    # -- declarations

    def name_of(self, node):
        if node.kind in ("FunctionWithBody", "ItemExternFunction"):
            return dug(node, "FunctionDeclaration")[0].kids[0]
        words = [x for x in node.kids if isinstance(x, str)]
        return words[0] if words else node.kind

    def declare(self, nodes):
        for node in nodes:
            if node.kind == "ItemUse":
                self.imported(node.kids[-1], [])
                continue
            name = self.name_of(node)
            self.own.add(name)
            if node.kind == "ItemStruct":
                self.types[name] = {m.kids[-2]: m.kids[-1] for m in dug(node, "Member")}
            elif node.kind == "ItemEnum":
                self.types[name] = {}
            elif node.kind in ("FunctionWithBody", "ItemExternFunction"):
                self.fns[name] = self.signature(dug(node, "FunctionDeclaration")[0])[1]
            elif node.kind in ("ItemModule", "ItemImpl", "ItemTrait"):
                self.declare([x for x in node.kids if isinstance(x, Node) and
                              x.kind.startswith(("Item", "FunctionWithBody"))])

    def imported(self, path, before):
        name = path.kids[0] if path.kids and isinstance(path.kids[0], str) else None
        if path.kind == "UsePathSingle":
            self.imported(path.kids[-1], before + [name])
        elif path.kind == "UsePathMulti":
            for kid in path.kids:
                self.imported(kid, before)
        elif path.kind == "UsePathStar":
            self.uses["*"] = before + ["*"]
        else:
            self.uses[path.kids[-1]] = before + [name]

    def signature(self, d):
        params, out = [], None
        for kid in d.kids[1:]:
            if kid.kind == "Param":
                params.append((kid.kids[0], kid.kids[1]))
            elif not kid.kind.startswith("Generic") and kid.kind != "ArgClauseUnnamed":
                out = kid
        return params, out

    def attributes(self, node, own=()):
        """Checks the attributes. Returns the traits that are derived."""
        derived, inline = [], 0
        for a in dug(node, "Attribute"):
            name = "::".join(names_of(a.kids[0]))
            args = [arg.kids[0].kids[0] for arg in dug(a, "Arg") if arg.kids[0].kids]
            if name == "derive" and "derive" in own:
                for arg in args:
                    trait = "::".join(names_of(arg))
                    derived.append(trait)
                    if trait == "starknet::Store" or trait == "starknet::Event":
                        self.need("contracts", f"`derive({trait})`")
                    elif trait not in ("Copy", "Drop", "PartialEq"):
                        if trait not in DERIVES:
                            self.unknown.add(f"derive {trait}")
                        self.need(DERIVES.get(trait, "traits"), f"`derive({trait})`")
            elif name == "inline" and "inline" in own:
                inline += 1
            else:
                if name not in ATTRIBUTE_OF:
                    self.unknown.add(f"attribute {name}")
                self.need(ATTRIBUTE_OF.get(name, "attributes"), f"attribute `{name}`")
        return derived

    def declaration(self, node, top):
        kind = node.kind
        if kind == "ItemUse":
            self.attributes(node)
            self.used(node.kids[-1], [])
        elif kind in ("ItemStruct", "ItemEnum"):
            before = set(self.generic)
            self.generics(node)
            derived = self.attributes(node, ("derive",))
            if not {"Copy", "Drop"} <= set(derived):
                self.need("moves", "a type without `Copy` and `Drop`")
            for m in dug(node, "Member") + dug(node, "Variant"):
                self.attributes(m)
                kids = [x for x in m.kids if not (isinstance(x, Node) and x.kind == "Attribute")]
                if len(kids) > 1:
                    self.type(kids[-1])
            self.generic = before
        elif kind == "FunctionWithBody":
            self.function(node)
        elif kind == "ItemConstant":
            self.attributes(node)
            self.need("consts", "`const` declaration")
            _, of, value = [x for x in node.kids if not (isinstance(x, Node) and x.kind == "Attribute")]
            self.type(of)
            self.expr(value)
        elif kind == "ItemModule":
            attrs = {"::".join(names_of(a.kids[0])) for a in dug(node, "Attribute")}
            self.attributes(node)
            self.need("modules", "`mod` declaration")
            if attrs & {"starknet::contract", "starknet::component"}:
                self.need("contracts", "a contract module")
            for kid in node.kids:
                if isinstance(kid, Node) and kid.kind != "Attribute":
                    self.declaration(kid, False)
        elif kind == "ItemTrait":
            before = set(self.generic) | {"Self"}
            self.need("traits", "`trait` declaration")
            self.attributes(node)
            self.generics(node)
            for kid in node.kids:
                if isinstance(kid, Node) and kid.kind == "TraitItemFunction":
                    self.attributes(kid)
                    self.header(dug(kid, "FunctionDeclaration")[0])
                elif isinstance(kid, Node) and kid.kind.startswith("TraitItem"):
                    self.need("traits", "an associated item")
                    self.generic.add(self.name_of(kid))
            self.generic = before - {"Self"}
        elif kind == "ItemImpl":
            before = set(self.generic)
            self.generic |= {"Self"}
            self.need("traits", "`impl` declaration")
            self.attributes(node)
            self.generics(node)
            for kid in node.kids:
                if isinstance(kid, Node) and kid.kind == "ExprPath":
                    for arg in dug(kid, "GenericArgs"):
                        self.arguments(arg)
                elif isinstance(kid, Node) and kid.kind.startswith(("Item", "FunctionWithBody")):
                    self.declaration(kid, False)
            self.generic = before
        elif kind in ("ItemTypeAlias", "ItemImplAlias"):
            self.attributes(node)
            self.need("aliases", "an alias")
            self.generics(node)
            for kid in node.kids:
                if isinstance(kid, Node) and kid.kind == "ExprPath" and kind == "ItemTypeAlias":
                    self.type(kid)
        elif kind == "ItemExternFunction":
            self.attributes(node)
            self.need("extern", "`extern` declaration")
            self.header(dug(node, "FunctionDeclaration")[0])
        elif kind == "ItemExternType":
            self.need("extern", "`extern` declaration")
        elif kind == "ItemInlineMacro":
            name = names_of(node.kids[0])[-1]
            if name not in MACROS:
                self.unknown.add(f"macro {name}")
            self.need(MACROS.get(name, "strings"), f"macro `{name}!`")
        else:
            self.unknown.add(f"declaration {kind}")

    def generics(self, node):
        for kid in node.kids:
            if isinstance(kid, Node) and kid.kind.startswith("GenericParam"):
                self.need("generics", "a generic declaration")
                if isinstance(kid.kids[0], str):
                    self.generic.add(kid.kids[0])

    def header(self, d):
        self.generics(d)
        params, out = self.signature(d)
        for _, t in params:
            self.type(t)
        if out is not None:
            self.type(out)
        return params, out

    def function(self, node):
        before = set(self.generic)
        inline = [a for a in dug(node, "Attribute") if names_of(a.kids[0]) == ["inline"]]
        if len(dug(node, "Attribute")) > 1 and inline:
            self.need("attributes", "two attributes on a function")
        self.attributes(node, ("inline",))
        d = dug(node, "FunctionDeclaration")[0]
        params, out = self.header(d)
        if any(isinstance(k, Node) and k.kind == "ArgClauseUnnamed" for k in d.kids):
            self.need("extern", "`implicits`")
        self.vars = [{name: self.known(t) for name, t in params}]
        for _, t in params:
            if self.holds_array(t, set()):
                self.need("array-arguments", "an array or a span as an argument")
        self.block(dug(node, "ExprBlock")[0])
        self.generic = before

    def holds_array(self, t, seen):
        if t.kind == "ExprPath":
            words = names_of(t)
            if words[-1] in ("Array", "Span", "ByteArray"):
                return True
            if words[-1] in self.types and words[-1] not in seen:
                return any(self.holds_array(m, seen | {words[-1]}) for m in self.types[words[-1]].values())
        return any(self.holds_array(x, seen) for x in t.kids if isinstance(x, Node))

    # -- names

    def used(self, path, before):
        name = path.kids[0]
        if path.kind == "UsePathSingle":
            self.used(path.kids[-1], before + [name])
        elif path.kind == "UsePathMulti":
            for kid in path.kids:
                self.used(kid, before)
        elif path.kind == "UsePathStar":
            self.import_(before + ["*"])
        else:
            if len(path.kids) > 1:
                self.need("modules", "`use` with `as`")
            self.import_(before + [name])

    def import_(self, words):
        if "::".join(words) in READER_IMPORTS:
            return
        self.need(self.piece_of(words), f"`use {'::'.join(words)}`")

    def piece_of(self, words):
        """The piece of a corelib or Starknet item, or of an item of the program."""
        if words[0] not in ("core", "starknet"):
            return "modules"
        for x in reversed(words[1:]):
            if x in ITEM_OF:
                return ITEM_OF[x]
            if x in TYPE_OF:
                return TYPE_OF[x]
        for prefix, piece in PREFIXES:
            if "::".join(words + [""]).startswith(prefix + "::"):
                return piece
        self.unknown.add(f"item {'::'.join(words)}")
        return "integers"

    def arguments(self, args):
        for a in args.kids:
            kid = a.kids[-1]
            if a.kind == "AssociatedItemConstraint":
                self.need("traits", "an associated item")
            elif isinstance(kid, Node):
                self.type(kid)

    def type(self, t):
        """Checks a type. Values as arguments of a type are numbers."""
        if isinstance(t, str):
            return
        if t.kind == "ExprListParenthesized":
            for kid in t.kids:
                self.type(kid)
        elif t.kind == "ExprParenthesized":
            self.type(t.kids[0])
        elif t.kind == "ExprUnary":
            if t.kids[0] == "@":
                self.need("snapshots", "a snapshot type")
            self.type(t.kids[1])
        elif t.kind == "ExprFixedSizeArray":
            self.need("fixed-arrays", "a fixed-size array type")
            self.type(t.kids[0])
        elif t.kind == "ExprPath":
            words = names_of(t)
            for args in dug(t, "GenericArgs"):
                self.arguments(args)
            name = words[-1]
            if len(words) > 1 and words[0] not in ("Self", "core", "starknet"):
                self.need("modules", "a path in a type")
            if words[0] in self.generic or words[0] == "Self":
                return
            if name in self.own or name in INTS | {"felt252", "bool", "usize", "Option", "Result"}:
                return
            if words in (["NonZero"], ["u256"]) or words == ["u512"] and self.uses.get("u512") == ["core", "integer", "u512"]:
                return
            full = self.uses.get(words[0], words)
            if full is not words:
                full = full + words[1:]
            if full[0] not in ("core", "starknet") and name in TYPE_OF:
                full = ["core", name]
            if full[0] in ("core", "starknet"):
                self.need(self.piece_of(full), f"type `{name}`")
            elif full is not words or "*" in self.uses or words[0] in self.own | {"super", "crate", "self"}:
                self.need("modules", "a type of another module")
            elif name.endswith("Dispatcher"):
                self.need("contracts", "a dispatcher that a plugin makes")
            else:
                self.unknown.add(f"type {name}")
        elif t.kind in ("ExprBlock", "ExprFunctionCall"):
            self.need("generics", "a value as a type argument")
        else:
            self.unknown.add(f"type form {t.kind}")

    # -- light types: ("name", arguments)

    def known(self, t):
        if t is None:
            return ("()",)
        if isinstance(t, str):
            return None
        if t.kind == "ExprListParenthesized":
            return ("()",) + tuple(map(self.known, t.kids))
        if t.kind == "ExprParenthesized":
            return self.known(t.kids[0])
        if t.kind == "ExprUnary":
            return ("@", self.known(t.kids[1]))
        if t.kind == "ExprFixedSizeArray":
            return ("[]", self.known(t.kids[0]))
        if t.kind == "ExprPath":
            args = tuple(self.known(a.kids[-1]) for g in dug(t, "GenericArgs") for a in g.kids)
            name = names_of(t)[-1]
            return ("u32",) if name == "usize" else (name,) + args
        return None

    def lookup(self, name):
        for scope in reversed(self.vars):
            if name in scope:
                return scope[name]
        return None

    def bound(self, name):
        return any(name in scope for scope in self.vars)

    # -- patterns

    def bind(self, p, t, nested):
        """A pattern for a value of type `t`. `nested` allows one enum variant."""
        if isinstance(p, str):
            if p not in ("_",):
                self.need("patterns", "a literal pattern")
            return
        if p.kind in ("PatternIdentifier", "ExprPath"):
            words = names_of(p)
            if p.kind == "ExprPath" and (len(words) > 1 or words[0] in ("None",)):
                if not nested:
                    self.need("patterns", "an enum variant inside another pattern")
                if dug(p, "GenericArgs"):
                    self.need("generics", "explicit type arguments")
                return
            if nested:
                self.need("patterns", "a variable as the pattern of a `match` arm")
            self.vars[-1][words[0]] = t
        elif p.kind == "PatternEnum":
            if not nested:
                self.need("patterns", "an enum variant inside another pattern")
            if dug(p.kids[0], "GenericArgs"):
                self.need("generics", "explicit type arguments")
            name = names_of(p.kids[0])[-1]
            inner = {"Some": 1, "Ok": 1, "Err": 2}.get(name)
            t = t[1] if t and t[0] == "@" else t
            payload = t[inner] if t and inner and len(t) > inner else None
            for kid in p.kids[1:]:
                self.bind(kid, payload, False)
        elif p.kind == "PatternTuple":
            if nested:
                self.need("patterns", "a tuple as the pattern of a `match` arm")
            for k, kid in enumerate(p.kids):
                self.bind(kid, t[k + 1] if t and t[0] == "()" and len(t) > k + 1 else None, False)
        elif p.kind == "PatternStruct":
            if nested:
                self.need("patterns", "a struct as the pattern of a `match` arm")
            name = names_of(p.kids[0])[-1]
            if name not in self.types:
                self.type(p.kids[0])
            members = self.types.get(name, {})
            for kid in p.kids[1:]:
                if isinstance(kid, str) or kid.kind == "PatternIdentifier" or kid.kind == "ExprPath":
                    word = kid if isinstance(kid, str) else names_of(kid)[0]
                    self.vars[-1][word] = self.known(members[word]) if word in members else None
                elif kid.kind == "PatternStructParamWithExpr":
                    word = kid.kids[0]
                    self.bind(kid.kids[1], self.known(members[word]) if word in members else None, False)
                else:
                    self.unknown.add(f"pattern {kid.kind}")
        elif p.kind == "PatternFixedSizeArray":
            self.need("fixed-arrays", "a fixed-size array pattern")
            for kid in p.kids:
                self.bind(kid, None, False)
        elif p.kind in ("ExprUnary",):
            self.need("patterns", "a literal pattern")
        else:
            self.unknown.add(f"pattern {p.kind}")

    # -- expressions. Each function returns the type, if it is known.

    def scoped(self, act):
        self.vars.append({})
        try:
            return act()
        finally:
            self.vars.pop()

    def block(self, node):
        return self.scoped(lambda: self.statements(node.kids))

    def statements(self, kids):
        last = ("()",)
        for node in kids:
            last = ("()",)
            if node.kind == "StatementLet":
                kids_ = [x for x in node.kids if not (isinstance(x, Node) and x.kind == "Attribute")]
                self.attributes(node)
                # The dump has the pattern, the type if there is one, the value and the block of `else`.
                other = None
                if len(kids_) > 2 and isinstance(kids_[-1], Node) and kids_[-1].kind == "ExprBlock" and \
                        self.has_else(kids_):
                    other = kids_.pop()
                    self.need("patterns", "`let` with `else`")
                annotated = kids_[1] if len(kids_) == 3 else None
                if annotated is not None:
                    self.type(annotated)
                self.expected = self.known(annotated) if annotated is not None else None
                t = self.expr(kids_[-1])
                self.expected = None
                if other is not None:
                    self.block(other)
                self.bind(kids_[0], self.known(annotated) if annotated is not None else t, other is not None)
            elif node.kind == "StatementExpr":
                self.attributes(node)
                last = self.expr([x for x in node.kids if not (isinstance(x, Node) and x.kind == "Attribute")][0])
            elif node.kind == "StatementReturn":
                for kid in node.kids:
                    self.expr(kid)
            elif node.kind == "StatementBreak":
                for kid in node.kids:
                    self.expr(kid)
            elif node.kind == "StatementContinue":
                pass
            elif node.kind == "StatementItem":
                item = node.kids[0]
                self.need("consts" if item.kind == "ItemConstant" else "modules", f"a declaration in a function")
                self.declare([item])
                self.declaration(item, False)
            else:
                self.unknown.add(f"statement {node.kind}")
        return last

    @staticmethod
    def has_else(kids):
        """`let P = e else { }` has a refutable pattern."""
        p = kids[0]
        return isinstance(p, Node) and (p.kind == "PatternEnum" or p.kind == "ExprPath" and len(names_of(p)) > 1)

    def literal(self, s):
        if s in ("true", "false"):
            return ("bool",)
        if s[0] == '"':
            self.need("strings", "a string in double quotes")
            return ("ByteArray",)
        if s[0] == "'":
            if "\\" in s:
                self.need("strings", "an escape in a short string")
            suffix = s.rpartition("'")[2]
            return (suffix[1:],) if suffix else ("number",)
        m = LITERAL.match(s)
        if m:
            if m[2] and m[2] not in INTS | {"felt252", "usize", "u256"}:
                self.unknown.add(f"literal {s}")
            return (m[2],) if m[2] else ("number",)
        self.unknown.add(f"literal {s}")
        return None

    def expr(self, e):
        if isinstance(e, str):
            return self.literal(e)
        do = getattr(self, "on_" + e.kind, None)
        if do is None:
            self.unknown.add(f"expression {e.kind}")
            return None
        return do(e)

    def on_ExprParenthesized(self, e):
        return self.expr(e.kids[0])

    def on_ExprListParenthesized(self, e):
        return ("()",) + tuple([self.expr(x) for x in e.kids])

    def on_ExprBlock(self, e):
        return self.block(e)

    def on_ExprFixedSizeArray(self, e):
        self.need("fixed-arrays", "a fixed-size array")
        found = [self.expr(x) for x in e.kids if not (isinstance(x, Node) and x.kind == "FixedSizeArraySize")]
        return ("[]", found[0] if found else None)

    def on_ExprPath(self, e):
        words = names_of(e)
        if len(words) == 1 and self.bound(words[0]):
            return self.lookup(words[0])
        if dug(e, "GenericArgs"):
            self.need("generics", "explicit type arguments")
            for args in dug(e, "GenericArgs"):
                self.arguments(args)
        return self.named(words, "name")

    def named(self, words, what):
        """A path that is a constant, a variant or a function."""
        name = words[-1]
        if name == "None":
            return ("Option", None)
        if len(words) == 1 and name in self.own:
            return self.known(self.fns[name]) if name in self.fns else None
        if len(words) == 2 and words[0] in self.types:
            return (words[0],)
        if words[0] in self.own or words[0] in self.generic or words[0] in ("Self", "super", "crate"):
            self.need("traits" if words[0] in self.generic or words[0] == "Self" or len(words) == 2 else "modules",
                      "an item of a trait, an impl or a module")
            return None
        full = self.uses.get(words[0], None)
        full = full + words[1:] if full else words
        if full[0] not in ("core", "starknet"):
            if full[0] in ("super", "crate", "self") or full is not words:
                self.need("modules", "an item of another module")
                return None
            found = next((x for x in reversed(full) if x in ITEM_OF or x in TYPE_OF), None)
            if found is None:
                if "*" in self.uses:
                    self.need("modules", "an item of another module")
                else:
                    self.unknown.add(f"{what} {'::'.join(words)}")
                return None
            full = ["core"] + full
        self.need(self.piece_of(full), f"{what} `{'::'.join(words)}`")
        return None

    def on_ExprUnary(self, e):
        op, t = e.kids[0], self.expr(e.kids[1])
        if op == "@":
            self.need("snapshots", "`@` on a value")
            return ("@", t)
        if op == "*":
            self.need("snapshots", "`*` on a snapshot")
            return t[1] if t and t[0] == "@" else t
        if op == "~":
            self.need("integers", "prefix `~`")
        elif op == "&":
            self.unknown.add("prefix &")
        return ("bool",) if op == "!" else t

    def on_ExprBinary(self, e):
        left, op, right = e.kids
        if op == ".":
            return self.member(left, right)
        a, b = self.expr(left), self.expr(right)
        both = a if a and a[0] != "number" else b
        if op in ("..", "..="):
            self.need("for", "a range")
            return ("Range", both)
        if op in ("==", "!=", "<", "<=", ">", ">="):
            if op not in ("==", "!=") and both and both[0] in self.types:
                self.need("traits", f"`{op}` on a user type")
            return ("bool",)
        if op in ("&&", "||"):
            return ("bool",)
        if op == "=" or op.endswith("="):
            return ("()",)
        if both and both[0] in self.types:
            self.need("traits", f"`{op}` on a user type")
        if both and both[0] == "felt252" and op == "/":
            self.need("integers", "`/` on `felt252`")
        return both

    def member(self, left, right):
        if isinstance(right, Node) and right.kind == "ExprFunctionCall":
            return self.method(left, right)
        t = self.expr(left)
        name = names_of(right)[0]
        snap = t is not None and t[0] == "@"
        t = t[1] if snap else t
        if t and t[0] in self.types and name in self.types[t[0]]:
            found = self.known(self.types[t[0]][name])
            return ("@", found) if snap else found
        if t and t[0] in ("u256", "u512"):
            return ("u128",)
        return None

    def method(self, left, call):
        t = self.expr(left)
        path = call.kids[0]
        name = names_of(path)[-1]
        if dug(path, "GenericArgs"):
            self.need("generics", "explicit type arguments")
        args = [self.arg(a) for a in dug(call, "Arg")]
        bare = t[1] if t and t[0] == "@" else t
        kind = bare[0] if bare else None
        if name in ("into", "try_into"):
            if kind in self.types:
                self.need("traits", f"`{name}` of a user type")
            return ("Option", None) if name == "try_into" else None
        if name in OPTION_METHODS and kind != "Result":
            if name in ("is_some", "is_none"):
                return ("bool",)
            return bare[1] if kind == "Option" and len(bare) > 1 else None
        if name in READER_METHODS and (kind in INTS or kind in ("number", "u256", None)):
            if name in ("wide_mul", "sqrt") and kind and kind != "number":
                bits = int(kind[1:]) * 2 if name == "wide_mul" else max(8, int(kind[1:]) // 2)
                return (f"{kind[0]}{bits}",)
            return (("()", bare, ("bool",)) if name.startswith("over") else bare) if kind else None
        if name in OPTION_METHODS or kind in ("Option", "Result") and METHOD_OF.get(name) == "options":
            self.need("options", f"method `{name}` of `{kind}`")
            return bare[1] if kind == "Result" and len(bare) > 1 else None
        by_type = {"[]": "fixed-arrays", "Range": "for", "Circuit": "circuits"} | TYPE_OF
        if name in READER_METHODS:
            self.need(TYPE_OF.get(kind, "traits"), f"method `{name}` of `{kind}`")
            return None
        if name in ("clone", "hash", "serialize", "print", "fmt"):
            self.need({"clone": "defaults", "hash": "hashes", "serialize": "serde"}.get(name, "strings"), f"method `{name}`")
            return bare if name == "clone" else None
        if kind in by_type:
            self.need(by_type[kind], f"method `{name}` of `{kind if kind != '[]' else '[T; N]'}`")
        elif name in self.own or name in self.trait_methods():
            self.need("traits", "a method of the program")
            return self.known(self.trait_methods().get(name))
        elif name in METHOD_OF:
            self.need(METHOD_OF[name], f"method `{name}`")
        elif any(p.piece == "contracts" for p in self.needs) or "*" in self.uses:
            self.need("contracts", f"method of a contract, a component or another module")
        elif any(w[0] not in ("core", "starknet") for w in self.uses.values()):
            self.need("modules", "a method of another module")
        else:
            self.unknown.add(f"method {name}")
        if name in FLOW:
            return FLOW[name]
        if kind == "HashState" and name.startswith("update"):
            return bare
        element = bare[1] if bare and len(bare) > 1 else None
        if kind in ("Array", "Span", "[]"):
            return {"len": ("u32",), "span": ("Span", element), "at": ("@", element), "is_empty": ("bool",),
                    "pop_front": ("Option", element if kind == "Array" else ("@", element)),
                    "get": ("Option", None), "slice": ("Span", element)}.get(name)
        if kind == "Felt252Dict" and name == "get":
            return element
        return None

    def trait_methods(self):
        if not hasattr(self, "_methods"):
            self._methods = {}

            def visit(node):
                for kid in node.kids:
                    if isinstance(kid, Node):
                        if kid.kind == "FunctionDeclaration" and node.kind in ("TraitItemFunction", "FunctionWithBody"):
                            self._methods[kid.kids[0]] = self.signature(kid)[1]
                        visit(kid)
            for node in self.top.kids:
                if node.kind in ("ItemTrait", "ItemImpl", "ItemModule"):
                    visit(node)
        return self._methods

    def arg(self, a):
        clause = a.kids[-1]
        if clause.kind == "ArgClauseNamed":
            self.need("patterns", "a named argument")
        elif clause.kind == "ArgClauseFieldInitShorthand":
            self.need("patterns", "a named argument")
            word = clause.kids[0]
            return self.lookup(word if isinstance(word, str) else names_of(word)[0])
        return self.expr(clause.kids[-1])

    def on_ExprFunctionCall(self, e):
        path, args = e.kids[0], dug(e, "Arg")
        if not (isinstance(path, Node) and path.kind == "ExprPath"):
            self.expr(path)
            self.need("closures", "a call of a value")
            for a in args:
                self.arg(a)
            return None
        words = names_of(path)
        if words[0].startswith("macro__"):
            return self.macro(words[0].removeprefix("macro__"), args)
        if words == ["panic"] and len(args) == 1 and self.is_array(args[0]):
            # The reader takes the words of a panic, but no other array.
            for a in dug(args[0].kids[-1].kids[-1], "Arg"):
                self.arg(a)
            return None
        found = [self.arg(a) for a in args]
        if len(words) == 1 and self.bound(words[0]):
            self.need("closures", "a call of a variable")
            return None
        if dug(path, "GenericArgs"):
            self.need("generics", "explicit type arguments")
            for g in dug(path, "GenericArgs"):
                self.arguments(g)
        name = words[-1]
        if "::".join(words[-2:]) in FLOW:
            self.named(words, "function")
        if words in (["assert"], ["DivRem", "div_rem"]):
            return ("()",) + tuple(found[:1] * 2) if name == "div_rem" else ("()",)
        full = "::".join(self.uses.get(name, words) if len(words) == 1 else words)
        if words == ["felt252_div"] or full in READER_FUNCTIONS:
            return READER_FUNCTIONS.get(full, ("felt252",))
        if words == ["panic"]:
            self.need("arrays", "`panic` with an array that is not written there")
            return None
        if name in ("Some", "Ok", "Err") and (len(words) == 1 or words[-2] in ("Option", "Result")):
            return {"Some": ("Option", found[0]), "Ok": ("Result", found[0], None),
                    "Err": ("Result", None, found[0])}[name] if found else None
        if words == ["TryInto", "try_into"] and dug(path, "GenericArgs"):
            return ("Option", self.known(dug(path, "GenericArgs")[-1].kids[-1].kids[-1]))
        if words == ["Default", "default"] and self.expected and self.expected[0] in TYPE_OF:
            self.need(TYPE_OF[self.expected[0]], f"`Default` of `{self.expected[0]}`")
            return self.expected
        return FLOW.get("::".join(words[-2:])) or self.named(words, "function")

    @staticmethod
    def is_array(a):
        e = a.kids[-1].kids[-1]
        return isinstance(e, Node) and e.kind == "ExprFunctionCall" and names_of(e.kids[0]) == ["macro__array"]

    def macro(self, name, args):
        if name not in MACROS:
            self.unknown.add(f"macro {name}")
        if name == "array":
            found = [self.arg(a) for a in args]
            self.need("arrays", "`array!` outside `panic`")
            return ("Array", next((t for t in found if t and t[0] != "number"), found[0] if found else None))
        self.need(MACROS.get(name, "strings"), f"macro `{name}!`")
        for a in args:
            self.arg(a)
        return ("ByteArray",) if name == "format" else None

    def on_ExprStructCtorCall(self, e):
        name = names_of(e.kids[0])[-1]
        if dug(e.kids[0], "GenericArgs"):
            self.need("generics", "explicit type arguments")
        if len(names_of(e.kids[0])) > 1:
            self.need("modules", "a path in a struct expression")
        if name not in self.types:
            self.type(e.kids[0])
        for a in e.kids[1:]:
            if a.kind == "StructArgSingle":
                kids = a.kids
                if len(kids) > 1:
                    self.expr(kids[-1])
                else:
                    word = kids[0] if isinstance(kids[0], str) else names_of(kids[0])[0]
                    if not self.bound(word):
                        self.named([word], "name")
            elif a.kind == "StructArgTail":
                if not (isinstance(a.kids[0], Node) and a.kids[0].kind in ("ExprPath", "ExprBinary")):
                    self.need("defaults", "`..` with something that is not a variable")
                self.expr(a.kids[0])
            else:
                self.unknown.add(f"struct argument {a.kind}")
        return (name,)

    def condition(self, c, then):
        """A condition with the part that sees its variables."""
        self.vars.append({})
        for part in [c] if c.kind.startswith("Condition") else c.kids:
            if part.kind == "ConditionLet":
                t = self.expr(part.kids[-1])
                if len(part.kids) > 2:
                    self.need("patterns", "`|` between patterns")
                for p in part.kids[:-1]:
                    self.bind(p, t, True)
            else:
                self.expr(part.kids[0])
        out = then()
        self.vars.pop()
        return out

    def on_ExprIf(self, e):
        conditions = [k for k in e.kids if k.kind.startswith("Condition")]
        if len(conditions) > 1 and any(k.kind == "ConditionLet" for k in conditions):
            self.need("patterns", "`&&` after `let`")
        body = dug(e, "ExprBlock")[0]
        out = self.condition(conditions[0] if len(conditions) == 1 else Node("Conditions", conditions),
                             lambda: self.block(body))
        for other in dug(e, "ElseClause"):
            t = self.expr(other.kids[0])
            out = out if out and out != ("number",) else t
        return out

    def on_ExprWhile(self, e):
        conditions = [k for k in e.kids if k.kind.startswith("Condition")]
        if len(conditions) > 1 and any(k.kind == "ConditionLet" for k in conditions):
            self.need("patterns", "`&&` after `let`")
        self.condition(conditions[0] if len(conditions) == 1 else Node("Conditions", conditions),
                       lambda: self.block(dug(e, "ExprBlock")[0]))
        return ("()",)

    def on_ExprLoop(self, e):
        self.block(e.kids[0])
        return None

    def on_ExprFor(self, e):
        pattern, _, over, body = e.kids
        self.need("for", "a `for` loop")
        t = self.expr(over)
        item = None
        if t and len(t) > 1:
            item = t[1] if t[0] in ("Array", "Range") else ("@", t[1]) if t[0] == "Span" else None
            if t[0] == "@":
                item = ("@", t[1][1]) if t[1] and len(t[1]) > 1 else None

        def inside():
            self.bind(pattern, item, False)
            self.block(body)
        self.scoped(inside)
        return ("()",)

    def on_ExprMatch(self, e):
        t = self.expr(e.kids[0])
        out = None
        for arm in e.kids[1:]:
            patterns = arm.kids[:-1]
            if len(patterns) > 1:
                self.need("patterns", "`|` between patterns")
            self.vars.append({})
            for p in patterns:
                self.bind(p, t, True)
            found = self.expr(arm.kids[-1])
            self.vars.pop()
            out = out if out and out != ("number",) else found
        return out

    def on_ExprErrorPropagate(self, e):
        t = self.expr(e.kids[0])
        return t[1] if t and t[0] in ("Option", "Result") and len(t) > 1 else None

    def on_ExprIndexed(self, e):
        t = self.expr(e.kids[0])
        self.expr(e.kids[1])
        bare = t[1] if t and t[0] == "@" else t
        self.need("dictionaries" if bare and bare[0] == "Felt252Dict" else
                  "fixed-arrays" if bare and bare[0] == "[]" else "arrays", "indexing")
        return ("@", bare[1]) if bare and len(bare) > 1 else None

    def on_ExprClosure(self, e):
        self.need("closures", "a closure")

        def inside():
            for kid in e.kids[:-1]:
                if kid.kind == "Param":
                    self.vars[-1][kid.kids[0]] = self.known(kid.kids[1]) if len(kid.kids) > 1 else None
                    if len(kid.kids) > 1:
                        self.type(kid.kids[1])
                else:
                    self.type(kid)
            self.expr(e.kids[-1])
        self.scoped(inside)
        return None

    def on_ExprInlineMacro(self, e):
        name = names_of(e.kids[0])[-1]
        self.unknown.add(f"macro form {name}")
        return None
