"""Pairs of contracts for `tools/check_upgrade_command.py`.

Every case is one contract in two versions. `put` writes with the old version and `look` returns what a version reads,
as a list of felts. The checker runs `put` of the old class and then `look` of both classes on the same storage, so the
expected answers are tested against what the compiled code does, and not only against this file.
"""

from dataclasses import dataclass
import re

SAME, FITS, CHANGED, REMOVED, NEW, UNKNOWN = "same", "compatible", "changed", "removed", "new", "unknown"

STORE = "#[derive(Copy, Drop, Serde, PartialEq, starknet::Store)]\n"


@dataclass
class Case:
    """`old` and `new` are (types, storage). `want` has the answers by the name in the report. If one of them is None,
    only the total counts, and it must not be `fits`."""

    name: str
    old: tuple[str, str]
    new: tuple[str, str]
    want: dict[str, str]
    put: str
    look: str
    look_new: str | None = None
    # Code outside of the contract, such as a component, in both versions.
    parts: tuple[str, str] = ("", "")
    # More items of the contract.
    items: tuple[str, str] = ("", "")
    # Whether both versions read the same. None: the case does not decide it.
    agree: bool | None = None

    def source(self, new: bool) -> str:
        types, storage = self.new if new else self.old
        look = self.look_new if new and self.look_new is not None else self.look
        put = "" if new else self.put
        return f"""
{self.parts[new]}
#[starknet::contract]
pub mod {self.name} {{
    use starknet::storage::*;
    use starknet::{{ClassHash, ContractAddress, EthAddress}};
    use crate::show;
    {types}
    {self.items[new]}
    #[storage]
    struct Storage {{
        {storage}
    }}
    #[external(v0)]
    fn put(ref self: ContractState) {{
        {put}
    }}
    #[external(v0)]
    fn look(self: @ContractState) -> Array<felt252> {{
        let mut out: Array<felt252> = array![];
        {look}
        out
    }}
}}
"""


HEAD = """
// This file was made by tools/check_upgrade_command.py.
pub fn show<T, +Serde<T>, +Drop<T>>(ref out: Array<felt252>, value: T) { value.serialize(ref out); }
"""


def out(*values: str) -> str:
    return " ".join(f"show(ref out, {value});" for value in values)


def put(**values: str) -> str:
    return " ".join(f"self.{name}.write({value});" for name, value in values.items())


def plain(name, old, new, want, value, look_new=None, types=("", ""), agree=None):
    """A variable `x` next to `y`, which stays as it is."""
    return Case(name, (types[0], f"x: {old}, y: u8,"), (types[1], f"x: {new}, y: u8,"), {"x": want, "y": SAME},
                put(x=value, y="7"), out("self.x.read()", "self.y.read()"), look_new, agree=agree)


def struct(name, old, new, want, values, look_new=None, agree=None, more=("", "")):
    """A stored struct with other members."""
    types = [extra + STORE + f"struct S {{ {members} }}" for members, extra in zip((old, new), more)]
    return Case(name, (types[0], "s: S,"), (types[1], "s: S,"), {"s": want}, put(s=f"S {{ {values} }}"),
                out("self.s.read()"), look_new, agree=agree)


def enum(name, old, new, want, value, agree=None, other=None):
    """A stored enum with other variants. It reads as a name, because its place in the source is not its meaning.
    `other` has what the new version shows of a payload `v`."""
    def side(variants, other):
        arms = []
        for variant in re.split(r",(?![^(]*\))", variants.replace("#[default]", "")):
            head, colon, _ = variant.strip().partition(":")
            if head:
                arms.append(f"E::{head}{'(v)' if colon else ''} => {{ out.append('{head}');"
                            f" {other.get(head, 'show(ref out, v);') if colon else ''} }},")
        return STORE + f"enum E {{ {variants} }}", "match self.e.read() { " + " ".join(arms) + " }"
    (old_types, look), (new_types, look_new) = side(old, {}), side(new, other or {})
    return Case(name, (old_types, "e: E,"), (new_types, "e: E,"), {"e": want}, put(e=value), look, look_new, agree=agree)


U256_LOW = out("self.x.read().low", "self.y.read()")

PACK = """
#[derive(Copy, Drop, Serde)] struct P { a: u64, b: u64 }
impl Packing of starknet::storage_access::StorePacking<P, u128> {
    fn pack(value: P) -> u128 { value.PACK0.into() + value.PACK1.into() * 0x10000000000000000 }
    fn unpack(value: u128) -> P {
        let high = value / 0x10000000000000000;
        let low = value % 0x10000000000000000;
        P { PACK0: low.try_into().unwrap(), PACK1: high.try_into().unwrap() }
    }
}
"""
PACK_AB = PACK.replace("PACK0", "a").replace("PACK1", "b")
PACK_BA = PACK.replace("PACK0", "b").replace("PACK1", "a")
PACK_WIDE = PACK_AB.replace("u128", "felt252").replace("""        let high = value / 0x10000000000000000;
        let low = value % 0x10000000000000000;
""", """        let value: u256 = value.into();
        let high = value / 0x10000000000000000;
        let low = value % 0x10000000000000000;
""")

# The impl has the same text in both versions, and a function that it calls does not.
HELPER = """
#[derive(Copy, Drop, Serde)] struct P { a: u8, b: u8 }
fn shift() -> felt252 { SHIFT }
impl Packing of starknet::storage_access::StorePacking<P, felt252> {
    fn pack(value: P) -> felt252 { value.a.into() + value.b.into() * shift() }
    fn unpack(value: felt252) -> P {
        let value: u256 = value.into();
        let by: u256 = shift().into();
        P { a: (value % by).try_into().unwrap(), b: (value / by).try_into().unwrap() }
    }
}
"""
# A key that chooses what it hashes.
HASHED = """
#[derive(Copy, Drop)] struct K { a: u8 }
impl Hashed<S, +core::hash::HashStateTrait<S>, +Drop<S>> of core::hash::Hash<K, S> {
    fn update_state(state: S, value: K) -> S { state.update(value.a.into() + EXTRA) }
}
"""

# The compiler makes two structs of it that can be stored: one with a contract, and one with a class.
ONE = "#[starknet::interface] trait IOne<T> { fn f(self: @T); }"
DROP = "#[derive(Drop, Serde, starknet::Store)]\n"
KEY_ENUM = "#[derive(Copy, Drop, Hash)] enum K { VARIANTS }"

# A list with a store of its own for any element, as some contracts have it.
LIST = """
impl ListStore<T, +starknet::Store<T>, +Drop<T>> of starknet::Store<Array<T>> {
    fn read(address_domain: u32, base: starknet::storage_access::StorageBaseAddress) -> starknet::SyscallResult<Array<T>> {
        Self::read_at_offset(address_domain, base, 0)
    }
    fn write(address_domain: u32, base: starknet::storage_access::StorageBaseAddress, value: Array<T>) -> starknet::SyscallResult<()> {
        Self::write_at_offset(address_domain, base, 0, value)
    }
    fn read_at_offset(address_domain: u32, base: starknet::storage_access::StorageBaseAddress, offset: u8) -> starknet::SyscallResult<Array<T>> {
        let count = starknet::Store::<u8>::read_at_offset(address_domain, base, offset)?;
        let mut out: Array<T> = array![];
        let mut at = offset + 1;
        for _ in 0..count {
            out.append(starknet::Store::<T>::read_at_offset(address_domain, base, at).unwrap());
            at += starknet::Store::<T>::size();
        }
        Ok(out)
    }
    fn write_at_offset(address_domain: u32, base: starknet::storage_access::StorageBaseAddress, offset: u8, value: Array<T>) -> starknet::SyscallResult<()> {
        starknet::Store::<u8>::write_at_offset(address_domain, base, offset, value.len().try_into().unwrap())?;
        let mut at = offset + 1;
        for one in value {
            starknet::Store::<T>::write_at_offset(address_domain, base, at, one).unwrap();
            at += starknet::Store::<T>::size();
        }
        Ok(())
    }
    fn size() -> u8 { 255 }
}
"""
LIST_AB, LIST_BA, LIST_AC = (STORE + f"struct S {{ {x}: u8, {y}: u8 }}" + LIST for x, y in ("ab", "ba", "ac"))
# A packed value with other members inside of an `Array` or a `Box`. The code is equal, and the names are not.
WRAPPED = """
#[derive(Copy, Drop, Serde)] struct S { M0: u8, M1: u8 }
#[derive(Drop)] struct P { l: TYPE }
impl Packing of starknet::storage_access::StorePacking<P, felt252> {
    fn pack(value: P) -> felt252 { let S { M0, M1 } = OPEN; M0.into() + M1.into() * 0x100 }
    fn unpack(value: felt252) -> P {
        let value: u256 = value.into();
        let one = S { M0: (value % 0x100).try_into().unwrap(), M1: (value / 0x100).try_into().unwrap() };
        P { l: MAKE }
    }
}
"""


def wrapped(name, ty, opened, make, look):
    code = WRAPPED.replace("TYPE", ty).replace("OPEN", opened).replace("MAKE", make)
    old, new = (code.replace("M0", x).replace("M1", y) for x, y in ("ab", "ba"))
    value = make.replace("one", "S { a: 1, b: 2 }")
    return Case(name, (old, "p: P,"), (new, "p: P,"), {"p": UNKNOWN}, put(p=f"P {{ l: {value} }}"), out(look), agree=False)


# A type inside of itself. The shape of such a type has to come to an end.
TREE = """
#[derive(Drop)] struct Tree { value: u8, below: Array<Tree> }
impl Packing of starknet::storage_access::StorePacking<Tree, u8> {
    fn pack(value: Tree) -> u8 { value.value }
    fn unpack(value: u8) -> Tree { Tree { value, below: array![] } }
}
"""

# Nobody can make a value of an enum without variants, so it has no cell.
ALLOW = "#[allow(starknet::store_no_default_variant)]\n"
NEVER = ALLOW + "#[derive(Copy, Drop, Serde, starknet::Store)] enum N { VARIANTS }\n"
MAYBE = "#[derive(Copy, Drop, Serde, starknet::Store)] struct S { o: Option<N>, b: u8 }"
EITHER = (ALLOW + "#[derive(Copy, Drop, Serde, starknet::Store)] enum E { #[default] X, Y: N }\n"
          + MAYBE.replace("Option<N>", "E"))


def never(name, more, want, agree, rest=MAYBE, before="", value="None", change=("", "")):
    types = [NEVER.replace("VARIANTS", v) + rest.replace(*change) if at else NEVER.replace("VARIANTS", v) + rest
             for at, v in enumerate((before, more))]
    return Case(name, (types[0], "s: S,"), (types[1], "s: S,"), {"s": want}, put(s=f"S {{ o: {value}, b: 9 }}"),
                out("self.s.read().b"), agree=agree)


NODE = "#[starknet::storage_node] struct N { NODE }"


def node(name, old, new, want, writes, look, look_new=None, agree=None, more=("", "")):
    types = [extra + NODE.replace("NODE", members) for members, extra in zip((old, new), more)]
    return Case(name, (types[0], "n: N,"), (types[1], "n: N,"), want, writes, look, look_new, agree=agree)


def part(name, members):
    """A component with some storage and no functions."""
    return f"""
#[starknet::component]
pub mod {name} {{
    #[allow(unused_imports)]
    use starknet::storage::*;
    #[storage]
    pub struct Storage {{ {members} }}
    #[event]
    #[derive(Drop, starknet::Event)]
    pub enum Event {{}}
}}
"""


def using(module, field="part", event="PartEvent"):
    return f"""
    component!(path: crate::{module}, storage: {field}, event: {event});
    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {{ #[flat] {event}: crate::{module}::Event }}
"""


def both(one, two):
    """A contract with two components."""
    events = [f"#[flat] {name}: crate::{module}::Event" for name, module in (("One", one), ("Two", two))]
    return f"""
    component!(path: crate::{one}, storage: one, event: One);
    component!(path: crate::{two}, storage: two, event: Two);
    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {{ {", ".join(events)} }}
"""


def long(name, old, new, want, agree, place="self.s", ty="S"):
    """A struct with 200 cells and more members."""
    derive = "#[derive(Copy, Drop, starknet::Store)]\n"
    ten = derive + "struct T { q: [u8; 10] }\n"
    types = [ten + derive + f"struct S {{ a: [T; 10], z: [T; 10]{more} }}" for more in (old, new)]
    return Case(name, (types[0], f"s: {ty},"), (types[1], f"s: {ty},"), {"s[u8]" if "Map" in ty else "s": want},
                f"{place}.write(S {{ a: [T {{ q: [7; 10] }}; 10], z: [T {{ q: [7; 10] }}; 10] }});",
                f"let s = {place}.read(); show(ref out, *s.z.span().at(9).q.span().at(9));", agree=agree)


# Two impls for one type. The struct names one of them, and other code can name the other one.
CHOICE = """
pub mod MODULE {
    #[derive(Copy, Drop, Serde)] pub struct P { pub a: u8, pub b: u8 }
    pub mod ab { ABIMPL }
    pub mod ba { BAIMPL }
    pub mod logic { use starknet::storage::*; use super::USED; GET }
}
"""
TWO_PACK = """pub impl I of starknet::storage_access::StorePacking<super::P, u32> {
        fn pack(value: super::P) -> u32 { value.M0.into() + value.M1.into() * 0x100 }
        fn unpack(value: u32) -> super::P {
            super::P { M0: (value % 0x100).try_into().unwrap(), M1: (value / 0x100).try_into().unwrap() }
        }
    }"""
TWO_HASH = """pub impl I<S, +core::hash::HashStateTrait<S>, +Drop<S>> of core::hash::Hash<super::P, S> {
        fn update_state(state: S, value: super::P) -> S {
            core::hash::HashStateTrait::update(core::hash::HashStateTrait::update(state, value.M0.into()), value.M1.into())
        }
    }"""


HELPED_USE = "use crate::helped::P; use crate::helped::pack::I; use crate::helped::ab::AB;"
HELPED = """
pub mod helped {
    #[derive(Copy, Drop, Serde)] pub struct P { pub a: u8, pub b: u8 }
    pub trait Order { fn two(v: P) -> (u8, u8); fn one(x: u8, y: u8) -> P; }
    pub mod ab { pub impl AB of super::Order {
        fn two(v: super::P) -> (u8, u8) { (v.a, v.b) } fn one(x: u8, y: u8) -> super::P { super::P { a: x, b: y } }
    } }
    pub mod ba { pub impl BA of super::Order {
        fn two(v: super::P) -> (u8, u8) { (v.b, v.a) } fn one(x: u8, y: u8) -> super::P { super::P { a: y, b: x } }
    } }
    pub mod pack { pub impl I<impl O: super::Order> of starknet::storage_access::StorePacking<super::P, u32> {
        fn pack(value: super::P) -> u32 { let (x, y) = O::two(value); x.into() + y.into() * 0x100 }
        fn unpack(value: u32) -> super::P {
            O::one((value % 0x100).try_into().unwrap(), (value / 0x100).try_into().unwrap())
        }
    } }
    pub mod logic {
        use starknet::storage::*; use super::pack::I; use super::USED;
        pub fn get(p: StorageBase<super::P>) -> super::P { p.read() }
    }
}
"""
MEMBER_HELPED = """
pub mod MODULE {
    #[derive(Copy, Drop, Serde)] pub struct P { pub a: u8, pub b: u8 }
    pub trait Slot<T> { fn put(v: T) -> u32; fn take(v: u32) -> T; }
    pub trait Middle { fn put(v: u8) -> u32; fn take(v: u32) -> u8; }
    pub mod o1 { pub impl O1 of super::Slot<u8> {
        fn put(v: u8) -> u32 { v.into() } fn take(v: u32) -> u8 { v.try_into().unwrap() }
    } }
    pub mod o2 { pub impl O2 of super::Slot<u8> {
        fn put(v: u8) -> u32 { v.into() ^ 1 } fn take(v: u32) -> u8 { (v ^ 1).try_into().unwrap() }
    } }
    pub mod mid { pub impl M<impl K: super::Slot<u8>> of super::Middle {
        fn put(v: u8) -> u32 { K::put(v) } fn take(v: u32) -> u8 { K::take(v) }
    } }
    pub mod pack { pub impl I<impl K: BOUND> of starknet::storage_access::StorePacking<super::P, u32> {
        fn pack(value: super::P) -> u32 { K::put(value.a) + K::put(value.b) * 0x100 }
        fn unpack(value: u32) -> super::P { super::P { a: K::take(value % 0x100), b: K::take(value / 0x100) } }
    } }
    pub mod logic {
        use starknet::storage::*; #[allow(unused_imports)] use super::mid::M; use super::pack::I; use super::USED;
        pub fn get(p: StorageBase<super::P>) -> super::P { p.read() }
    }
}
"""
BUFFER = """#[derive(Copy, Drop, Serde, starknet::Store)] enum E { KINDS }
#[derive(Copy, Drop, starknet::Store)] struct Buffer<T> { raw: [felt252; 4] }
"""
BUFFER_READ = ("let e = starknet::Store::<E>::read_at_offset(0, self.q.as_ptr().__storage_pointer_address__, 1).unwrap(); "
               "show(ref out, match e { E::A => 65_u8, E::B => 66_u8 });")


def elsewhere(name, code, get, storage, want, put, look, look_new):
    """The variable has one type with one impl in both versions, and a function next to it names another impl."""
    module = name.lower()
    text = CHOICE.replace("ABIMPL", code.replace("M0", "a").replace("M1", "b"))
    text = text.replace("BAIMPL", code.replace("M0", "b").replace("M1", "a")).replace("GET", get).replace("MODULE", module)
    use = f"use crate::{module}::P; use crate::{module}::ab::I;"
    return Case(name, (use, storage), (use, storage), want, put, look, look_new.replace("MODULE", module),
                parts=(text.replace("USED", "ab::I"), text.replace("USED", "ba::I")), agree=False)


CASES = [
    # Nothing changes.
    plain("Equal", "u128", "u128", SAME, "5", agree=True),
    Case("OrderOfVariables", ("", "x: u8, y: u16,"), ("", "y: u16, x: u8,"), {"x": SAME, "y": SAME},
         put(x="1", y="2"), out("self.x.read()", "self.y.read()"), agree=True),
    Case("Added", ("", "x: u8,"), ("", "x: u8, z: u256,"), {"x": SAME, "z": NEW}, put(x="1"), out("self.x.read()"),
         agree=True),
    Case("Gone", ("", "x: u8, y: u8,"), ("", "x: u8,"), {"x": SAME, "y": REMOVED}, put(x="1", y="1"),
         out("self.x.read()")),
    Case("OtherName", ("", "min_stake: u128,"), ("", "minimum_stake: u128,"),
         {"min_stake": REMOVED, "minimum_stake": NEW}, put(min_stake="5"), out("self.min_stake.read()"),
         out("self.minimum_stake.read()"), agree=False),
    Case("OldNameKept", ("", "min_stake: u128,"), ("", '#[rename("min_stake")] minimum_stake: u128,'),
         {"minimum_stake": SAME}, put(min_stake="5"), out("self.min_stake.read()"), out("self.minimum_stake.read()"),
         agree=True),
    Case("OldNameGone", ("", '#[rename("a")] x: u128,'), ("", "x: u128,"), {"x": None}, put(x="5"),
         out("self.x.read()"), agree=False),
    # Two variables have the addresses of each other, so each one has the value of the other one.
    Case("TwoNamesSwapped", ("", "a: u128, b: u128,"), ("", '#[rename("b")] a: u128, #[rename("a")] b: u128,'),
         {"a": CHANGED, "b": CHANGED}, put(a="5", b="6"), out("self.a.read()", "self.b.read()"), agree=False),
    Case("NamesInAChain", ("", "a: u128, b: u128,"), ("", '#[rename("b")] a: u128, #[rename("a")] c: u128,'),
         {"a": CHANGED, "c": CHANGED}, put(a="5", b="6"), out("self.a.read()"), agree=False),
    Case("OneNameLeft", ("", "a: u128, b: u128, c: Map<u8, u8>, d: Map<u8, u8>,"),
         ("", 'b: u128, #[rename("d")] c: Map<u8, u8>,'), {"a": REMOVED, "b": SAME, "c[u8]": None},
         "self.c.write(1, 5); self.d.write(1, 6);", out("self.c.read(1)"), agree=False),
    # The old value stays under another name, and a new variable has the old name.
    Case("OldNameElsewhere", ("", "a: u128,"), ("", '#[rename("a")] old: u128, #[rename("a2")] a: u128,'),
         {"old": UNKNOWN, "a": NEW}, put(a="5"), out("self.a.read()"), agree=False),
    Case("NamesSwappedInParts", ("", "#[substorage(v0)] one: crate::one_v::Storage, #[substorage(v0)] two: crate::two_w::Storage,"),
         ("", "#[substorage(v0)] one: crate::one_w::Storage, #[substorage(v0)] two: crate::two_v::Storage,"),
         {"one.v": CHANGED, "two.v": CHANGED}, put(**{"one.v": "5", "two.v": "6"}), out("self.one.v.read()"),
         parts=(part("one_v", "pub v: u8") + part("two_w", '#[rename("w")] pub v: u8'),
                part("one_w", '#[rename("w")] pub v: u8') + part("two_v", "pub v: u8")),
         items=(both("one_v", "two_w"), both("one_w", "two_v")), agree=False),
    node("NodeNamesSwapped", "a: u8, b: u8", '#[rename("b")] a: u8, #[rename("a")] b: u8',
         {"n.a": CHANGED, "n.b": CHANGED}, put(**{"n.a": "5", "n.b": "6"}), out("self.n.a.read()"), agree=False),
    node("NodeNameKept", "a: u8, b: u8", '#[rename("a")] c: u8, b: u8', {"n.c": SAME, "n.b": SAME},
         put(**{"n.a": "5"}), out("self.n.a.read()"), out("self.n.c.read()"), agree=True),
    Case("NodeNamesSwappedInAMap", (NODE.replace("NODE", "a: u8, b: u8"), "n: Map<u8, N>,"),
         (NODE.replace("NODE", '#[rename("b")] a: u8, #[rename("a")] b: u8'), "n: Map<u8, N>,"),
         {"n[u8].a": CHANGED, "n[u8].b": CHANGED}, "self.n.entry(1).a.write(5);", out("self.n.entry(1).a.read()"),
         agree=False),

    # The place of a cell in a value is a u8.
    long("CellsUpTo256", "", ", b: [T; 5], c: [u8; 6]", FITS, True),
    long("CellsAbove256", "", ", b: [T; 5], c: [u8; 7]", CHANGED, False),
    long("CellsAbove256InAMap", "", ", b: [T; 10]", CHANGED, False, "self.s.entry(1)", "Map<u8, S>"),

    # Numbers.
    plain("Wider", "u64", "u128", FITS, "0xffffffffffffffff", agree=True),
    plain("Narrower", "u128", "u64", CHANGED, "0x10000000000000000", agree=False),
    plain("Signed", "u64", "i64", CHANGED, "0xffffffffffffffff", agree=False),
    plain("SignedWider", "u64", "i128", FITS, "0xffffffffffffffff", agree=True),
    plain("SignedNarrower", "i128", "i64", CHANGED, "-0x10000000000000000", agree=False),
    plain("Unsigned", "i64", "u64", CHANGED, "-1", agree=False),
    plain("AnyFelt", "u128", "felt252", FITS, "5", agree=True),
    plain("NegativeFelt", "i64", "felt252", FITS, "-5", agree=True),
    plain("FeltToNumber", "felt252", "u128", CHANGED, "-1", agree=False),
    plain("ToU256", "u128", "u256", FITS, "5", U256_LOW, agree=True),
    plain("FromU256", "u256", "u128", CHANGED, "0x100000000000000000000000000000005", agree=False),
    plain("FeltToU256", "felt252", "u256", CHANGED, "-1", U256_LOW, agree=False),
    plain("SignedToU256", "i8", "u256", CHANGED, "-1", U256_LOW, agree=False),
    plain("BoolToNumber", "bool", "u8", FITS, "true", agree=True),
    plain("NumberToBool", "u8", "bool", CHANGED, "2", agree=False),
    plain("AddressToFelt", "ContractAddress", "felt252", FITS, "5.try_into().unwrap()", agree=True),
    plain("AddressToClass", "ContractAddress", "ClassHash", UNKNOWN, "5.try_into().unwrap()"),
    plain("FeltToAddress", "felt252", "ContractAddress", CHANGED, "-1", agree=False),
    plain("EthToAddress", "EthAddress", "ContractAddress", UNKNOWN, "5_felt252.try_into().unwrap()"),
    plain("NumberToText", "felt252", "ByteArray", CHANGED, "'hello'", agree=False),
    plain("TextToNumber", "ByteArray", "felt252", CHANGED, '"hello"', agree=False),
    plain("Text", "ByteArray", "ByteArray", SAME, '"a text that is longer than thirty-one characters"', agree=True),
    plain("MayBeZero", "NonZero<u64>", "u64", FITS, "5_u64.try_into().unwrap()",
          agree=True),
    plain("CannotBeZero", "u64", "NonZero<u64>", CHANGED, "0", out("Into::<_, u64>::into(self.x.read())",
                                                                   "self.y.read()"), agree=False),
    plain("PairToU256", "(u128, u128)", "u256", UNKNOWN, "(5, 6)", out("self.x.read()", "self.y.read()")),

    # Structs.
    struct("MemberAtEnd", "a: u64, b: u64", "a: u64, b: u64, c: u64", FITS, "a: 1, b: 2",
           out("self.s.a.read()", "self.s.b.read()"), agree=True),
    struct("MemberInFront", "a: u64, b: u64", "c: u64, a: u64, b: u64", CHANGED, "a: 1, b: 2",
           out("self.s.a.read()", "self.s.b.read()"), agree=False),
    struct("MemberBetween", "a: u64, b: u64", "a: u64, c: u64, b: u64", CHANGED, "a: 1, b: 2",
           out("self.s.a.read()", "self.s.b.read()"), agree=False),
    struct("MembersSwapped", "a: u64, b: u64", "b: u64, a: u64", CHANGED, "a: 1, b: 2",
           out("self.s.a.read()", "self.s.b.read()"), agree=False),
    struct("LastMemberGone", "a: u64, b: u64", "a: u64", CHANGED, "a: 1, b: 2", agree=False),
    struct("FirstMemberGone", "a: u64, b: u64", "b: u64", CHANGED, "a: 1, b: 2", out("self.s.b.read()"), agree=False),
    struct("MemberRenamed", "a: u64, b: u64", "a: u64, c: u64", UNKNOWN, "a: 1, b: 2"),
    struct("SoleMemberRenamed", "a: u64", "b: u64", SAME, "a: 1", agree=True),
    struct("MemberWider", "a: u64, b: u64", "a: u128, b: u64", FITS, "a: 1, b: 2", agree=True),
    # The first cells stay, and the second half of the new member is the old next one.
    struct("MemberToU256", "a: u128, b: u64", "a: u256, b: u64", CHANGED, "a: 1, b: 2",
           out("self.s.a.read().low", "self.s.b.read()"), agree=False),
    struct("LastToU256", "a: u64, b: u128", "a: u64, b: u256", FITS, "a: 1, b: 2",
           out("self.s.a.read()", "self.s.b.read().low"), agree=True),
    Case("NonZeroAtEnd", ("#[derive(Drop, starknet::Store)] struct S { a: u64, b: u64 }", "s: S,"),
         ("#[derive(Drop, starknet::Store)] struct S { a: u64, b: u64, c: NonZero<u64> }", "s: S,"), {"s": CHANGED},
         put(s="S { a: 1, b: 2 }"), "let s = self.s.read(); " + out("s.a"), agree=False),
    struct("EnumAtEnd", "a: u64", "a: u64, b: E", CHANGED, "a: 1", "let s = self.s.read(); " + out("s.a"), agree=False,
           more=("", STORE + "enum E { A, B }\n")),
    struct("DefaultEnumAtEnd", "a: u64", "a: u64, b: E", FITS, "a: 1", "let s = self.s.read(); " + out("s.a"),
           agree=True, more=("", STORE + "enum E { #[default] A, B }\n")),
    struct("InnerMember", "a: I, b: u64", "a: I, b: u64", CHANGED, "a: I { x: 1 }, b: 2",
           out("self.s.a.x.read()", "self.s.b.read()"), agree=False,
           more=(STORE + "struct I { x: u64 }\n", STORE + "struct I { x: u64, y: u64 }\n")),
    struct("InnerMemberAtEnd", "a: u64, b: I", "a: u64, b: I", FITS, "a: 1, b: I { x: 2 }",
           out("self.s.a.read()", "self.s.b.x.read()"), agree=True,
           more=(STORE + "struct I { x: u64 }\n", STORE + "struct I { x: u64, y: u64 }\n")),
    Case("TypeRenamed", (STORE + "struct S { a: u8, b: u8 }", "s: S,"), (STORE + "struct R { a: u8, b: u8 }", "s: R,"),
         {"s": SAME}, put(s="S { a: 1, b: 2 }"), out("self.s.read()"), agree=True),
    plain("TupleSwapped", "(u8, ContractAddress)", "(ContractAddress, u8)", CHANGED, "(1, 500.try_into().unwrap())",
          agree=False),
    plain("TupleGrows", "(u8, u8)", "(u8, u8, u8)", FITS, "(1, 2)",
          "let (a, b, _) = self.x.read(); " + out("a", "b", "self.y.read()"), agree=True),
    Case("ArrayShorter", ("", "x: [u8; 3],"), ("", "x: [u8; 2],"), {"x": CHANGED}, put(x="[1, 2, 3]"),
         "let [a, b, c] = self.x.read(); " + out("a", "b", "c"), "let [a, b] = self.x.read(); " + out("a", "b"),
         agree=False),
    Case("GrowsInAMap", (STORE + "struct S { a: u8 }", "m: Map<u8, S>,"),
         (STORE + "struct S { a: u8, b: u8 }", "m: Map<u8, S>,"), {"m[u8]": FITS},
         "self.m.entry(1).write(S { a: 5 });", out("self.m.entry(1).a.read()", "self.m.entry(2).a.read()"), agree=True),

    # Enums. Their numbers are 1, 2, .. without a default. With one it is 0, and only the ones before it move up.
    enum("VariantAtEnd", "A, B", "A, B, C", FITS, "E::B", agree=True),
    enum("VariantInFront", "A, B", "C, A, B", CHANGED, "E::A", agree=False),
    enum("VariantsSwapped", "A, B", "B, A", CHANGED, "E::A", agree=False),
    enum("VariantGone", "A, B, C", "A, B", CHANGED, "E::C", agree=False),
    enum("VariantRenamed", "A, B", "A, C", UNKNOWN, "E::B"),
    enum("DefaultAdded", "A, B, C", "#[default] A, B, C", CHANGED, "E::A", agree=False),
    enum("DefaultRemoved", "#[default] A, B", "A, B", CHANGED, "E::B", agree=False),
    enum("LastDefaultAdded", "A, B, C", "A, B, #[default] C", CHANGED, "E::C", agree=False),
    enum("DefaultMoved", "#[default] A, B, C", "A, #[default] B, C", CHANGED, "E::A", agree=False),
    enum("InFrontOfTheDefault", "#[default] A, B", "C, #[default] A, B", CHANGED, "E::B", agree=False),
    enum("PayloadWider", "A: u8, B", "A: u64, B", FITS, "E::A(5)", agree=True),
    enum("PayloadNarrower", "A: u64, B", "A: u8, B", CHANGED, "E::A(500)", agree=False),
    # The value was one cell for each variant, and the second cell of a small variant can have old data of a large one.
    enum("SmallPayloadGrows", "A: u8, B: (u8, u8)", "A: (u8, u8), B: (u8, u8)", CHANGED, "E::B((1, 2))"),
    enum("LargePayloadGrows", "A: u8, B: (u8, u8)", "A: u8, B: (u8, u8, u8)", FITS, "E::B((1, 2))", agree=True,
         other={"B": "let (a, b, _) = v; " + out("a", "b")}),
    enum("PayloadAdded", "A, B", "A: u8, B", FITS, "E::A", agree=True, other={"A": "let _ = v;"}),
    plain("OptionPayload", "Option<u8>", "Option<u16>", FITS, "Some(5)", agree=True),
    plain("OptionAdded", "u8", "Option<u8>", CHANGED, "1", agree=False),
    plain("ResultSwapped", "Result<u8, u16>", "Result<u16, u8>", CHANGED, "Err(500)", agree=False),
    Case("EnumToNumber", (STORE + "enum E { A, B }", "e: E,"), ("", "e: u8,"), {"e": UNKNOWN}, put(e="E::B"),
         out("self.e.read()")),
    Case("NumberToEnum", ("", "e: u8,"), (STORE + "enum E { #[default] A, B }", "e: E,"), {"e": CHANGED}, put(e="9"),
         out("self.e.read()"), agree=False),
    Case("EnumBeforeAMember", (STORE + "enum E { A, B }\n" + STORE + "struct S { e: E, b: u8 }", "s: S,"),
         (STORE + "enum E { A, B: u8 }\n" + STORE + "struct S { e: E, b: u8 }", "s: S,"), {"s": CHANGED},
         put(s="S { e: E::A, b: 5 }"), out("self.s.b.read()"), agree=False),

    # Values with a packing of their own.
    plain("PackedEqual", "P", "P", SAME, "P { a: 1, b: 2 }", types=(PACK_AB, PACK_AB), agree=True),
    plain("PackedOrder", "P", "P", UNKNOWN, "P { a: 1, b: 2 }", types=(PACK_AB, PACK_BA), agree=False),
    plain("PackedWider", "P", "P", UNKNOWN, "P { a: 1, b: 2 }", types=(PACK_AB, PACK_WIDE)),
    plain("PackedNarrower", "P", "P", CHANGED, "P { a: 1, b: 2 }", types=(PACK_WIDE, PACK_AB)),
    plain("PackedNow", "P", "P", CHANGED, "P { a: 1, b: 2 }", types=(STORE + "struct P { a: u64, b: u64 }", PACK_AB),
          agree=False),
    plain("PackedBefore", "P", "P", UNKNOWN, "P { a: 1, b: 2 }",
          types=(PACK_AB, STORE + "struct P { a: u64, b: u64 }"), agree=False),

    plain("PackedHelper", "P", "P", UNKNOWN, "P { a: 1, b: 2 }",
          types=(HELPER.replace("SHIFT", "0x100"), HELPER.replace("SHIFT", "0x1000")), agree=False),
    plain("PackedHelperEqual", "P", "P", SAME, "P { a: 1, b: 2 }", types=(HELPER.replace("SHIFT", "0x100"),) * 2,
          agree=True),
    elsewhere("SecondPacking", TWO_PACK, "pub fn get(p: StorageBase<super::P>) -> super::P { p.read() }", "x: P, o: Option<P>,",
              {"x": UNKNOWN, "o": UNKNOWN}, put(x="P { a: 1, b: 2 }"), out("self.x.read()"),
              out("crate::MODULE::logic::get(self.x)")),
    elsewhere("SecondHash", TWO_HASH,
              "pub fn get(m: StorageBase<Map<super::P, u8>>, k: super::P) -> u8 { m.entry(k).read() }", "m: Map<P, u8>,",
              {"m[P]": UNKNOWN}, "self.m.entry(P { a: 1, b: 2 }).write(5);", out("self.m.entry(P { a: 1, b: 2 }).read()"),
              out("crate::MODULE::logic::get(self.m, P { a: 1, b: 2 })")),
    # The second impl needs an impl of another trait, which only some modules name.
    Case("PackingWithHelper", (HELPED_USE, "x: P,"), (HELPED_USE, "x: P,"), {"x": UNKNOWN}, put(x="P { a: 1, b: 2 }"),
         out("self.x.read()"), out("crate::helped::logic::get(self.x)"),
         parts=(HELPED.replace("USED", "ab::AB"), HELPED.replace("USED", "ba::BA")), agree=False),
    # The helper is for the type of a member, and in the second case one more helper is between them.
    *[Case(name, (use, "x: P,"), (use, "x: P,"), {"x": UNKNOWN}, put(x="P { a: 1, b: 2 }"), out("self.x.read()"),
           out(f"crate::{name.lower()}::logic::get(self.x)"),
           parts=(text.replace("USED", "o1::O1"), text.replace("USED", "o2::O2")), agree=False)
      for name, bound, more in (("PackingWithMemberHelper", "super::Slot<u8>", ""),
                                ("PackingWithDeepHelper", "super::Middle", "use crate::packingwithdeephelper::mid::M;"))
      for text in [MEMBER_HELPED.replace("MODULE", name.lower()).replace("BOUND", bound)]
      for use in ["use crate::MODULE::P; use crate::MODULE::pack::I; use crate::MODULE::o1::O1;"
                  .replace("MODULE", name.lower()) + more]],
    # No member has the type argument, and the code writes such values into the felts.
    Case("SpareArgument", (BUFFER.replace("KINDS", "A, B"), "q: Buffer<E>,"),
         (BUFFER.replace("KINDS", "#[default] A, B"), "q: Buffer<E>,"), {"q": UNKNOWN},
         "starknet::Store::<E>::write_at_offset(0, self.q.as_ptr().__storage_pointer_address__, 1, E::A).unwrap();",
         BUFFER_READ, agree=False),
    Case("SpareArgumentEqual", (BUFFER.replace("KINDS", "A, B"), "q: Buffer<E>,"),
         (BUFFER.replace("KINDS", "A, B"), "q: Buffer<E>,"), {"q": SAME},
         "starknet::Store::<E>::write_at_offset(0, self.q.as_ptr().__storage_pointer_address__, 1, E::A).unwrap();",
         BUFFER_READ, agree=True),
    # The type inside of an `Array` or a `Box` has names too, and its code has none.
    Case("ListEqual", (LIST_AB, "l: Array<S>,"), (LIST_AB, "l: Array<S>,"), {"l": SAME},
         "self.l.write(array![S { a: 1, b: 2 }]);", out("*self.l.read().at(0).a"), agree=True),
    Case("ListMembersSwapped", (LIST_AB, "l: Array<S>,"), (LIST_BA, "l: Array<S>,"), {"l": UNKNOWN},
         "self.l.write(array![S { a: 1, b: 2 }]);", out("*self.l.read().at(0).a"), agree=False),
    Case("ListMemberRenamed", (LIST_AB, "l: Array<S>,"), (LIST_AC, "l: Array<S>,"), {"l": UNKNOWN},
         "self.l.write(array![S { a: 1, b: 2 }]);", out("*self.l.read().at(0).a")),
    Case("ListVariantsSwapped", (STORE + "enum E { A, B }" + LIST, "l: Array<E>,"),
         (STORE + "enum E { B, A }" + LIST, "l: Array<E>,"), {"l": UNKNOWN}, "self.l.write(array![E::A]);",
         "out.append(match *self.l.read().at(0) { E::A => 'A', E::B => 'B' });", agree=False),
    Case("ListInAMap", (LIST_AB, "l: Map<u8, Array<S>>,"), (LIST_BA, "l: Map<u8, Array<S>>,"), {"l[u8]": UNKNOWN},
         "self.l.entry(1).write(array![S { a: 1, b: 2 }]);", out("*self.l.entry(1).read().at(0).a"), agree=False),
    wrapped("PackedList", "Array<S>", "*value.l.at(0)", "array![one]", "*self.p.read().l.at(0).a"),
    wrapped("PackedBox", "Box<S>", "value.l.unbox()", "BoxTrait::new(one)", "self.p.read().l.unbox().a"),
    Case("PackedTree", (TREE, "t: Tree,"), (TREE, "t: Tree,"), {"t": SAME},
         "self.t.write(Tree { value: 5, below: array![] });", out("self.t.read().value"), agree=True),
    Case("PackedTreeSwapped", (TREE, "t: Tree,"), (TREE.replace("value: u8, below: Array<Tree>", "below: Array<Tree>, value: u8"),
         "t: Tree,"), {"t": UNKNOWN}, "self.t.write(Tree { value: 5, below: array![] });", out("self.t.read().value")),

    # An enum without variants.
    never("NeverEqual", "", SAME, True),
    never("NeverGetsVariants", "#[default] A, B", CHANGED, False),
    never("NeverInAVariant", "#[default] A", CHANGED, False, rest=EITHER, value="E::X"),
    never("NeverAndANewMember", "", FITS, True, change=("b: u8", "b: u8, c: u8")),
    never("NeverAsAMember", "", CHANGED, False, change=("b: u8", "b: u8, c: N")),
    Case("NeverInAMap", (NEVER.replace("VARIANTS", ""), "m: Map<u8, (Option<N>, u8)>,"),
         (NEVER.replace("VARIANTS", "#[default] A, B"), "m: Map<u8, (Option<N>, u8)>,"), {"m[u8]": CHANGED},
         "self.m.entry(1).write((None, 9));", "let (_, b) = self.m.entry(1).read(); " + out("b"), agree=False),
    # No value of `I` can be there, and the member after `n` is at the same place in both versions.
    Case("NeverNextToAMember", *((NEVER.replace("VARIANTS", "") + STORE.replace("PartialEq, ", "")
         + "struct I { a: u8, n: N, b: u8 }", "m: Option<I>, y: u8,"),) * 2, {"m": SAME, "y": SAME},
         "self.m.write(None); self.y.write(3);", out("self.m.read().is_none()", "self.y.read()"), agree=True),

    # A dispatcher is a struct around an address, with a store of the core library.
    plain("Alias", "Amount", "Amount", CHANGED, "500", types=("type Amount = u16;", "type Amount = u8;"), agree=False),
    plain("Constant", "[u8; N]", "[u8; N]", CHANGED, "[1, 2]", types=("const N: usize = 2;", "const N: usize = 1;"),
          agree=False),

    # Maps.
    Case("Map", ("", "m: Map<u8, u8>,"), ("", "m: Map<u8, u8>,"), {"m[u8]": SAME}, "self.m.write(1, 2);",
         out("self.m.read(1)"), agree=True),
    Case("KeyWider", ("", "m: Map<u8, u8>,"), ("", "m: Map<u64, u8>,"), {"m[u64]": FITS}, "self.m.write(1, 2);",
         out("self.m.read(1)"), agree=True),
    Case("KeyNarrower", ("", "m: Map<u64, u8>,"), ("", "m: Map<u8, u8>,"), {"m[u8]": CHANGED}, "self.m.write(1, 2);",
         out("self.m.read(1)")),
    Case("KeyToU256", ("", "m: Map<u128, u8>,"), ("", "m: Map<u256, u8>,"), {"m[u256]": CHANGED},
         "self.m.write(1, 2);", out("self.m.read(1)"), agree=False),
    Case("KeysNested", ("", "m: Map<(u8, u16), u8>,"), ("", "m: Map<u8, Map<u16, u8>>,"), {"m[u8][u16]": SAME},
         "self.m.write((1, 2), 3);", out("self.m.read((1, 2))"), out("self.m.entry(1).entry(2).read()"), agree=True),
    Case("KeysSwapped", ("", "m: Map<(u8, ContractAddress), u8>,"), ("", "m: Map<(ContractAddress, u8), u8>,"),
         {"m[(ContractAddress, u8)]": CHANGED}, "self.m.write((1, 2.try_into().unwrap()), 3);",
         out("self.m.read((1, 2.try_into().unwrap()))"), out("self.m.read((2.try_into().unwrap(), 1))"), agree=False),
    Case("KeyMembersSwapped", ("#[derive(Copy, Drop, Hash)] struct K { a: u8, b: u8 }", "m: Map<K, u8>,"),
         ("#[derive(Copy, Drop, Hash)] struct K { b: u8, a: u8 }", "m: Map<K, u8>,"), {"m[K]": CHANGED},
         "self.m.write(K { a: 1, b: 2 }, 3);", out("self.m.read(K { a: 1, b: 2 })"), agree=False),
    Case("KeyMemberAdded", ("#[derive(Copy, Drop, Hash)] struct K { a: u8 }", "m: Map<K, u8>,"),
         ("#[derive(Copy, Drop, Hash)] struct K { a: u8, b: u8 }", "m: Map<K, u8>,"), {"m[K]": CHANGED},
         "self.m.write(K { a: 1 }, 3);", out("self.m.read(K { a: 1 })"), out("self.m.read(K { a: 1, b: 0 })"),
         agree=False),
    Case("KeyAdded", ("", "m: Map<u8, u8>,"), ("", "m: Map<(u8, u8), u8>,"), {"m[(u8, u8)]": CHANGED},
         "self.m.write(1, 3);", out("self.m.read(1)"), out("self.m.read((1, 0))"), agree=False),
    Case("PlainToMap", ("", "m: u8,"), ("", "m: Map<u8, u8>,"), {"m[u8]": CHANGED}, put(m="3"), out("self.m.read()"),
         out("self.m.read(0)"), agree=False),
    Case("KeyToFelt", ("", "m: Map<ContractAddress, u8>,"), ("", "m: Map<felt252, u8>,"), {"m[felt252]": FITS},
         "self.m.write(1.try_into().unwrap(), 2);", out("self.m.read(1.try_into().unwrap())"), out("self.m.read(1)"),
         agree=True),
    Case("KeyHash", (HASHED.replace("EXTRA", "0"), "m: Map<K, u8>,"), (HASHED.replace("EXTRA", "1"), "m: Map<K, u8>,"),
         {"m[K]": UNKNOWN}, "self.m.write(K { a: 1 }, 2);", out("self.m.read(K { a: 1 })"), agree=False),
    Case("KeyHashEqual", (HASHED.replace("EXTRA", "1"), "m: Map<K, u8>,"),
         (HASHED.replace("EXTRA", "1"), "m: Map<K, u8>,"), {"m[K]": SAME}, "self.m.write(K { a: 1 }, 2);",
         out("self.m.read(K { a: 1 })"), agree=True),
    Case("EnumInAMap", (STORE + "enum E { A, B }", "m: Map<u8, E>,"), (STORE + "enum E { #[default] A, B }",
         "m: Map<u8, E>,"), {"m[u8]": CHANGED}, "self.m.write(1, E::A);", "out.append(match self.m.read(1) { E::A => 'A', E::B => 'B' });",
         agree=False),
    Case("MapValue", ("", "m: Map<u8, u16>,"), ("", "m: Map<u8, u8>,"), {"m[u8]": CHANGED}, "self.m.write(1, 500);",
         out("self.m.read(1)"), agree=False),

    # Vectors.
    Case("VecEqual", ("", "v: Vec<u8>,"), ("", "v: Vec<u8>,"), {"v.len()": SAME, "v[u64]": SAME}, "self.v.push(5);",
         out("self.v.len()", "self.v[0].read()"), agree=True),
    Case("VecElement", ("", "v: Vec<u16>,"), ("", "v: Vec<u8>,"), {"v.len()": SAME, "v[u64]": CHANGED},
         "self.v.push(500);", out("self.v.len()", "self.v[0].read()"), agree=False),
    Case("VecToMap", ("", "v: Vec<u8>,"), ("", "v: Map<u64, u8>,"), {"v.len()": REMOVED, "v[u64]": SAME},
         "self.v.push(5);", out("self.v[0].read()"), out("self.v.read(0)"), agree=True),
    Case("MapToVec", ("", "v: Map<u64, u8>,"), ("", "v: Vec<u8>,"), {"v.len()": NEW, "v[u64]": CHANGED},
         "self.v.write(0, 5);", out("self.v.read(0)"), out("self.v[0].read()"), agree=False),
    Case("PlainToVec", ("", "v: u64,"), ("", "v: Vec<u8>,"), {"v": None}, put(v="5"), out("0_u8"), out("self.v.len()"),
         agree=False),

    Case("VecToPlain", ("", "v: Vec<u8>,"), ("", "v: u64,"), {"v": None}, "self.v.push(5);", out("0_u8"),
         out("self.v.read()"), agree=False),

    # Storage nodes.
    node("NodeEqual", "a: u8, b: u8", "b: u8, a: u8", {"n.a": SAME, "n.b": SAME}, put(**{"n.a": "1", "n.b": "2"}),
         out("self.n.a.read()", "self.n.b.read()"), agree=True),
    node("NodeMember", "a: u8, b: u8", "a: u8, c: u8", {"n.a": SAME, "n.c": CHANGED},
         put(**{"n.a": "1", "n.b": "2"}), out("self.n.a.read()", "self.n.b.read()"),
         out("self.n.a.read()", "self.n.c.read()"), agree=False),
    node("NodeType", "a: u16, b: u8", "a: u8, b: u8", {"n.a": CHANGED, "n.b": SAME},
         put(**{"n.a": "500", "n.b": "2"}), out("self.n.a.read()", "self.n.b.read()"), agree=False),
    # A flat member is where its node is, so another member of the node can get its address.
    node("NodeFlat", "a: u8, #[flat] b: u8", "a: u8, #[flat] c: u16", {"n.a": SAME, "n.c": FITS},
         put(**{"n.a": "1", "n.b": "2"}), out("self.n.a.read()", "self.n.b.read()"),
         out("self.n.a.read()", "self.n.c.read()"), agree=True),
    node("NodeNotFlat", "a: u8, #[flat] b: u8", "a: u8, b: u8", {"n.a": SAME, "n.b": CHANGED},
         put(**{"n.a": "1", "n.b": "2"}), out("self.n.a.read()", "self.n.b.read()"), agree=False),
    Case("NodeInAMap", (NODE.replace("NODE", "m: Map<u8, u16>, x: u8"), "n: Map<u8, N>,"),
         (NODE.replace("NODE", "m: Map<u8, u8>, x: u8"), "n: Map<u8, N>,"), {"n[u8].m[u8]": CHANGED, "n[u8].x": SAME},
         "self.n.entry(1).m.entry(2).write(500);", out("self.n.entry(1).m.entry(2).read()"), agree=False),
    # A struct has its members side by side, and a node hashes their names.
    Case("StructToNode", (STORE + "struct N { a: u8, b: u8 }", "n: N,"),
         (NODE.replace("NODE", "a: u8, b: u8"), "n: N,"), {"n": None}, put(n="N { a: 1, b: 2 }"),
         out("self.n.a.read()", "self.n.b.read()"), agree=False),

    # Components.
    Case("Component", ("", "#[substorage(v0)] part: crate::ComponentPart::Storage,"),
         ("", "#[substorage(v0)] part: crate::ComponentPart::Storage,"), {"part.x": CHANGED, "part.y": SAME},
         "self.part.x.write(500); self.part.y.write(2);", out("self.part.x.read()", "self.part.y.read()"),
         parts=(part("ComponentPart", "pub x: u16, pub y: u8,"), part("ComponentPart", "pub x: u8, pub y: u8,")),
         items=(using("ComponentPart"), using("ComponentPart")), agree=False),
    # The name of a component is in no address, so its members can come from anywhere.
    Case("IntoAComponent", ("", "owner: u8,"), ("", "#[substorage(v0)] part: crate::IntoPart::Storage,"),
         {"part.owner": SAME}, put(owner="5"), out("self.owner.read()"), out("self.part.owner.read()"),
         parts=("", part("IntoPart", "pub owner: u8,")), items=("", using("IntoPart")), agree=True),
    # The new component uses the address of an old variable for something else.
    Case("ComponentTakesAName", ("", "total: u256,"),
         ("", "#[substorage(v0)] part: crate::TakesPart::Storage,"), {"part.total": CHANGED}, put(total="5"),
         out("self.total.read().low"), out("self.part.total.read()"),
         parts=("", part("TakesPart", "pub total: bool,")), items=("", using("TakesPart")), agree=False),
    Case("ComponentRenamed", ("", "#[substorage(v0)] part: crate::RenamedPart::Storage,"),
         ("", "#[substorage(v0)] other: crate::RenamedPart::Storage,"), {"other.x": SAME}, "self.part.x.write(5);",
         out("self.part.x.read()"), out("self.other.x.read()"),
         parts=(part("RenamedPart", "pub x: u8,"),) * 2,
         items=(using("RenamedPart"), using("RenamedPart", "other", "OtherEvent")), agree=True),
    Case("ComponentGone", ("", "x: u8, #[substorage(v0)] part: crate::GonePart::Storage,"), ("", "x: u8,"),
         {"x": SAME, "part.y": REMOVED}, "self.x.write(1); self.part.y.write(5);", out("self.x.read()"),
         parts=(part("GonePart", "pub y: u8,"), ""), items=(using("GonePart"), "")),
    Case("TwoAtOneAddress",
         ("", "x: u8,"), ("", "x: u8, #[substorage(v0)] part: crate::SharedPart::Storage,"), {"x": None},
         put(x="1"), out("self.x.read()"), parts=("", part("SharedPart", "pub x: u8,")),
         items=("", "#[allow(starknet::colliding_storage_paths)]\n" + using("SharedPart"))),

    # A new variable reads an empty cell, and not every type can.
    Case("NewEnum", ("", "x: u8,"), ("#[allow(starknet::store_no_default_variant)]\n" + STORE + "enum E { A, B }",
         "x: u8, e: E,"), {"x": SAME, "e": CHANGED}, put(x="1"), out("0_u8"), out("self.e.read()"), agree=False),
    Case("NewEnumWithADefault", ("", "x: u8,"), (STORE + "enum E { #[default] A, B }", "x: u8, e: E,"),
         {"x": SAME, "e": NEW}, put(x="1"), out("0_u8"), out("self.e.read()"), agree=True),
    Case("NewNonZero", ("", "x: u8,"), ("", "x: u8, n: NonZero<u64>,"), {"x": SAME, "n": CHANGED}, put(x="1"),
         out("0_u8"), out("Into::<_, u64>::into(self.n.read())"), agree=False),
    Case("NewNonZeroInAStruct", ("", "x: u8,"), ("#[derive(Drop, starknet::Store)] struct S { a: u8, b: NonZero<u64> }",
         "x: u8, s: S,"), {"x": SAME, "s": CHANGED}, put(x="1"), out("0_u8"), out("self.s.read().a"), agree=False),
    Case("NewPacked", ("", "x: u8,"), (PACK_AB, "x: u8, p: P,"), {"x": SAME, "p": UNKNOWN}, put(x="1"),
         out("0_u8", "0_u8"), out("self.p.read()"), agree=True),
    Case("NewEnumInAMap", ("", "x: u8,"), ("#[allow(starknet::store_no_default_variant)]\n" + STORE + "enum E { A, B }",
         "x: u8, m: Map<u8, E>,"), {"x": SAME, "m[u8]": NEW}, put(x="1"), out("self.x.read()")),
    # The length of a vector is in the cell where a plain variable with this name has its value.
    Case("LengthAsAVariable", ("", "v: Vec<u8>,"), ("", '#[allow(starknet::colliding_storage_paths)] v: Vec<u8>,'
         ' #[rename("v")] n: u64,'), {"v.len()": SAME, "v[u64]": SAME, "n": UNKNOWN}, "self.v.push(5); self.v.push(6);",
         out("0_u8"), out("self.n.read()"), agree=False),
    Case("LengthInAComponent", ("", "#[substorage(v0)] part: crate::VotesPart::Storage,"),
         ("", "#[substorage(v0)] part: crate::VotesPart::Storage, votes: u64,"),
         {"part.votes.len()": SAME, "part.votes[u64]": SAME, "votes": UNKNOWN}, "self.part.votes.push(5);",
         out("0_u8"), out("self.votes.read()"), parts=(part("VotesPart", "pub votes: Vec<u8>,"),) * 2,
         items=(using("VotesPart"), "#[allow(starknet::colliding_storage_paths)]\n" + using("VotesPart")), agree=False),
    # A key of a map can be the hash of the name of a new member.
    node("KeyIsAMember", "a: u8, #[flat] m: Map<felt252, u8>", "a: u8, #[flat] m: Map<felt252, u8>, c: u8",
         {"n.a": SAME, "n.m[felt252]": SAME, "n.c": UNKNOWN}, 'self.n.m.entry(selector!("c")).write(5);', out("0_u8"),
         out("self.n.c.read()"), agree=False),
    node("KeyIsTooSmall", "a: u8, #[flat] m: Map<u128, u8>", "a: u8, #[flat] m: Map<u128, u8>, c: u8",
         {"n.a": SAME, "n.m[u128]": SAME, "n.c": NEW}, "self.n.m.entry(1).write(5);", out("0_u8"),
         out("self.n.c.read()"), agree=True),

    # More than one thing at a time.
    plain("DispatcherToAddress", "IOneDispatcher", "ContractAddress", SAME,
          "IOneDispatcher { contract_address: 5.try_into().unwrap() }", types=(ONE, ""), agree=True),
    plain("OtherDispatcher", "IOneDispatcher", "ITwoDispatcher", SAME,
          "IOneDispatcher { contract_address: 5.try_into().unwrap() }", types=(ONE, ONE.replace("IOne", "ITwo")),
          agree=True),
    plain("DispatcherToLibrary", "IOneDispatcher", "IOneLibraryDispatcher", UNKNOWN,
          "IOneDispatcher { contract_address: 5.try_into().unwrap() }", types=(ONE, ONE)),
    plain("NamedHalves", "u256", "H", SAME, "0x500000000000000000000000000000006",
          types=("", STORE + "struct H { low: u128, high: u128 }"), agree=True),
    plain("ShortTextToFelt", "bytes31", "felt252", FITS, "'abc'.try_into().unwrap()", agree=True),
    plain("NumberToShortText", "u64", "bytes31", UNKNOWN, "5"),
    plain("OptionInOption", "Option<Option<u8>>", "Option<Option<u16>>", FITS, "Some(Some(5))", agree=True),
    plain("OptionLosesOne", "Option<Option<u8>>", "Option<u8>", CHANGED, "Some(None)",
          "show(ref out, self.x.read()); " + out("self.y.read()"), agree=False),
    Case("TextThenMember", (DROP + "struct S { a: ByteArray, b: u8 }", "s: S,"),
         (DROP + "struct S { a: ByteArray, b: u8, c: ByteArray }", "s: S,"), {"s": FITS},
         put(s='S { a: "a text that is longer than thirty-one characters", b: 2 }'),
         out("self.s.a.read()", "self.s.b.read()"), agree=True),
    Case("TextToFelt", (DROP + "struct S { a: ByteArray, b: u8 }", "s: S,"),
         (DROP + "struct S { a: felt252, b: u8 }", "s: S,"), {"s": CHANGED}, put(s='S { a: "hello", b: 2 }'),
         out("self.s.a.read()", "self.s.b.read()"), agree=False),
    # The payload of a variant is behind a member that did not change.
    Case("EnumGrowsAtTheEnd", (STORE + "enum E { A: u8, B }\n" + STORE + "struct S { b: u8, e: E }", "s: S,"),
         (STORE + "enum E { A: u8, B, C: u256 }\n" + STORE + "struct S { b: u8, e: E }", "s: S,"), {"s": FITS},
         put(s="S { b: 5, e: E::A(6) }"),
         "show(ref out, self.s.b.read()); if let E::A(v) = self.s.e.read() { show(ref out, v); }", agree=True),
    Case("EnumGrowsInside", (STORE + "enum E { A: u8, B }\n" + STORE + "struct S { e: E, b: u8 }", "s: S,"),
         (STORE + "enum E { A: u8, B, C: u256 }\n" + STORE + "struct S { e: E, b: u8 }", "s: S,"), {"s": CHANGED},
         put(s="S { e: E::A(6), b: 5 }"), out("self.s.b.read()"), agree=False),
    Case("EnumKeepsItsSize", (STORE + "enum E { A: u8, B: u256 }\n" + STORE + "struct S { e: E, b: u8 }", "s: S,"),
         (STORE + "enum E { A: u8, B: u256, C: (u8, u8) }\n" + STORE + "struct S { e: E, b: u8 }", "s: S,"),
         {"s": FITS}, put(s="S { e: E::A(6), b: 5 }"), out("self.s.b.read()"), agree=True),
    # Elements that grow move the ones after them.
    Case("ArrayOfStructs", (STORE + "struct I { a: u8 }", "x: [I; 2],"), (STORE + "struct I { a: u8, b: u8 }", "x: [I; 2],"),
         {"x": CHANGED}, put(x="[I { a: 1 }, I { a: 2 }]"),
         "let [p, q] = self.x.read(); " + out("p.a", "q.a"), agree=False),
    Case("VecOfStructs", (STORE + "struct I { a: u8 }", "v: Vec<I>,"), (STORE + "struct I { a: u8, b: u8 }", "v: Vec<I>,"),
         {"v.len()": SAME, "v[u64]": FITS}, "self.v.push(I { a: 1 }); self.v.push(I { a: 2 });",
         out("self.v[0].a.read()", "self.v[1].a.read()"), agree=True),
    Case("VecInAMap", ("", "m: Map<u8, Vec<u16>>,"), ("", "m: Map<u8, Vec<u8>>,"),
         {"m[u8].len()": SAME, "m[u8][u64]": CHANGED}, "self.m.entry(1).push(500);", out("self.m.entry(1)[0].read()"),
         agree=False),
    Case("MapInAVec", ("", "v: Vec<Map<u8, u8>>,"), ("", "v: Vec<Map<ContractAddress, u8>>,"),
         {"v.len()": SAME, "v[u64][ContractAddress]": UNKNOWN}, "self.v.allocate().write(1, 5);",
         out("self.v[0].read(1)"), out("self.v[0].read(1.try_into().unwrap())")),
    Case("KeyVariantsSwapped", (KEY_ENUM.replace("VARIANTS", "A, B"), "m: Map<K, u8>,"),
         (KEY_ENUM.replace("VARIANTS", "B, A"), "m: Map<K, u8>,"), {"m[K]": UNKNOWN}, "self.m.write(K::A, 5);",
         out("self.m.read(K::A)"), agree=False),
    Case("KeyVariantAdded", (KEY_ENUM.replace("VARIANTS", "A, B"), "m: Map<K, u8>,"),
         (KEY_ENUM.replace("VARIANTS", "A, B, C"), "m: Map<K, u8>,"), {"m[K]": UNKNOWN}, "self.m.write(K::A, 5);",
         out("self.m.read(K::A)")),
    Case("KeyOfBool", ("", "m: Map<bool, u8>,"), ("", "m: Map<u8, u8>,"), {"m[u8]": FITS}, "self.m.write(true, 5);",
         out("self.m.read(true)"), out("self.m.read(1)"), agree=True),
    Case("KeySigned", ("", "m: Map<i8, u8>,"), ("", "m: Map<u8, u8>,"), {"m[u8]": CHANGED}, "self.m.write(-1, 5);",
         out("self.m.read(-1)"), out("self.m.read(255)"), agree=False),
    Case("KeyMemberInside", ("#[derive(Copy, Drop, Hash)] struct I { x: u8 }\n"
                             "#[derive(Copy, Drop, Hash)] struct K { a: I, b: u8 }", "m: Map<K, u8>,"),
         ("#[derive(Copy, Drop, Hash)] struct I { x: u8, y: u8 }\n"
          "#[derive(Copy, Drop, Hash)] struct K { a: I, b: u8 }", "m: Map<K, u8>,"), {"m[K]": CHANGED},
         "self.m.write(K { a: I { x: 1 }, b: 2 }, 5);", out("self.m.read(K { a: I { x: 1 }, b: 2 })"),
         out("self.m.read(K { a: I { x: 1, y: 0 }, b: 2 })"), agree=False),
    node("NodeInANode", "a: u8, i: I", "a: u8, i: I", {"n.a": SAME, "n.i.x": CHANGED}, put(**{"n.a": "1", "n.i.x": "500"}),
         out("self.n.a.read()", "self.n.i.x.read()"), agree=False,
         more=("#[starknet::storage_node] struct I { x: u16 }\n", "#[starknet::storage_node] struct I { x: u8 }\n")),
    node("NodeVariableRenamed", "a: u8", "a: u8", {"n.a": SAME}, put(**{"n.a": "1"}), out("self.n.a.read()"), agree=True),
    # The packed value is part of a struct, so more than one type decides.
    Case("PackedInside", (HELPER.replace("SHIFT", "0x100") + STORE.replace("PartialEq, ", "") + "struct S { a: u8, p: P }",
         "m: Map<u8, S>,"), (HELPER.replace("SHIFT", "0x1000") + STORE.replace("PartialEq, ", "")
         + "struct S { a: u8, p: P }", "m: Map<u8, S>,"), {"m[u8]": UNKNOWN},
         "self.m.write(1, S { a: 1, p: P { a: 1, b: 2 } });", out("self.m.read(1)"), agree=False),
]
