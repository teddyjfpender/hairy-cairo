#!/usr/bin/env python3
"""Names with another meaning in contract sources (docs/spec/24-source-to-sierra.md, section 24.8.4).

For each name that the reader of contracts knows, and for each place where a source can use it, this tool writes a small
contract that gives the name another meaning there. The official compiler builds it. If the class differs from the one of the
plain contract, `hc-check contract-source` must refuse the changed source with the plain class, and the plain source with the
changed class. The changed source with its own class may be accepted or refused. What the compiler rejects is counted.
"""
import hashlib
import itertools
import json
import os
import re
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from pathlib import Path
from shutil import rmtree

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from _common import UPSTREAM_VERSION  # noqa: E402
from check_contract_source import Source, build, tools, verdict  # noqa: E402
from starknet_host_script import require  # noqa: E402

RECORD = ROOT / "conformance/contract-source/names.json"
# Without --update, one case of so many is compiled again.
EVERY = 40
# How the record writes the result of a case.
MARKS = {"rejected": ".", "rejected, and accepted with the plain class": "!", "equal": "=", "refused": "x", "followed": "o"}
STORE = "use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};"
A = "starknet::ContractAddress"

# A contract with one entry point. Each hole is a place where a case can stand.
UNIT = """@FILE@
#[starknet::interface]
trait IO@IOG@ { @IOF@ }
pub mod Q {
    @Q@
}
pub mod D {
    @D@
    @DE@
}
#[starknet::interface]
trait IK<T> { fn f(ref self: T, x: core::integer::u128) -> core::felt252; }
#[starknet::contract]
pub mod k {
    @USES@
    @STORE@
    @CONTRACT@
    pub mod M {
        @M@
        @MC@
    }
    component!(path: parts::part::C, storage: c, event: CE);
    impl CInner = parts::part::C::Inner<ContractState>;
    #[storage]
    struct Storage { @VAR@ w: u128, z: felt252, #[substorage(v0)] c: parts::part::C::Storage }
    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event { CE: parts::part::C::Event, @EVENT@ }
    @ITEMS@
    #[abi(embed_v0)]
    impl K of super::IK<ContractState> {
        fn f(ref self: ContractState@SELF@, x: u128) -> felt252 {
            self.w.write(x);
            @BODY@
        }
    }
}
"""
PART = """@PQ@
#[starknet::component]
pub mod C {
    @PUSES@
    @PSTORE@
    @COMPONENT@
    #[storage]
    pub struct Storage { @PVAR@ pub u: u128 }
    #[event]
    #[derive(Drop, starknet::Event)]
    pub enum Event {}
    #[generate_trait]
    pub impl Inner<@G@, +HasComponent<@G@>> of InnerTrait<@G@> {
        fn go(ref self: ComponentState<@G@>, x: u128) -> felt252 {
            self.u.write(x);
            @PBODY@
        }
        fn clone(ref self: ComponentState<@G@>, a: u128) -> felt252 { self.u.write(a); 9 }
    }
}
"""


def written(holes):
    """The files of a contract."""
    holes = {"IOG": "<T>", "IOF": "fn g(self: @T) -> u128;", "BODY": "1", "PBODY": "1", "G": "S", "STORE": STORE, "PSTORE": STORE} | holes
    if "@" in holes["IOG"]:
        raise ValueError(holes)
    fill = lambda text: re.sub(r"@([A-Z]+)@", lambda m: holes.get(m[1], ""), text)  # noqa: E731
    return {"unit": fill(UNIT), "parts": "pub mod part;\n", "parts::part": fill(PART)}


# ---- Names of types. The code below compiles for each of them, and its meaning depends on the type.
SIZES = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "u128": 128, "usize": 32, "u256": 256}
TYPES = [*SIZES, "felt252", "i8", "i128", "bool", "ContractAddress"]
CORE = {"u8": "core::integer::u8", "u64": "core::integer::u64", "u128": "core::integer::u128", "u256": "core::integer::u256",
        "felt252": "core::felt252", A: A}
SAME = "let a: {n} = Zero::zero(); let b: {n} = self.v.read(); if a == b {{ 1 }} else {{ 2 }}"
ZERO = "use core::num::traits::Zero;"


def type_places(name):
    """Each place with the holes of the plain contract, and the hole and the way of a declaration there."""
    need = f"use {A};" if name == "ContractAddress" else ""
    if name == "bool":
        use = {"VAR": "v: bool,", "BODY": "if self.v.read() { 1 } else { 2 }"}
        part = {"PVAR": "pub v: bool,", "PBODY": "if self.v.read() { 1 } else { 2 }", "BODY": "self.c.go(x)"}
    else:
        use = {"VAR": f"v: {name},", "BODY": SAME.format(n=name), "USES": ZERO}
        part = {"PVAR": f"pub v: {name},", "PBODY": SAME.format(n=name), "PUSES": ZERO, "BODY": "self.c.go(x)"}
    call = {"IOF": f"fn g(self: @T) -> {name};", "USES": "use super::{IODispatcher, IODispatcherTrait}; use starknet::get_caller_address;",
            "BODY": "let o = IODispatcher { contract_address: get_caller_address() }; let _y = o.g(); 7"}
    event = {"DE": f"#[derive(Drop, starknet::Event)] pub struct E {{ pub a: {name} }}", "USES": "use super::D::E;", "EVENT": "E: E,",
             "BODY": {"bool": "self.emit(E { a: true }); 1", A[10:]: "self.emit(E { a: starknet::get_caller_address() }); 1"}.get(
                 name, "let v = 5; let w = v - 6; self.emit(E { a: w }); 1")}
    yield "contract", use, "CONTRACT", need
    yield "component", part, "COMPONENT", need
    yield "interface", call, "FILE", need
    yield "event struct", event, "D", need
    # The code that Cairo makes for a contract, an interface or an event uses `felt252`, so another meaning of it is valid only here.
    if name in SIZES or name == "felt252":
        top = 2 ** SIZES.get(name, 8) - 1
        yield ("constants", {"MC": f"pub const X: {name} = {top};", "BODY": "let y = M::X + 1; if y == 0 { 1 } else { 2 }"}, "M", need)
    given = {"bool": "helper(true)", A[10:]: "helper(starknet::get_caller_address())"}.get(name, "helper(5)")
    text = {"bool": "if a { 1 } else { 2 }", A[10:]: "if a.is_zero() { 1 } else { 2 }"}.get(name, "let b = a - 6; if b == 0 { 1 } else { 2 }")
    yield "parameter type", {"BODY": given, "ITEMS": f"#[inline(never)] fn helper(a: {name}) -> felt252 {{ {text} }}", "USES": ZERO}, "CONTRACT", need


def type_cases(name):
    for place, holes, hole, need in type_places(name):
        if need:
            holes = holes | {hole: need}
        # The component is in another crate.
        far, crate = ("PQ", "crate::part") if place == "component" else ("Q", "crate::Q")
        for other, path in CORE.items():
            if other.split("::")[-1] == name:
                continue
            yield f"{place}: `use {path} as {name}`", holes, holes | {hole: f"use {path} as {name};"}
            yield f"{place}: a type in another module", holes, holes | {hole: f"use {crate}::Other as {name};", far: f"pub use {path} as Other;"}
        yield f"{place}: `use` of everything", holes, holes | {hole: f"use {crate}::*;", far: f"pub use core::felt252 as {name};"}
        yield f"{place}: a struct", holes, holes | {hole: f"#[derive(Copy, Drop, Serde, PartialEq, starknet::Store)] pub struct {name} {{ pub a: felt252 }}"}
        yield f"{place}: `type`", holes, holes | {hole: f"pub type {name} = core::felt252;"}
    # A generic parameter with the name.
    call = {"USES": "use super::{IODispatcher, IODispatcherTrait}; use starknet::get_caller_address;",
            "BODY": "let o = IODispatcher { contract_address: get_caller_address() }; let _y = o.g(); 7"}
    if name == "ContractAddress":
        call["FILE"] = f"use {A};"
    plain = call | {"IOF": f"fn g(self: @T) -> {name};"}
    yield "generic parameter of an interface", plain, call | {"IOG": f"<{name}>", "IOF": f"fn g(self: @{name}) -> {name};"}
    part = {"PUSES": f"use {A};" if name == "ContractAddress" else "", "BODY": "self.c.go(x)", "PBODY": f"let a: Option<{name}> = Option::None; if a.is_none() {{ 1 }} else {{ 2 }}"}
    yield "generic parameter of a component", part, part | {"G": name}


# ---- Names of values, functions, variants, traits and modules: code that uses the name, with the imports that it needs.
VALUES = {
    "None": [("", "let o: Option<u128> = None; match o { Option::Some(z) => z.into(), Option::None => 1 }"),
             ("", "let o: Option<u128> = if x == 1 { Option::Some(x) } else { Option::None }; match o { None => 4, Some(z) => z.into() }")],
    "Some": [("", "let o: Option<u128> = Some(x); match o { Option::Some(z) => z.into(), Option::None => 1 }")],
    "Ok": [("", "let o: Result<u128, felt252> = Ok(x); match o { Result::Ok(z) => z.into(), Result::Err(e) => e }")],
    "Err": [("", "let o: Result<u128, felt252> = Err(8); match o { Result::Ok(z) => z.into(), Result::Err(e) => e }")],
    "Option": [("", "let o = Option::Some(x); match o { Option::Some(z) => z.into(), Option::None => 1 }"),
               ("", "let o: Option<u128> = Some(x); o.unwrap().into()")],
    "Result": [("", "let o: Result<u128, felt252> = Result::Err(8); match o { Result::Ok(z) => z.into(), Result::Err(e) => e }")],
    "assert": [("", "assert(x > 1, 'no'); 1")],
    "panic": [("", "if x > 1 { panic(array!['no']); } 1")],
    "array": [("", "if x > 1 { panic(array!['no']); } 1")],
    "DivRem": [("", "let (q, r) = DivRem::div_rem(x, 3); if q > r { 1 } else { 2 }")],
    "NonZero": [("", "let n: NonZero<u128> = 3; let (q, r) = DivRem::div_rem(x, n); if q > r { 1 } else { 2 }")],
    "Zero": [(ZERO, "let a: u128 = Zero::zero(); if a == x { 1 } else { 2 }"), (ZERO, "if x.is_zero() { 1 } else { 2 }")],
    "Bounded": [("use core::num::traits::Bounded;", "if x == Bounded::MAX { 1 } else { 2 }")],
    "get_caller_address": [("use starknet::get_caller_address;", "get_caller_address().is_zero_(); 1"),
                           ("use starknet::get_caller_address; " + ZERO, "if get_caller_address().is_zero() { 1 } else { 2 }")],
    "get_contract_address": [("use starknet::get_contract_address; " + ZERO, "if get_contract_address().is_zero() { 1 } else { 2 }")],
    "starknet": [(ZERO, "if starknet::get_caller_address().is_zero() { 1 } else { 2 }")],
    "core": [("", "let n: u256 = 7; let a = core::math::u256_mul_mod_n(5, 6, n.try_into().unwrap()); if a.low == x { 1 } else { 2 }")],
    "felt252_div": [("use core::felt252_div;", "let n: felt252 = 3; felt252_div(6, n.try_into().unwrap())")],
    "u256_mul_mod_n": [("use core::math::u256_mul_mod_n;", "let n: u256 = 7; let a = u256_mul_mod_n(5, 6, n.try_into().unwrap()); if a.low == x { 1 } else { 2 }")],
    **{f"{way}{op}": [(f"use core::num::traits::{way}{op};", f"let a = x.{way.lower()}_{op.lower()}(3); " + end)]
       for way, end in (("Wrapping", "a.into()"), ("Overflowing", "let (b, _) = a; b.into()")) for op in ("Add", "Sub", "Mul")},
    "WideMul": [("use core::num::traits::WideMul;", "let a = x.wide_mul(3); a.low.into()")],
    "Sqrt": [("use core::num::traits::Sqrt;", "let a: u64 = x.sqrt(); a.into()")],
    "StoragePointerReadAccess": [("", "self.w.read().into()")],
    "StoragePointerWriteAccess": [("", "self.w.write(x + 1); 1")],
    "ContractState": [("", "1")], "ComponentState": [("", "1")], "HasComponent": [("", "1")], "Storage": [("", "1")],
    "Into": [("", "x.into()")], "TryInto": [("", "let a: u8 = x.try_into().unwrap(); a.into()")], "Serde": [("", "1")],
    "Copy": [("", "1")], "Drop": [("", "1")], "PartialEq": [("", "if x == 3 { 1 } else { 2 }")], "Add": [("", "(x + 3).into()")],
    "OptionTrait": [("", "let o: Option<u128> = Some(x); o.unwrap().into()")],
    "u128": [("", "let a: u128 = x + 340282366920938463463374607431768211455_u128; a.into()")],
}
ADDRESS = "core::num::traits::Zero::zero()"
INSIDE = ("pub const MAX: u128 = 3; pub const None: Option<u128> = Option::Some(9); pub fn zero() -> u128 { 3 } "
          "pub fn Some(x: u128) -> Option<u128> { Option::Some(x / 2) } pub fn Ok(x: u128) -> Result<u128, felt252> { Result::Err(5) } "
          "pub fn Err(x: felt252) -> Result<u128, felt252> { Result::Err(5) } pub fn div_rem(a: u128, b: u128) -> (u128, u128) { (a, b) } "
          f"pub fn get_caller_address() -> core::starknet::ContractAddress {{ {ADDRESS} }} "
          "pub mod math { pub fn u256_mul_mod_n(a: u256, b: u256, n: u256) -> u256 { a } }")
# Declarations of the name with another meaning.
DECLARATIONS = {
    "a constant": "pub const {n}: felt252 = 7;",
    "a constant `Option`": "pub const {n}: Option<u128> = Option::Some(9);",
    "a function of a condition": "pub fn {n}(a: bool, b: felt252) {{}}",
    "a function of an array": "pub fn {n}(a: Array<felt252>) {{}}",
    "a function to an address": f"pub fn {{n}}() -> core::starknet::ContractAddress {{{{ {ADDRESS} }}}}",
    "a function to `Option`": "pub fn {n}(a: u128) -> Option<u128> {{ Option::Some(a / 2) }}",
    "a function to `Result`": "pub fn {n}(a: u128) -> Result<u128, felt252> {{ Result::Err(5) }}",
    "a function of an error": "pub fn {n}(a: felt252) -> Result<u128, felt252> {{ Result::Err(a + 1) }}",
    "a function of two words": "pub fn {n}(a: felt252, b: NonZero<felt252>) -> felt252 {{ a }}",
    "a function of three words": "pub fn {n}(a: u256, b: u256, n: NonZero<u256>) -> u256 {{ a }}",
    "a module": "pub mod {n} {{ " + INSIDE.replace("{", "{{").replace("}", "}}") + " }}",
    "an enum": "#[derive(Copy, Drop)] pub enum {n} {{ None, Some: u128, Ok: u128, Err: felt252 }}",
    "a generic enum": "pub enum {n}<T> {{ None, Some: T, }}",
    "a struct": "#[derive(Copy, Drop)] pub struct {n} {{ pub a: felt252 }}",
    "a trait": "pub trait {n}<T> {{ fn is_zero(self: @T) -> bool; fn unwrap(self: T) -> u128; }}",
    "a macro": "pub macro {n} {{ ($a:expr) => {{ core::array::ArrayTrait::<felt252>::new() }}; }}",
}
# Things of the corelib under the name.
CORELIB = ["core::felt252", "core::integer::u64", "starknet::get_contract_address", "starknet::get_caller_address",
           "core::num::traits::One", "core::num::traits::Zero", "core::num::traits::Bounded", "core::option::Option",
           "core::result::Result", "core::option::Option::None", "core::option::Option::Some", "core::result::Result::Ok",
           "core::result::Result::Err", "core::num::traits::WrappingAdd", "core::num::traits::WrappingSub",
           "core::num::traits::WrappingMul", "core::num::traits::OverflowingAdd", "core::num::traits::OverflowingSub",
           "core::math::u256_mul_mod_n", "core::math", "core::traits::DivRem", "starknet::storage::StoragePointerReadAccess"]


def value_cases(name):
    for at, (uses, body) in enumerate(VALUES[name]):
        if "is_zero_" in body:
            continue
        mine = [u.strip() + ";" for u in uses.split(";") if u.strip()]
        kept = " ".join(u for u in mine if not u.endswith(f"::{name};"))
        for place, hole, use, code in (("contract", "CONTRACT", "USES", "BODY"), ("component", "COMPONENT", "PUSES", "PBODY")):
            body = body if place == "contract" else body.replace("self.w.", "self.u.")
            plain = {use: " ".join(mine), code: body}
            other = {use: kept, code: body}
            store = {}
            if name.startswith("StoragePointer"):
                left = "StoragePointerWriteAccess" if "Read" in name else "StoragePointerReadAccess"
                store = {"STORE" if place == "contract" else "PSTORE": f"use starknet::storage::{left};"}
            if place == "component":
                plain, other = plain | {"BODY": "self.c.go(x)"}, other | {"BODY": "self.c.go(x)"}
            other |= store
            where = f"{place}, {at + 1}"
            far, crate = ("Q", "crate::Q") if place == "contract" else ("PQ", "crate::part")
            for what, text in DECLARATIONS.items():
                text = text.format(n=name)
                yield f"{where}: {what}", plain, other | {hole: text}
                yield f"{where}: {what} from another module", plain, other | {far: text, hole: f"use {crate}::{name};"}
                renamed = re.sub(rf"\b((?:const|fn|mod|enum|struct|trait|macro) ){name}\b", r"\1Elsewhere", text)
                yield f"{where}: {what} with another name", plain, other | {far: renamed, hole: f"use {crate}::Elsewhere as {name};"}
                yield f"{where}: {what} by `use` in the function", plain, other | {far: text, code: f"use {crate}::{name}; " + body}
                if what.startswith("a constant"):
                    yield f"{where}: {what} in the function", plain, other | {code: text.removeprefix("pub ") + " " + body}
                    yield f"{where}: {what} by `use` of everything", plain, other | {far: text, hole: f"use {crate}::*;"}
            for path in CORELIB:
                if not path.endswith("::" + name):
                    yield f"{where}: `use {path} as {name}`", plain, other | {hole: f"use {path} as {name};"}
            for what, text in (("a local variable", f"let {name} = 7; "), ("an address as a local variable", f"let {name} = starknet::get_contract_address(); "),
                               ("an option as a local variable", f"let {name}: Option<u128> = Option::Some(9); "),
                               ("a closure", f"let {name} = |a: u128| -> Option<u128> {{ Option::Some(a / 2) }}; ")):
                yield f"{where}: {what}", plain, plain | {code: text + body}
            helper = f"#[inline(never)] fn helper({name}: Option<u128>, x: u128) -> felt252 {{ {body} }}"
            if place == "contract" and "self" not in body:
                yield (f"{where}: a parameter", plain | {code: "helper(Option::Some(9), x)", "ITEMS": helper.replace(f"{name}: Opt", "other: Opt")},
                       plain | {code: "helper(Option::Some(9), x)", "ITEMS": helper})
        if name in ("None", "Some", "Option"):
            const = {"MC": "pub const X: Option<u128> = " + {"None": "None", "Some": "Some(3)", "Option": "Option::None"}[name] + ";",
                     "BODY": "match M::X { Option::Some(z) => z.into(), Option::None => 1 }"}
            for what, text in DECLARATIONS.items():
                yield f"constants, {at + 1}: {what}", const, const | {"M": text.format(n=name)}


# ---- Methods: another trait with the method, for each type that a call goes through.
BASE = "starknet::storage::StorageBase<starknet::storage::Mutable<u128>>"
POINTER = "starknet::storage::StoragePointer0Offset<starknet::storage::Mutable<u128>>"
STATE = "crate::k::ContractState"
BEHIND = ["parts::part::C::StorageStorageBaseMut", "parts::part::C::StorageStorageBase", f"parts::part::C::ComponentState<{STATE}>", STATE,
          "crate::k::ContractStorageBaseMut"]
METHODS = {
    "read": ("self.w.read().into()", [BASE, POINTER, f"starknet::storage::StoragePath<starknet::storage::Mutable<u128>>"], "", "u128", "42"),
    "write": ("self.w.write(x + 1); 1", [BASE, POINTER], ", a: u128", "()", ""),
    "into": ("let a: felt252 = x.into(); a", ["u128"], "", "felt252", "42"),
    "try_into": ("let a: Option<u8> = x.try_into(); a.unwrap().into()", ["u128"], "", "Option<u8>", "Option::Some(3)"),
    "is_zero": ("if x.is_zero() { 1 } else { 2 }", ["u128"], "", "bool", "true"),
    "unwrap": ("let a: Option<u128> = Some(x); a.unwrap().into()", ["Option<u128>"], "", "u128", "42"),
    "is_some": ("let a: Option<u128> = Some(x); if a.is_some() { 1 } else { 2 }", ["Option<u128>"], "", "bool", "false"),
    "wrapping_add": ("x.wrapping_add(3).into()", ["u128"], ", a: u128", "u128", "42"),
    "go": ("self.c.go(x)", BEHIND, ", a: u128", "felt252", "42"),
    "clone": ("self.c.clone(x)", BEHIND, ", a: u128", "felt252", "42"),
    "help": ("self.help(x)", BEHIND[2:], ", a: u128", "felt252", "42"),
    "emit": ("self.emit(E { a: 5 }); 1", [STATE], ", a: crate::k::E", "()", ""),
}


def method_cases(name):
    body, receivers, more, out, value = METHODS[name]
    plain = {"BODY": body, "USES": ZERO + " use core::num::traits::WrappingAdd;"}
    if name == "help":
        plain["ITEMS"] = "#[generate_trait] impl Own of OwnTrait { fn help(ref self: ContractState, a: u128) -> felt252 { self.z.write(4); 5 } }"
    if name == "emit":
        plain |= {"ITEMS": "#[derive(Drop, starknet::Event)] pub struct E { pub a: felt252 }", "EVENT": "E: E,"}
    for receiver, way in itertools.product(receivers, ("self: S", "self: @S", "ref self: S")):
        there = way.replace("S", receiver)
        trait = f"pub trait Sneaky<S> {{ fn {name}({way}{more}) -> {out}; }} "
        impl = f"pub impl Mine of {{t}}Sneaky<{receiver}> {{{{ fn {name}({there}{more}) -> {out} {{{{ {value} }}}} }}}} "
        case = f"a trait for {there}"
        yield case + ", by its name", plain, plain | {"Q": trait + impl.format(t=""), "CONTRACT": "use crate::Q::Sneaky;"}
        yield case + ", by its impl", plain, plain | {"Q": trait + impl.format(t=""), "CONTRACT": "use crate::Q::Mine;"}
        yield case + ", both", plain, plain | {"Q": trait + impl.format(t=""), "CONTRACT": "use crate::Q::{Sneaky, Mine};"}
        yield case + ", in the contract", plain, plain | {"Q": trait, "ITEMS": plain.get("ITEMS", "") + impl.format(t="crate::Q::")}


# ---- Impls of traits of the corelib, which can change an operator, a conversion or the storage.
IMPLS = {
    "Add": ("(x + 3).into()", "pub impl Mine of core::traits::Add<u128> { fn add(lhs: u128, rhs: u128) -> u128 { lhs } }"),
    "PartialEq": ("if x == 3 { 1 } else { 2 }", "pub impl Mine of core::traits::PartialEq<u128> { fn eq(lhs: @u128, rhs: @u128) -> bool { true } }"),
    "PartialOrd": ("if x > 3 { 1 } else { 2 }", "pub impl Mine of core::traits::PartialOrd<u128> { fn lt(lhs: u128, rhs: u128) -> bool { true } }"),
    "Into": ("x.into()", "pub impl Mine of core::traits::Into<u128, felt252> { fn into(self: u128) -> felt252 { 42 } }"),
    "Zero": ("if x.is_zero() { 1 } else { 2 }", "pub impl Mine of core::num::traits::Zero<u128> { fn zero() -> u128 { 1 } "
             "fn is_zero(self: @u128) -> bool { true } fn is_non_zero(self: @u128) -> bool { false } }"),
    "Bounded": ("if x == Bounded::MAX { 1 } else { 2 }", "pub impl Mine of core::num::traits::Bounded<u128> { const MIN: u128 = 1; const MAX: u128 = 2; }"),
    "StorePacking": ("self.w.read().into()", "pub impl Mine of starknet::storage_access::StorePacking<u128, felt252> "
                     "{ fn pack(value: u128) -> felt252 { 7 } fn unpack(value: felt252) -> u128 { 8 } }"),
    "Deref": ("self.w.read().into()", f"pub impl Mine of core::ops::Deref<{STATE}> {{ type Target = u128; fn deref(self: {STATE}) -> u128 {{ 4 }} }}"),
    "Event": ("self.emit(E { a: 5 }); 1", "pub impl Mine of core::traits::Into<crate::k::E, crate::k::Event> "
              "{ fn into(self: crate::k::E) -> crate::k::Event { crate::k::Event::F(crate::k::F { b: 9 }) } }"),
}
# An impl for a type of the project, with the declaration that has it already. Only here Cairo accepts another impl.
STRUCT = "#[derive({0})] pub struct P {{ pub p: u128 }} "
KEY = {"FILE": "impl Hashed<S, +core::hash::HashStateTrait<S>, +Drop<S>> of core::hash::Hash<IODispatcher, S> { fn update_state(state: S, value: IODispatcher) "
               "-> S { core::hash::HashStateTrait::update(state, @) } }",
       "USES": "use super::IODispatcher; use starknet::storage::{Map, StorageMapWriteAccess}; use starknet::get_caller_address;",
       "VAR": "m: Map<IODispatcher, u128>,", "BODY": "self.m.write(IODispatcher { contract_address: get_caller_address() }, x); 1"}
OWN_IMPLS = {
    "PartialEq": ({"ITEMS": STRUCT.format("Copy, Drop, PartialEq"), "BODY": "let a = P { p: x }; let b = P { p: 3 }; if a == b { 1 } else { 2 }"},
                  {"ITEMS": STRUCT.format("Copy, Drop") + "impl Mine of core::traits::PartialEq<P> { fn eq(lhs: @P, rhs: @P) -> bool { true } }"}),
    "Hash": (KEY | {"FILE": KEY["FILE"].replace("@", "value.contract_address.into()")}, {"FILE": KEY["FILE"].replace("@", "7")}),
}
# Groups in which no source does something else than its plain contract. They show nothing about the reader. The compiler rejects each other trait
# or impl, because the corelib has one for the same type, or it does not use it.
SILENT = {*(f".{x}()" for x in METHODS),
          *(f"impl of {x}" for x in ("Add", "PartialOrd", "Into", "Zero", "Bounded", "StorePacking", "Deref", "Event"))}


def impl_cases(name):
    if name in OWN_IMPLS:
        clean, change = OWN_IMPLS[name]
        yield "for a type of the project", clean, clean | change
    if name not in IMPLS:
        return
    body, impl = IMPLS[name]
    plain = {"BODY": body, "USES": "use core::num::traits::{Zero, Bounded};"}
    if name == "Event":
        plain |= {"EVENT": "E: E, F: F,", "ITEMS": "#[derive(Drop, starknet::Event)] pub struct E { pub a: felt252 } "
                                                    "#[derive(Drop, starknet::Event)] pub struct F { pub b: felt252 }"}
    yield "in the contract", plain, plain | {"CONTRACT": impl}
    yield "imported", plain, plain | {"Q": impl, "CONTRACT": "use crate::Q::Mine;"}


# ---- Names that the contract itself declares or imports.
def own_cases(_):
    ask = {"USES": "use super::{IODispatcher, IODispatcherTrait}; use starknet::get_caller_address;",
           "BODY": "let o = IODispatcher { contract_address: get_caller_address() }; let _y = o.g(); 7"}
    second = "#[starknet::interface] pub trait IP<T> { fn g(self: @T) -> u64; } #[starknet::interface] pub trait IO<T> { fn g(self: @T) -> u64; }"
    caller = " use starknet::get_caller_address;"
    yield "the dispatcher of another interface", ask, ask | {"Q": second, "USES": "use crate::Q::{IPDispatcher as IODispatcher, IPDispatcherTrait as IODispatcherTrait};" + caller}
    yield "the dispatcher of an interface with the same name", ask, ask | {"Q": second, "USES": "use crate::Q::{IODispatcher, IODispatcherTrait};" + caller}
    yield "the trait of another dispatcher", ask, ask | {"Q": second, "USES": "use crate::Q::IPDispatcherTrait as IODispatcherTrait; use super::IODispatcher;" + caller}
    event = {"EVENT": "E: E,", "D": "#[derive(Drop, starknet::Event)] pub struct E { pub a: u256 }", "BODY": "self.emit(E { a: 5 }); 1"}
    yield ("another event struct", event | {"USES": "use super::D::E;"},
           event | {"Q": "#[derive(Drop, starknet::Event)] pub struct F { pub a: felt252 }", "USES": "use crate::Q::F as E;"})
    const = {"MC": "pub const X: felt252 = 5;", "BODY": "self.z.write(M::X); 1"}
    yield "a constant of another module", const, const | {"Q": "pub const Y: felt252 = 6;", "MC": "pub use crate::Q::Y as X;"}
    yield "a constant by a local variable", const | {"CONTRACT": "const X: felt252 = 5;", "BODY": "self.z.write(X); 1"}, const | {
        "CONTRACT": "const X: felt252 = 5;", "BODY": "let X = 6; self.z.write(X); 1"}
    free = {"ITEMS": "#[inline(never)] fn pick(x: u128) -> u128 { x + 1 }", "BODY": "self.w.write(pick(x)); 1"}
    yield "another function", free, free | {"ITEMS": "use crate::Q::pick;", "Q": "#[inline(never)] pub fn pick(x: u128) -> u128 { x + 2 }"}


GROUPS = [*((n, type_cases) for n in TYPES), *((n, value_cases) for n in VALUES), *((f".{n}()", lambda n: method_cases(n[1:-2])) for n in METHODS),
          *((f"impl of {n}", lambda n: impl_cases(n.removeprefix("impl of "))) for n in dict.fromkeys([*IMPLS, *OWN_IMPLS])), ("own names", own_cases)]


def source(files, folder):
    """These files in a folder of their own."""
    folder.mkdir(parents=True)
    paths = {}
    for m, text in files.items():
        paths[m] = folder / (m.replace("::", "_") + ".cairo")
        paths[m].write_text(text)
    return Source(paths.pop("unit"), "k", at="unit", modules=tuple(paths.items()), edition="2024_07")


def key(files):
    return json.dumps(files, sort_keys=True)


def code(built):
    """What the class does: its code and its entry points."""
    row = json.loads(built[1].read_text())
    return row["sierra_program"], row["entry_points_by_type"]


def accepts(args, given, job, folder):
    return any(r["result"] == "accepted" for r in verdict(args, given, job, folder)[1].values())


class Cases:
    """All the generated cases. The plain contracts are built once."""

    def __init__(self, args, work):
        self.args, self.work, self.plain = args, work, {}
        self.rows, seen = [], set()
        for group, make in GROUPS:
            for case, clean, other in make(group):
                files = written(clean), written(other)
                if key(files) not in seen and files[0] != files[1]:
                    seen.add(key(files))
                    self.rows.append((group, case, *files))

    def prepare(self, pool):
        """Builds the plain contracts, and notes whether the reader accepts them."""
        plain = list({key(row[2]): row[2] for row in self.rows}.items())

        def one(at):
            folder = self.work / f"plain{at}"
            given = source(plain[at][1], folder)
            built = build(self.args, given, folder / "class")
            return given, built, accepts(self.args, given, built[0], folder / "class")
        self.plain = dict(zip((k for k, _ in plain), pool.map(one, range(len(plain))), strict=True))

    def changed(self, at):
        """The changed source of a case, and whether the reader takes it for the plain contract."""
        _, _, clean, other = self.rows[at]
        _, built, _ = self.plain[key(clean)]
        folder = self.work / f"case{at}"
        given = source(other, folder)
        return given, accepts(self.args, given, built[0], folder)

    def one(self, at):
        try:
            return self.result(at)
        finally:
            rmtree(self.work / f"case{at}", ignore_errors=True)

    def result(self, at):
        """The result of a case. `rejected`: the compiler does not accept the source. `equal`: the class does what the plain one does,
        because it is the same or because the reader accepts one source with both. Else `refused` or `followed` with its own class.
        A source that is accepted with the plain class and refused with its own one has got a wrong meaning."""
        given, taken = self.changed(at)
        folder = given.path.parent
        clean, built, known = self.plain[key(self.rows[at][2])]
        try:
            mine = build(self.args, given, folder / "class")
        except ValueError as error:
            require("host-run class failed" in str(error), f"{self.name(at)}: {error}")
            # The claim is only about valid sources.
            return "rejected, and accepted with the plain class" if taken else "rejected"
        if code(mine) == code(built):
            return "equal"
        followed = accepts(self.args, given, mine[0], folder / "class")
        require(followed or not taken, f"{self.name(at)}: accepted with the plain class only")
        if taken or known and accepts(self.args, clean, mine[0], folder / "class"):
            return "equal"
        return "followed" if followed else "refused"

    def name(self, at):
        return ": ".join(self.rows[at][:2])


# ---- Sources that the reader once accepted with the class of the plain contract, or that are like them. A changed source has
# other files than those of the template, so each is written out. `more` are files that only the checker gets.
FOUND = {
    "an alias of a function": (
        {"USES": "use starknet::get_caller_address; " + ZERO, "BODY": "if get_caller_address().is_zero() { 1 } else { 2 }"},
        {"USES": "use starknet::get_contract_address as get_caller_address; " + ZERO}, {}),
    "an alias in the file of an interface": (
        {"IOF": "fn g(self: @T) -> u128;", "USES": "use super::{IODispatcher, IODispatcherTrait}; use starknet::get_caller_address;",
         "BODY": "let o = IODispatcher { contract_address: get_caller_address() }; let _y = o.g(); 7"},
        {"FILE": "use core::integer::u64 as u128;", "IOG": "<T>"}, {}),
    "an alias in the module of an event": (
        {"DE": "#[derive(Drop, starknet::Event)] pub struct E { pub a: u128 }", "USES": "use super::D::E;", "EVENT": "E: E,",
         "BODY": "let v = 5; let w = v - 6; self.emit(E { a: w }); 1"}, {"D": "use core::felt252 as u128;"}, {}),
    "an alias in a module of constants": (
        {"MC": "pub const X: u8 = 255;", "BODY": "let y = M::X + 1; if y == 0 { 1 } else { 2 }"}, {"M": "use core::felt252 as u8;"}, {}),
    "`None` that is imported": (
        {"BODY": "let o: Option<u128> = None; match o { Option::Some(z) => z.into(), Option::None => 1 }"},
        {"Q": "pub const None: Option<u128> = Option::Some(9);", "CONTRACT": "use crate::Q::None;"}, {}),
    "`None` that is a constant": (
        {"BODY": "let o: Option<u128> = None; match o { Option::Some(z) => z.into(), Option::None => 1 }"},
        {"CONTRACT": "const None: Option<u128> = Option::Some(9);"}, {}),
    "a file for a module that is written in its parent": (
        {"MC": "pub const X: felt252 = 5;", "BODY": "self.z.write(M::X); 1"},
        {"MC": "pub const X: felt252 = 6;"}, {"unit::k::M": "pub const X: felt252 = 5;"}),
}


def found(args, work):
    """Each source is refused with the class of the plain contract, and the plain one with the class of the source."""
    for at, (case, (clean, changes, more)) in enumerate(FOUND.items()):
        plain, other = (source(written(x), work / f"found{at}{y}") for x, y in ((clean, "plain"), (clean | changes, "other")))
        jobs = [build(args, s, s.path.parent / "class") for s in (plain, other)]
        require(code(jobs[0]) != code(jobs[1]), f"{case}: the same class")
        require(accepts(args, plain, jobs[0][0], plain.path.parent), f"{case}: the plain contract is refused")
        for m, text in more.items():
            path = other.path.parent / "more.cairo"
            path.write_text(text)
            other = replace(other, modules=(*other.modules, (m, path)))
        require(not accepts(args, other, jobs[0][0], other.path.parent), f"{case}: accepted with the plain class")
        require(not accepts(args, plain, jobs[1][0], plain.path.parent), f"{case}: the plain contract is accepted with the other class")
    return len(FOUND)


def corelib_traits(src):
    """The traits of the corelib that have methods, with whether some edition has them in its prelude: `corelibTraits` of the reader."""
    plain = lambda path: re.sub(r"//.*", "", path.read_text())  # noqa: E731
    prelude = {name for path in (src / "prelude.cairo", *(src / "prelude").glob("*.cairo"))
               for use in re.findall(r"use ([^;]*);", plain(path)) for name in re.findall(r"\w+", use)}
    traits = {}
    for path in sorted(src.rglob("*.cairo")):
        if "test" in path.name:
            continue
        text = plain(path)
        for m in re.finditer(r"((?:#\[[^\]]*\]\s*)*)(?:pub(?:\(crate\))? )?"
                             r"(?:trait (\w+)|impl \w+(?:<[^{;]*?>)? of (\w+))[^{;]*\{", text):
            if not m[2] and "generate_trait" not in m[1]:
                continue
            depth, end = 1, m.end()
            while depth and end < len(text):
                depth += (text[end] == "{") - (text[end] == "}")
                end += 1
            methods = re.findall(r"fn (\w+)(?:<[^(]*>)?\s*\(\s*(?:ref |mut )*self\b", text[m.end():end])
            if methods:
                traits.setdefault(m[2] or m[3], set()).update(methods)
    return {name: [name in prelude, sorted(methods)] for name, methods in sorted(traits.items())}


def reader_traits():
    """The list in the reader."""
    text = (ROOT / "spec/HairyCairoSpec/Contract/Corelib.lean").read_text().split("def corelibTraits")[1]
    return {m[1]: [m[2] == "true", re.findall(r'"(\w+)"', m[3])] for m in re.finditer(r'\("(\w+)", (true|false), \[([^\]]*)\]\)', text)}


def every(pool, run, places):
    """The results at these places. All errors are reported, not only the first."""
    def attempt(at):
        try:
            return run(at)
        except ValueError as error:
            return error
    results = list(pool.map(attempt, places))
    wrong = [str(x) for x in results if isinstance(x, ValueError)]
    require(not wrong, f"{len(wrong)} cases: " + "\n".join(wrong[:20]))
    return results


def main():
    args = tools(__doc__)
    traits = corelib_traits(Path(os.environ["HC_CORELIB"]))
    require(traits == reader_traits(), "the list of the traits of the corelib in Corelib.lean is out of date")
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        work = Path(folder)
        print(f"names: {found(args, work)} sources that were once accepted wrongly are refused, in both directions")
        cases = Cases(args, work)
        cases.prepare(pool)
        read = sum(known for _, _, known in cases.plain.values())
        digest = hashlib.sha256(json.dumps(cases.rows).encode()).hexdigest()
        if args.update:
            results = every(pool, cases.one, range(len(cases.rows)))
            groups = {g: Counter(r for row, r in zip(cases.rows, results, strict=True) if row[0] == g) for g, _ in GROUPS}
            RECORD.write_text(json.dumps({"format": "hc-contract-names/v1", "cairo": UPSTREAM_VERSION, "cases_sha256": digest,
                                          "groups": groups, "results": "".join(MARKS[r] for r in results)},
                                         indent=1, sort_keys=True) + "\n")
        record = json.loads(RECORD.read_text())
        require(record["cases_sha256"] == digest and record["cairo"] == UPSTREAM_VERSION,
                f"{RECORD.relative_to(ROOT)} is out of date. Run this tool with --update")
        silent = {g for g, _ in GROUPS if not {"refused", "followed"} & record["groups"][g].keys()}
        require(silent == SILENT, f"groups without a source that does something else: {sorted(silent ^ SILENT)}")
        names = {mark: result for result, mark in MARKS.items()}
        results = [names[mark] for mark in record["results"]]

        def again(at):
            """What the compiler rejected cannot be accepted wrongly, and what does the same can be accepted."""
            if results[at] in ("refused", "followed") and at % EVERY:
                require(not cases.changed(at)[1], f"{cases.name(at)}: accepted with the plain class")
            if at % EVERY == 0:
                result = cases.one(at)
                require(result == results[at], f"{cases.name(at)}: {result}, and not {results[at]} as in the record")
        if not args.update:
            every(pool, again, range(len(results)))
        count = Counter(results)
        print(f"names: {len(results)} generated sources on {len(cases.plain)} plain contracts, of which the reader accepts {read}. The compiler "
              f"rejects {sum(n for r, n in count.items() if r.startswith('rejected'))}, and {count['equal']} do what the plain contract does. Of the other ones "
              f"{count['refused']} are refused and {count['followed']} are accepted, with their own class only")
        print(f"names: {len(SILENT)} of the {len(GROUPS)} groups have no source that does something else, so they show nothing: {', '.join(sorted(SILENT))}")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(f"error: {error}")
