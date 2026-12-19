"""Concrete, versioned corelib API bindings for check_corelib_api.

Each row names the declarations exercised by that source, including the
concrete impl when it is known. The methods of a generic impl are covered
only for the types in the example. Projections here are observable through
a typed iterator or the type of its yielded elements. No transitive credit
is given for arbitrary utilities called internally by corelib.
"""

from __future__ import annotations

from dataclasses import replace
from itertools import chain
import json
from math import isqrt

from _common import REPO, UPSTREAM_VERSION
import check_bytearrays as examples
import check_projects as projects

INTO_ITER = "iter::traits::collect::IntoIterator"
ITER = "iter::traits::iterator::Iterator"
COLLECT = "iter::traits::collect::FromIterator"


def names(kind, paths):
    return {"core::" + path: kind for path in paths.split()}


def trait(owner, members):
    return names("trait", owner) | names("trait-method", " ".join(
        owner + "::" + name for name in members.split()
    ))


def methods(owner, impl, members):
    """Pair each trait member with the exact selected impl, checked in the inventory."""
    return (trait(owner, members) | names("impl", impl)
            | {"core::" + impl + "::" + name: "impl-method" for name in members.split()})


def iterator(impl, *, into=False):
    owner, method, projection = (INTO_ITER, "into_iter", "IntoIter") if into else (ITER, "next", "Item")
    return (methods(owner, impl, method)
            | names("associated-type", owner + "::" + projection)
            | names("impl-type", impl + "::" + projection))


def byte_array(members):
    return methods("byte_array::ByteArrayTrait", "byte_array::ByteArrayImpl", members)


def array(members):
    return methods("array::ArrayTrait", "array::ArrayImpl", members)


def span(members):
    return methods("array::SpanTrait", "array::SpanImpl", members)


def nullable(members):
    return methods("nullable::NullableTrait", "nullable::NullableImpl", members)


def option(members):
    return methods("option::OptionTrait", "option::OptionTraitImpl", members)


def result(members):
    return methods("result::ResultTrait", "result::ResultTraitImpl", members)


def dictionary(members):
    return methods("dict::Felt252DictTrait", "dict::Felt252DictImpl", members)


def byte_examples():
    bindings = {
        "word": byte_array("append_word_rev at") | option("unwrap") | names("struct", "byte_array::ByteArray"),
        "word_boundaries": (byte_array("append_word_rev")
                            | methods("serde::Serde", "byte_array::ByteArraySerde", "serialize")),
        "iter_exhaustion": (iterator("byte_array::ByteArrayIntoIterator", into=True)
                            | iterator("byte_array::ByteArrayIterator") | names("struct", "byte_array::ByteArrayIter")
                            | option("unwrap unwrap_or")),
        "collect_trait": (methods(COLLECT, "byte_array::ByteArrayFromIterator", "from_iter")
                          | methods("traits::IndexView", "byte_array::ByteArrayIndexView", "index")),
        "collect_context": (trait(ITER, "collect map take") | byte_array("len") | array("len")
                            | iterator("array::ArrayIntoIterator", into=True)
                            | methods(COLLECT, "array::ArrayFromIterator", "from_iter")
                            | methods(COLLECT, "byte_array::ByteArrayFromIterator", "from_iter")),
        "reverse_complete": (byte_array("rev")
                             | methods("serde::Serde", "byte_array::ByteArraySerde", "serialize")),
    }
    for case in examples.cases():
        if case.name in bindings:
            yield case, bindings.pop(case.name), None
    if bindings:
        raise ValueError(f"missing ByteArray examples {sorted(bindings)}")


def project_bindings():
    """Select individual fixtures by stable ID. Do not infer a binding from a method name."""
    return {
        "builtin/array_methods": (array("new append span get len") | span("at slice is_empty")
                                  | methods("box::BoxTrait", "box::BoxImpl", "unbox") | option("unwrap")),
        "builtin/fixed_view": (methods("array::ToSpanTrait", "array::FixedSizeArrayToSpan", "span")
                               | span("len at")),
        "builtin/normalized_receivers": (methods("box::BoxTrait", "box::BoxImpl", "new unbox")
                                         | nullable("new deref") | span("len")),
        "clone/owned_and_borrowed": (methods("clone::Clone", "array::ArrayTCloneImpl", "clone")
                                     | array("append at len") | names("extern-type", "array::Array")),
        "clone/empty": (methods("clone::Clone", "array::ArrayTCloneImpl", "clone")
                        | array("append_span len")),
        "clone/array_append": array("append_span len at") | span("slice"),
        "builtin/string_context": (byte_array("append_byte len")
                                   | methods("traits::Add", "byte_array::ByteArrayAdd", "add")),
        "builtin/string_snapshot": byte_array("append_word rev len"),
        "builtin/nullable": nullable("new is_null deref_or deref_or_else") | names("extern-function", "nullable::null"),
        "builtin/nullable_panic": nullable("deref") | names("extern-function", "nullable::null"),
        "builtin/dict_witness": (methods("traits::Felt252DictValue", "nullable::NullableFelt252DictValue", "zero_default")
                                 | methods("traits::Felt252DictValue", "BoolFelt252DictValue", "zero_default")
                                 | methods("traits::Felt252DictValue", "integer::U32Felt252DictValue", "zero_default")
                                 | names("extern-type", "nullable::Nullable dict::Felt252Dict")),
        "builtin/dict_linear": (dictionary("insert entry")
                                | methods("dict::Felt252DictEntryTrait", "dict::Felt252DictEntryImpl", "finalize")
                                | methods("traits::Default", "nullable::NullableDefault", "default")),
        "builtin/qm31_alias": (names("type-alias", "qm31::m31") | names("extern-function", "qm31::qm31_const")
                               | methods("qm31::QM31Trait", "qm31::QM31Impl", "unpack")),
        "builtin/ec_affine": (names("extern-type", "ec::EcPoint")
                              | methods("ec::EcPointTrait", "ec::EcPointImpl", "new_nz_from_x x y new new_from_x mul")
                              | methods("traits::TryInto", "ec::EcPointTryIntoNonZero", "try_into")
                              | option("is_none unwrap")),
        "builtin/ec_sub": (methods("ec::EcStateTrait", "ec::EcStateImpl", "init sub add finalize_nz")
                           | methods("ec::EcPointTrait", "ec::EcPointImpl", "new_from_x x")),
        "closure/map": (names("enum", "option::Option") | names("variant", "option::Option::Some option::Option::None")
                        | option("map and_then unwrap_or_else")),
        "closure/option": option("take filter map_or unwrap_or_default is_some_and is_none_or flatten or_else unwrap"),
        "closure/result": (names("enum", "result::Result") | names("variant", "result::Result::Ok result::Result::Err")
                           | result("map_err unwrap_or_else map map_or_else and_then or_else unwrap into_is_err")),
        "iter/owned": (names("struct", "array::ArrayIter option::OptionIter")
                       | iterator("array::ArrayIntoIterator", into=True) | iterator("array::ArrayIterator")
                       | iterator("option::OptionIntoIterator", into=True) | iterator("option::OptionIterator")
                       | trait(ITER, "sum")),
        "iter/views": (names("struct", "array::SpanIter") | iterator("array::SnapshotArrayIntoIterator", into=True)
                       | iterator("array::SpanIterator")
                       | iterator("iter::traits::collect::SnapshotFixedSizeArrayIntoIterator", into=True)),
        "iter/variants": (iterator("result::ResultIntoIterator", into=True) | trait(ITER, "count sum")),
        "iter/advance": (trait(ITER, "nth advance_by count") | result("unwrap unwrap_err")
                         | iterator("ops::range::SierraRangeIntoIterator", into=True)),
        "iter/short_circuit": (trait(ITER, "any all find next")
                               | iterator("ops::range::internal::IntRangeIteratorImpl")),
        "iter/linear_accumulator": trait(ITER, "fold product") | array("append"),
        "iter/empty": (trait(ITER, "product any all last next") | option("is_none unwrap_or")
                       | iterator("ops::range::RangeInclusiveIntoIterator", into=True)
                       | iterator("ops::range::RangeInclusiveIteratorImpl")),
        "iter/collect": (trait(ITER, "filter map collect sum")
                         | iterator("array::SpanIntoIterator", into=True)
                         | methods(COLLECT, "array::ArrayFromIterator", "from_iter")),
        "iter/pair": (trait(ITER, "enumerate zip count") | names("reexport", "iter::zip")
                      | names("function", "iter::adapters::zip::zip")),
        "iter/chain": trait(ITER, "chain take sum"),
        "iter/peek": (trait(ITER, "peekable next sum") | iterator("iter::adapters::peekable::PeekableIterator")
                      | names("reexport", "iter::PeekableTrait")
                      | methods("iter::adapters::peekable::PeekableTrait",
                                "iter::adapters::peekable::PeekableTraitImpl", "peek")),
        "range/snapshots": (names("reexport", "ops::RangeTrait ops::RangeInclusiveTrait")
                            | methods("ops::range::RangeTrait", "ops::range::RangeImpl", "contains is_empty")
                            | methods("ops::range::RangeInclusiveTrait",
                                      "ops::range::RangeInclusiveImpl", "contains is_empty")),
        "range/fields": (names("struct", "ops::range::Range ops::range::RangeInclusive")
                        | names("reexport", "ops::Range ops::RangeInclusive")),
    }


def project_examples():
    positive = project_bindings()
    # A negative example constrains a declaration but cannot establish that
    # it works. The upstream code and the native reason are both required.
    refusals = {
        "reject/builtin_qm31_no_trait": trait("qm31::QM31Trait", "unpack"),
        "reject/builtin_ec_hidden": trait("ec::EcStateTrait", "sub"),
        "reject/builtin_ec_ref": trait("ec::EcStateTrait", "sub"),
        "reject/builtin_ref": trait("array::ArrayTrait", "append"),
        "reject/builtin_label": trait("array::ArrayTrait", "at"),
        "reject/builtin_no_snapshot": trait("array::ArrayTrait", "len"),
        "reject/builtin_nullable_arg": trait("nullable::NullableTrait", "deref_or"),
        "reject/closure_map_name": trait("option::OptionTrait", "map"),
    }
    for project in chain(projects.builtins(), projects.clones(), projects.closures(),
                         projects.iterators(), projects.ranges()):
        if project.name not in positive and project.name not in refusals:
            continue
        if (project.files or project.features or project.config or project.root != "src" or project.scarb
                or project.warning or project.unmetered is not None):
            raise ValueError(f"expected a single-file, mode-independent example: {project.name}")
        if project.name in positive:
            if project.expected is None or project.error:
                raise ValueError(f"missing expected VM results for {project.name}")
            samples = (examples.Sample(project.expected, status=project.status),)
            linked, reject = positive.pop(project.name), None
        else:
            if not project.error or project.expected is not None:
                raise ValueError(f"missing diagnostic for {project.name}")
            samples = ()
            linked, reject = refusals.pop(project.name), (project.error, project.error)
        case = examples.ProjectCase(project.name, project.source, samples, project.edition)
        yield case, linked, reject
    if positive or refusals:
        raise ValueError(f"missing project examples {sorted(positive | refusals)}")


def target_examples(target):
    ctor = """
        use core::dict::Felt252Dict;
        fn make<T, +Felt252DictValue<T>>() -> Felt252Dict<T> { Default::default() }
        fn main() -> (u32, u32) {
            let mut d = make::<u32>();
            let old = d.get(3);
            d.insert(3, 17);
            (old, d.get(3))
        }
    """
    default = (methods("traits::Default", "dict::Felt252DictDefault", "default")
               | dictionary("get insert") | names("extern-type", "dict::Felt252Dict"))
    sample = (examples.Sample((0, 17)),)
    yield examples.Case("dict_default", ctor, sample), default, None
    # The earlier Default impl also permits the unbounded generic body.
    free = examples.Case("dict_unbounded", ctor.replace(", +Felt252DictValue<T>", ""), sample)
    view = examples.Case("span_view", "fn main()->u32 {array![1_u32].span().span().len()}", (examples.Sample((1,)),))
    if target == UPSTREAM_VERSION:
        yield replace(free, samples=()), methods("traits::Default", "dict::Felt252DictDefault", "default"), (
            "E2311", "Felt252DictValue")
        yield view, methods("array::ToSpanTrait", "array::SpanToSpan", "span"), None
    else:
        yield free, default, None
        yield replace(view, samples=()), trait("array::ToSpanTrait", "span"), ("E0002", "E0002")


def lanes(value, width):
    """Cairo wide integers are consecutive little-endian u128 limbs."""
    if not 0 <= value < 1 << width:
        raise ValueError(f"expected an unsigned {width}-bit sample, got {value}")
    return tuple((value >> i) & ((1 << 128) - 1) for i in range(0, width, 128))


def arguments(word):
    if word == "u256":
        return ("a:u128, b:u128, c:u128, d:u128",
                "let x=u256 {low:a,high:b}; let y=u256 {low:c,high:d};")
    return f"x:{word}, y:{word}", ""


def type_link(word):
    return names("struct" if word == "u256" else "extern-type", "integer::" + word)


def wide_link(owner, word, member):
    impl = owner + word.upper()
    return (methods(owner, impl, member) | names("associated-type", owner + "::Target")
            | names("impl-type", impl + "::Target"))


def basic_integer(width, signed):
    """Use only representable results here. Carries and borrows have separate cases."""
    word = ("i" if signed else "u") + str(width)
    impl = "integer::" + word.upper()
    linked = (type_link(word) | names("reexport", "num::traits::Zero num::traits::One")
              | methods("num::traits::zero::Zero", impl + "Zero", "zero is_zero is_non_zero")
              | methods("num::traits::one::One", impl + "One", "one is_one is_non_one")
              | methods("traits::Default", impl + "Default", "default"))
    for operation in ("Add", "Sub", "Mul"):
        linked |= methods("traits::" + operation, impl + operation, operation.lower())
    linked |= methods("traits::PartialOrd", impl + "PartialOrd", "lt" if width == 256 else "lt ge")
    if width < 256:
        linked |= methods("traits::PartialEq", impl + "PartialEq", "eq")
        linked |= methods("traits::Into", impl + "IntoFelt252", "into")

    imports = ["Zero", "One"]
    # One row per extra value in the return tuple. Keep its expected value
    # independent of the native compiler and of the upstream implementation.
    extra = []
    if signed:
        linked |= methods("traits::Neg", impl + "Neg", "neg")
        extra.append(("bool", "-x < z", lambda x, y: (int(x > 0),)))
    else:
        for operation, symbol, function in (("BitAnd", "&", int.__and__), ("BitOr", "|", int.__or__),
                                            ("BitXor", "^", int.__xor__)):
            linked |= methods("traits::" + operation, impl + operation, operation.lower())
            extra.append((word, f"x {symbol} y", lambda x, y, f=function: lanes(f(x, y), width)))
        imports.append("Sqrt")
        linked |= names("reexport", "num::traits::Sqrt")
        linked |= wide_link("num::traits::ops::sqrt::Sqrt", word, "sqrt")
        extra.append(("u" + str(max(8, width // 2)), "x.sqrt()", lambda x, y: (isqrt(x),)))
    if width < 256:
        extra.append(("felt252", "x.into()", lambda x, y: (x,)))
    if not signed or width < 128:
        imports.append("WideMul")
        linked |= names("reexport", "num::traits::WideMul")
        linked |= wide_link("num::traits::ops::widemul::WideMul", word, "wide_mul")
        product = "core::integer::u512" if width == 256 else word[0] + str(width * 2)
        if width == 256:
            linked |= names("struct", "integer::u512")
        extra.append((product, "WideMul::wide_mul(x,y)", lambda x, y: lanes(x * y, width * 2)))

    args, setup = arguments(word)
    types = ", ".join(t for t, _, _ in extra)
    expressions = ", ".join(e for _, e, _ in extra)
    # In the default edition unsigned values also implement the prelude's
    # by-value Zeroable. Select the imported snapshot trait explicitly there.
    zero_calls = ("x.is_zero(), x.is_non_zero()" if signed else
                  "Zero::is_zero(@x), Zero::is_non_zero(@x)")
    source = f"""
        use core::num::traits::{{{", ".join(imports)}}};
        fn main({args}) -> (({word},{word},{word}), ({word},{word},{word}),
                            (bool,bool,bool,bool,bool,bool,bool), ({types})) {{
            {setup}
            let z:{word}=Zero::zero();
            let o:{word}=One::one();
            let d:{word}=Default::default();
            ((x+y,x-y,x*y), (z,o,d),
             ({zero_calls}, x.is_one(), x.is_non_one(), y<x, y>=x, x==y),
             ({expressions}))
        }}
    """
    samples = []
    maximum = (1 << (width - int(signed))) - 1
    for x, y in ((0, 0), (1, 1), (11, 3), (maximum, 0)):
        values = tuple(i for z in (x + y, x - y, x * y, 0, 1, 0) for i in lanes(z, width))
        values += tuple(map(int, (x == 0, x != 0, x == 1, x != 1, y < x, y >= x, x == y)))
        values += tuple(i for _, _, result_fn in extra for i in result_fn(x, y))
        samples.append(examples.Sample(values, lanes(x, width) + lanes(y, width)))
    return examples.Case("numbers/" + word, source, tuple(samples)), linked, None


def identity_resolution():
    """Check exactly when both the old and new predicate traits apply."""
    samples = (examples.Sample((1, 0), (0,)), examples.Sample((0, 1), (255,)))
    source = "fn main(x:u8) -> (bool,bool) { (x.is_zero(), x.is_non_zero()) }"
    # The legacy implementation is crate-private. Do not credit Zero for it.
    yield examples.Case("numbers/legacy_zeroable", source, samples), type_link("u8"), None

    prefix = "use core::num::traits::Zero; "
    imported = type_link("u8") | names("reexport", "num::traits::Zero")
    selected = imported | methods("num::traits::zero::Zero", "integer::U8Zero", "is_zero is_non_zero")
    snapshot = "fn main(x:u8) -> (bool,bool) { let s = @x; (s.is_zero(), s.is_non_zero()) }"
    yield examples.Case("numbers/snapshot_zero", prefix + snapshot, samples), selected, None
    yield examples.ProjectCase("numbers/modern_zero", prefix + source, samples, "2024_07"), selected, None

    for member in ("is_zero", "is_non_zero"):
        source = prefix + f"fn main(x:u8) -> bool {{ x.{member}() }}"
        linked = imported | methods("num::traits::zero::Zero", "integer::U8Zero", member)
        yield examples.Case("numbers/ambiguous_" + member, source, ()), linked, ("E2046", "E2046")

    # Method selection precedes the late annotation. With just one candidate,
    # its implementation must still exist for the eventually inferred type.
    late = "fn main() -> bool { let x=0; let b=x.is_zero(); let _:u8=x; b }"
    yield examples.Case("numbers/inferred_zeroable", late, (examples.Sample((1,)),)), type_link("u8"), None
    failed = examples.Case("numbers/reject_inferred_zeroable", late.replace("u8", "i8"))
    yield failed, type_link("i8"), ("E2311", "E2311")
    ambiguous = examples.Case("numbers/ambiguous_inferred_zero", prefix + late)
    linked = imported | methods("num::traits::zero::Zero", "integer::U8Zero", "is_zero")
    yield ambiguous, linked, ("E2046", "E2046")


def unsigned_edges(width):
    """Compare ordinary, overflow and wrapped results on both sides of each boundary."""
    word = "u" + str(width)
    ops = ("add", "sub", "mul")
    linked = type_link(word) | option("unwrap_or is_none")
    imports, statements, outputs = [], [], []
    for op in ops:
        for family in ("checked", "overflowing", "wrapping"):
            name = family.title() + op.title()
            imports.append(name)
            namespace = "num::traits::ops::" + family + "::"
            if family == "wrapping" or name == "CheckedMul":
                impl = namespace + "overflow_based::T" + name
            else:
                impl = "integer::" + word.upper() + name
            linked |= names("reexport", "num::traits::" + name)
            linked |= methods(namespace + name, impl, family + "_" + op)
        statements.append(f"let {op} = x.checked_{op}(y);")
        outputs.append(f"({op}.is_none(), {op}.unwrap_or(0), x.overflowing_{op}(y), x.wrapping_{op}(y))")

    args, setup = arguments(word)
    group = f"(bool, {word}, ({word}, bool), {word})"
    source = f"""
        use core::num::traits::{{{", ".join(imports)}}};
        fn main({args}) -> ({group}, {group}, {group}) {{
            {setup}
            {" ".join(statements)}
            ({", ".join(outputs)})
        }}
    """
    maximum = (1 << width) - 1
    samples = []
    for x, y in ((0, 1), (3, 2), (maximum, 1), (maximum, 2), (maximum, maximum)):
        values = ()
        for z in (x + y, x - y, x * y):
            overflow = int(not 0 <= z <= maximum)
            wrapped = lanes(z & maximum, width)
            values += (overflow,) + lanes(0 if overflow else z, width) + wrapped + (overflow,) + wrapped
        samples.append(examples.Sample(values, lanes(x, width) + lanes(y, width)))
    return examples.Case("overflow/" + word, source, tuple(samples)), linked, None


def legacy_integer(width):
    """These exported functions are deprecated. Only a feature-gated source should call them."""
    word = "u" + str(width)
    args, setup = arguments(word)
    pair = f"({word},bool)"
    declarations, types, expressions = {}, [], []
    for op in ("add", "sub", "mul"):
        if op == "mul" and width < 128:
            continue
        path = f"integer::{word}_overflowing_{op}"
        legacy_result = op != "mul" and width < 256
        declarations |= names("extern-function" if legacy_result else "function", path)
        call = f"core::{path}(x, y)"
        if legacy_result:
            call = f"match {call} {{ Result::Ok(v) => (v,false), Result::Err(v) => (v,true) }}"
        expressions.append(call)
        types.append(pair)
    if width < 256:
        for op in ("add", "sub"):
            path = f"integer::{word}_wrapping_{op}"
            declarations |= names("function", path)
            expressions.append(f"core::{path}(x,y)")
            types.append(word)
    if width == 128:
        declarations |= names("extern-function", "integer::u128_byte_reverse")
        expressions.append("core::integer::u128_byte_reverse(x)")
        types.append("u128")
    returns = "(" + ",".join(types) + ")"
    source = f"""
        #[feature("corelib-internal-use")]
        mod arithmetic {{
            pub fn legacy(x:{word}, y:{word}) -> {returns} {{
                ({", ".join(expressions)})
            }}
        }}
        fn main({args}) -> {returns} {{
            {setup}
            arithmetic::legacy(x, y)
        }}
    """
    maximum = (1 << width) - 1
    samples = []
    for x, y in ((0, 1), (7, 2), (maximum, maximum)):
        values = ()
        for z in ((x + y, x - y, x * y) if width >= 128 else (x + y, x - y)):
            values += lanes(z & maximum, width) + (int(not 0 <= z <= maximum),)
        if width < 256:
            values += ((x + y) & maximum, (x - y) & maximum)
        if width == 128:
            values += (int.from_bytes(x.to_bytes(16, "little"), "big"),)
        samples.append(examples.Sample(values, lanes(x, width) + lanes(y, width)))
    return examples.Case("legacy/" + word, source, tuple(samples)), declarations, None


def members(kind, module, fields):
    return names(kind, " ".join(module + "::" + field for field in fields.split()))


def corpus_bindings():
    """Pin both a checked-in source and its recorded VM result, then replay with both oracles.

    In particular the Starknet cases check what the local VM returns, including
    revert paths. They make no assertion about event payloads, network state
    or acceptance by a sequencer. sn_calls never reaches meta_tx_v0.
    """
    circuit = (members("extern-type", "circuit", "CircuitInput CircuitModulus")
               | members("struct", "circuit", "CircuitElement u384") | names("type-alias", "circuit::u96")
               | methods("traits::TryInto", "circuit::U384TryIntoCircuitModulus", "try_into")
               | methods("circuit::CircuitInputs", "circuit::CircuitInputsImpl", "new_inputs")
               | methods("circuit::AddInputResultTrait", "circuit::AddInputResultImpl", "next done")
               | methods("circuit::EvalCircuitTrait", "circuit::EvalCircuitImpl", "eval"))
    output = methods("circuit::CircuitOutputsTrait", "circuit::CircuitOutputsImpl", "get_output")
    invert = members("function", "circuit", "circuit_inverse circuit_mul")
    unwrap = methods("starknet::SyscallResultTrait", "starknet::SyscallResultTraitImpl", "unwrap_syscall")
    info = names("reexport", "starknet::get_execution_info") | names("function", "starknet::info::get_execution_info")
    consts = names("extern-function", "starknet::contract_address::contract_address_const "
                   "starknet::class_hash::class_hash_const")

    def syscalls(operations):
        return members("extern-function", "starknet::syscalls",
                       " ".join(op + "_syscall" for op in operations.split()))

    bindings = {
        "dict_entries": (dictionary("insert squash")
                         | methods("dict::SquashedFelt252DictTrait", "dict::SquashedFelt252DictImpl", "into_entries")),
        "nullable_box": (names("enum", "nullable::FromNullableResult")
                         | members("variant", "nullable::FromNullableResult", "Null NotNull")
                         | names("extern-function", "nullable::match_nullable")
                         | names("struct", "array::Span") | names("extern-type", "nullable::Nullable")
                         | methods("box::BoxTrait", "box::BoxImpl", "new unbox")),
        "snapshots_bytes31": (names("extern-type", "bytes_31::bytes31 box::Box")
                              | methods("traits::Into", "bytes_31::Bytes31IntoFelt252", "into")
                              | array("pop_front_consume")),
        "u512_divmod": (names("function", "integer::u512_safe_div_rem_by_u256")
                        | wide_link("num::traits::ops::widemul::WideMul", "u256", "wide_mul")),
        "u256_inv_mod": (members("function", "math", "u256_inv_mod u256_div_mod_n")
                         | methods("traits::TryInto", "integer::U256TryIntoNonZero", "try_into")),
        "blake_blocks": members("extern-function", "blake", "blake2s_compress blake2s_finalize"),
        "hash_mix": (methods("pedersen::PedersenTrait", "pedersen::PedersenImpl", "new")
                     | methods("hash::HashStateTrait", "pedersen::HashStateImpl", "update finalize")
                     | names("function", "poseidon::poseidon_hash_span")),
        "pedersen_hash": names("extern-function", "pedersen::pedersen"),
        "ec_ops": (members("constant", "ec::stark_curve", "GEN_X GEN_Y")
                   | methods("ec::EcPointTrait", "ec::EcPointImpl", "new_nz coordinates")
                   | methods("ec::EcStateTrait", "ec::EcStateImpl", "init add_mul finalize_nz")),
        "qm31_ops": (names("extern-type", "qm31::qm31") | names("type-alias", "qm31::m31")
                     | methods("qm31::QM31Trait", "qm31::QM31Impl", "new unpack")
                     | methods("traits::Into", "qm31::M31IntoQM31", "into")
                     | members("reexport", "qm31::m31_ops", "add sub mul div")
                     | members("extern-function", "qm31::m31_ops", "m31_add m31_sub m31_mul m31_div")),
        "circuit_shared": circuit | output | members("function", "circuit", "circuit_add circuit_mul circuit_sub"),
        "circuit_inverse": circuit | output | invert,
        "circuit_failure": circuit | invert,
        "sn_addresses": (consts | members("reexport", "starknet", "ContractAddress ClassHash")
                         | names("extern-type", "starknet::contract_address::ContractAddress starknet::class_hash::ClassHash")
                         | methods("traits::TryInto", "starknet::contract_address::Felt252TryIntoContractAddress", "try_into")
                         | methods("traits::TryInto", "starknet::class_hash::Felt252TryIntoClassHash", "try_into")
                         | methods("traits::Into", "starknet::contract_address::ContractAddressIntoFelt252", "into")
                         | methods("traits::Into", "starknet::class_hash::ClassHashIntoFelt252", "into")),
        "sn_storage": (unwrap | syscalls("storage_read storage_write")
                       | names("reexport", "starknet::StorageAddress")
                       | names("extern-type", "starknet::storage_access::StorageAddress")
                       | methods("traits::TryInto", "starknet::storage_access::Felt252TryIntoStorageAddress", "try_into")
                       | members("extern-function", "starknet::storage_access",
                                 "storage_address_from_base storage_address_from_base_and_offset "
                                 "storage_base_address_const storage_base_address_from_felt252")),
        "sn_calls": consts | syscalls("call_contract library_call deploy replace_class get_class_hash_at"),
        "sn_exec_info": (unwrap | info | syscalls("get_block_hash get_execution_info "
                                                 "get_execution_info_v2 get_execution_info_v3")),
        "sn_cheatcode": info | members("function", "starknet::testing",
                                       "set_block_number set_block_timestamp set_caller_address"),
        "sn_events": unwrap | syscalls("emit_event send_message_to_l1"),
    }
    for operation in ("Add", "Sub", "Mul", "Div"):
        bindings["qm31_ops"] |= methods("traits::" + operation, "qm31::qm31" + operation, operation.lower())
    for curve in ("secp256k1", "secp256r1"):
        owner = "starknet::" + curve + "::" + curve.capitalize()
        bindings["sn_" + curve] = (
            unwrap | names("extern-type", owner + "Point")
            | methods("starknet::secp256_trait::Secp256Trait", owner + "Impl",
                      "get_generator_point secp256_ec_new_syscall secp256_ec_get_point_from_x_syscall")
            | methods("starknet::secp256_trait::Secp256PointTrait", owner + "PointImpl", "mul add get_coordinates"))
    return bindings


def corpus_sample(name, values):
    # Both pinned runners start an unmetered GasBuiltin at zero. Their
    # charged syscalls still return the same one-felt failure reason.
    reason = int.from_bytes(b"Syscall out of gas", "big")
    if name == "sn_calls":
        # call, lib_call, deploy, replace and class_at each sum the failure
        # data. meta(false) contributes zero without issuing a syscall.
        return examples.ModeSample(values, unmetered_status="success", unmetered_values=(5 * reason,))
    if name in {"sn_storage", "sn_exec_info", "sn_cheatcode", "sn_events", "sn_secp256k1", "sn_secp256r1"}:
        return examples.ModeSample(values, unmetered_status="panic", unmetered_values=(reason,))
    return examples.Sample(values)


def corpus_examples():
    for name, linked in corpus_bindings().items():
        folder = REPO / "conformance" / "corpus" / name
        source = (folder / "program.cairo").read_text(encoding="utf-8")
        expected = json.loads((folder / "run.json").read_bytes())
        if expected["entry"] != "program::program::main" or expected["status"] != "success" or not expected["values"]:
            raise ValueError(f"expected a concrete main result for {name}")
        sample = corpus_sample(name, tuple(int(value) for value in expected["values"]))
        yield examples.Case("corpus/" + name, source, (sample,)), linked, None


def fixtures(target):
    yield from target_examples(target)
    yield from byte_examples()
    yield from project_examples()
    yield from identity_resolution()
    for width in (8, 16, 32, 64, 128, 256):
        yield basic_integer(width, signed=False)
        if width < 256:
            yield basic_integer(width, signed=True)
        yield unsigned_edges(width)
        yield legacy_integer(width)
    yield from corpus_examples()
