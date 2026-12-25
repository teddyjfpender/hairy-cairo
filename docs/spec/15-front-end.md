# 15 Front end

The Cairo front end turns a Cairo 2.x crate (the corelib plus user code) into Sierra that
`hc-compile` lowers to certified CASM. It lives in `hs/hc-front` and is developed by three
agents in parallel (fe-syntax, fe-sem, fe-lower); this chapter fixes the pipeline, the IRs,
the Haskell module boundaries and who owns what, so the three can build against each other.

It refines [03 §3.1-3.3](03-pipeline-and-IRs.md): where the two disagree on the front end,
this chapter wins (03 §3.2 placed linearity and panics in Core; here they move to Lowered,
§15.4, mirroring upstream, where `cairo-lang-lowering` makes them explicit).

The target is Cairo 2.22.0, and `--target-cairo` accepts no other value. It fixes the
syntax, feature checks and Sierra generation, including the use of `enum_match_v2`.
Differential tests compare the output with the pinned oracle.
The front end itself is **not certified**. Unsupported constructs should produce
a diagnostic (`FE-SYN-n`, `FE-SEM-n` or `FE-LOW-n`).

The members of a tuple can be read, moved and assigned one at a time, as in `q.0` and `q.1.0 = x`. As in the
pinned compiler, the name is the position exactly as written: `q.00` and `q.0_u8` name no member. A tuple with a
member that has only `Destruct`, such as a dictionary, must still be taken apart with a pattern. The pinned compiler
drops it, and this front end refuses the program.

One more limit holds for tuples and structs. If two members of a value without `Copy` are passed by `ref`, and a member
is moved after that, the front end refuses the program with `E3001: use after move`, although nothing was moved
before. The pinned compiler accepts it. An example is `q.0.append(1); q.1.append(1); eat(q.0) + eat(q.1)` with two
arrays in `q`. Take the value apart with a pattern first.

A program with a warning is refused, as by the pinned compiler, unless the caller allows warnings
(`--allow-warnings`). Then the seven warnings `E0001`, `E2064`, `E2069`, `E2070`, `E2100`, `E3000` and `E3004` are
reported and the program compiles. An error is always reported before a warning. Three warnings of the pinned compiler
are still errors here: `E2066` (a deprecated trait), `E2192` (a pattern without its argument) and `E2200` (an unstable
feature).

A file without a manifest has the edition `2023_01`, as for the pinned compiler, or the one of `--edition`.
Since `2025_12` a member that is read through a snapshot has the type of its declaration, which needs `Copy` unless `@`
stands before it (`E3003`). In older editions it is a snapshot.

`print!`, `println!` and `PrintTrait` compile. `{:?}` works for numbers, `bool`, `ByteArray`, addresses, snapshots,
arrays, spans, tuples, boxes, ranges, `Option`, `Result` and types with `#[derive(Debug)]`. A type that contains itself through `Box` is refused with `FE-SEM-0: recursive type layout`.

On 2.22.0 the frontend checks direct user calls in constant contexts
against the selected declaration. Forwarded equality has an additional
check after inference. It inspects nested arguments even if evaluation
would skip them. [Chapter 17](17-source-assurance.md#175-constant-evaluation)
describes the scope, versioned regression and outstanding proof obligations.

## 15.1 Pipeline

```
 files ──load──▶ Syntax ──expand──▶ Syntax ──resolve/check──▶ Core ──mono──▶ Core(closed)
 (crate tree)    (per file,          (plugins and inline       (typed, trait-     (INV-CORE-1)
                  spans)              macros desugared)         resolved)
                                                                       │
                       Sierra (hc-sierra Program) ◀──gen── Lowered ◀──lower
                       │                                   (ownership, drop/dup, panics
                       ▼                                    as enums, loops as recursion,
                    hc-compile (certified Sierra→CASM)      flat blocks)
```

| Stage | Module(s) | Input → output | Owner |
|-------|-----------|----------------|-------|
| load | `HairyCairo.Front.Resolve.Project`, `HairyCairo.Front.Syntax.Crate` | project or source path → `Crate Span` (dependencies, module tree, `mod x;` resolved to files) | fe-syntax |
| lex | `HairyCairo.Front.Lexer` | `Text` → `[Token]` | fe-syntax |
| parse | `HairyCairo.Front.Parser` | `[Token]` → `SyntaxFile Span` | fe-syntax |
| print | `HairyCairo.Front.Pretty` | `SyntaxFile a` → `Text` (re-parses to the same tree) | fe-syntax |
| dump | `HairyCairo.Front.Syntax.Dump` | `SyntaxFile a` → canonical dump (§15.6) | fe-syntax |
| expand | `HairyCairo.Front.Expand` | `Crate Span` → `Crate Span` for `#[derive]`, `#[generate_trait]`, inline macros (`array!`, `panic!`, `assert!`, `format!`, `write!`, `println!`, `selector!`, `consteval_int!`, user `macro` items) and a subset of Starknet contracts and components | fe-sem |
| resolve | `HairyCairo.Front.Resolve` | names, `use`, visibility, module items | fe-sem |
| check | `HairyCairo.Front.Typecheck` | inference, trait/impl selection, associated items, closures, `Core.Program` | fe-sem |
| mono | `HairyCairo.Front.Mono` | `Core.Program` → closed monomorphic `Core.Program` | fe-sem |
| lower | `HairyCairo.Front.Lower` | `Core.Program` → `Lowered.Program` | fe-lower |
| gen | `HairyCairo.Front.Sierra` | `Lowered.Program` → `HairyCairo.Sierra.Program.Program` | fe-lower |
| facade | `HairyCairo.Front` | `compileCairo`: the whole chain, one error type | fe-lower (fe-syntax seeds it) |

Further passes go in submodules of the owning stage (`HairyCairo.Front.Typecheck.Infer`,
`HairyCairo.Front.Lower.Borrow`, ...). No module imports a later stage. `hc-front` depends on
`hc-core` and `hc-sierra` (DEP-9 as amended in 11 §11.3; the gen stage needs Sierra types).

### Offline Scarb projects

The native loader accepts a `.cairo` file, a crate directory or a `cairo_project.toml`
or `Scarb.toml` manifest. It resolves local path dependencies directly. For registry
and Git dependencies, use an existing checkout and the project's pinned Scarb
with every dependency already present in its cache. From the project directory,
generate metadata and supply it explicitly to the native loader.

```sh
scarb --offline --quiet --manifest-path Scarb.toml metadata --format-version 1 > metadata.json
HC_SCARB_METADATA="$PWD/metadata.json" hc-hs compile-cairo Scarb.toml -o program.json --target-cairo 2.22.0
```

**Only use metadata from a trusted build.** The JSON is a build input that names
absolute paths, including sources outside the workspace. Regenerate it when
changing checkout, cache, package versions or features. The loader checks the
selected manifest, package and component identities, declared dependency edges
and source targets. These consistency checks cannot authenticate a supplied
graph or its files. Include the metadata and its referenced sources in the
same trust boundary as local path dependencies. The compiler never fetches a
dependency or executes a plugin from this file.

Choose a member's `Scarb.toml` when a virtual workspace has multiple buildable
members. The loader prefers a `starknet-contract` unit and otherwise selects a
`lib` unit. Ambiguous choices fail. Each component supplies its own dependency
namespace and configuration. Older metadata without component edges uses
declared package dependency names when unambiguous. The selected Cairo target
remains explicit. Direct source files and `cairo_project.toml` inputs ignore
`HC_SCARB_METADATA`.

`hc-syntax --starknet` can inventory contracts, components and interfaces
without lowering a package. A successful inventory alone does not establish
that all methods compile. Native `compile-cairo` emits a Sierra program.
Building a deployable contract class and running third-party plugins still
require the corresponding Scarb toolchain.

### Checking a Starknet project

From the compiler repository, use the matching pinned `hc-syntax`, `hc-hs` and
`hc-oracle` executables. Point `--contracts` at the directory containing the
existing Scarb `*.starknet_artifacts.json` and contract classes. If the package
requires registry or Git dependencies, also export `HC_SCARB_METADATA` as
described above.

```sh
python3 -I tools/check_starknet.py "$(command -v hc-syntax)" \
    --project /path/to/package/Scarb.toml --contracts /path/to/target/dev \
    --compile-project --hs "$(command -v hc-hs)" --oracle "$(command -v hc-oracle)"
```

`--contracts` compares module paths, selectors, entry kinds, input names and
order, mutability, event variants and component payloads. It requires the same
set of contracts in the source inventory and artifact manifests.

`--compile-project` is independent and optional. It compiles the root package
to ordinary metered Sierra and verifies each generated entry wrapper by its
qualified name, including embedded implementation aliases. The signature
must accept a felt span, return a panic result containing a felt span and
thread the same builtins, including gas and system state. Unused dependency
wrappers can be absent. The tool compares instructions and bytecode from
both CASM compilers on this native Sierra. It does not compare generated
Sierra with Scarb's Sierra, execute the project's transactions or determine
whether a contract can be deployed.

## 15.2 Syntax (`HairyCairo.Front.Syntax`, fe-syntax)

An abstract syntax tree that keeps every distinction upstream's green tree makes
(`cairo-lang-syntax-2.22.0/src/node/ast.rs`, cited, not copied) and drops trivia and
separators. Every node carries an annotation `a`; the parser produces `a = Span`
(`Span { spanStart, spanEnd }`, byte offsets into the file, as upstream's `TextOffset`).
All node types derive `Functor`, so `() <$ t` erases spans and `parse (pretty t) == t`
holds up to that erasure (INV-SYN-2).

Shape (constructor names follow upstream's `SyntaxKind`s so the dump in §15.6 is a
mechanical map):

- `SyntaxFile a = SyntaxFile a [Item a]`.
- `Item`: `ItemConst`, `ItemModule` (inline body or `;`), `ItemUse`, `ItemFunction`
  (`const fn` too), `ItemExternFunction`, `ItemExternType`, `ItemTrait`, `ItemImpl`,
  `ItemImplAlias`, `ItemStruct`, `ItemEnum`, `ItemTypeAlias`, `ItemInlineMacro`,
  `ItemMacroDeclaration`; each with attributes and visibility (`pub`, `pub(crate)`).
- `TraitItem`: function (with or without default body), type, const, impl.
  `ImplItem`: function, type alias, const, impl alias and the nested items upstream accepts.
- `Expr`: path, literals (number with optional suffix, short string `'..'` with optional
  suffix, byte-array string `".."`, `true`, `false`), parenthesised, tuple, unary
  (`! ~ - @ * &`), binary (every operator including `.` member access and `= += -= *= /= %=`,
  `.. ..=`), function call, struct constructor (with `..tail`), block, `match`, `if` (condition
  lists with `let` and `&&`), `loop`, `while`, `for`, closure, `?`, field-init shorthand,
  indexing, inline macro (token trees kept verbatim), fixed-size array, `_`.
- `Statement`: `let` (with type and `else` block), expression (with or without `;`),
  `continue`, `return`, `break` (optional value), item (`const`, `use`, `type`).
- `Pattern`: `_`, literals, identifier (with `ref`/`mut`), struct, tuple, enum (with
  optional inner pattern), fixed-size array, path; or-patterns at match arms and `let`
  conditions.
- Paths: segments with optional generic arguments (`Foo::<T>` in expressions, `Foo<T>` in
  types), named generic arguments (`T: u8`), `$` placeholders (macro expansions).
- Generic parameters: type, `const N: T`, `impl I: Tr<..>[Assoc: T]`, anonymous `+Tr`,
  negative `-Tr`.

| Id | Invariant |
|----|-----------|
| INV-SYN-1 | Every span is within the file and a node's span contains its children's spans. |
| INV-SYN-2 | `parse (pretty t) == t` after erasing spans, for every tree the parser produces. |
| INV-SYN-3 | The parser accepts a file iff upstream's parser reports no error diagnostic for it (checked differentially on the corpus and the corelib, §15.6). |
| INV-SYN-4 | Accepted files have the same tree shape as upstream (canonical dump equality, §15.6). |

Errors: `SyntaxError { errId :: Text (FE-SYN-n), errSpan :: Span, errMessage :: Text }`.
The parser stops at the first error (no recovery: we compile or refuse, we are not an IDE).

## 15.3 Core (`HairyCairo.Front.Core`, fe-sem)

Resolved, typed and trait-resolved; generic but monomorphisable. Names are fully qualified
(`QualName ["core","array","ArrayImpl","append"]`), every expression carries its type, every
method call and operator is a call to a concrete impl function or to an impl parameter of the
enclosing generic function, every `use`, alias and macro is gone, closures are explicit
values with captured variables listed. Loops, `break`/`continue`/`return`, `?` and panics stay
structured (Lower removes them). `HairyCairo.Front.Mono` instantiates generics from the
entry points, producing closed Core (INV-CORE-1).

The type skeleton (`Ty`, `Expr`, `Pattern`, `FnDecl`, `TypeDecl`, `Program`) is committed as a
stub by fe-syntax so fe-lower can code against it; fe-sem owns and may extend it (additive
changes; a renamed constructor is announced in the commit message).

| Id | Invariant |
|----|-----------|
| INV-CORE-1 | After Mono: closed and monomorphic, no type or impl variables. |
| INV-CORE-2 | Well-typed: every node's type agrees with its children under the Core typing rules. |
| INV-CORE-4 | Implicits explicit on every function (RangeCheck, GasBuiltin, ...), as upstream infers them. |
| INV-CORE-6 | Every `extern` call names a libfunc in the pinned registry (`libfuncs/index.json`). |
| INV-CORE-7 | Every trait call resolved: no method syntax, operator or `impl` lookup remains. |

## 15.4 Lowered (`HairyCairo.Front.Lower`, fe-lower)

The Haskell form of 03 §3.3 (LIR), modelled on upstream `cairo-lang-lowering`
(`objects.rs`): functions of flat blocks of statements over SSA variables, block ends
`Return | Panic | Goto | Match`. Relative to Core: ownership explicit (`Dup` needs `Copy`,
`Drop` needs `Drop`, snapshots and desnaps explicit), panics as `PanicResult` enums
(INV-CORE-5 moves here as INV-LOW-5), loops as recursive functions with their captured
variables as parameters, `?` and `break`/`continue`/`return` as block ends, implicits threaded
(gas withdrawal points placed as upstream places them).

| Id | Invariant |
|----|-----------|
| INV-LOW-1 | SSA, every use dominated by its definition (= INV-LIR-1). |
| INV-LOW-3 | Linear: each variable consumed exactly once except through explicit `Dup`/`Drop` (was INV-CORE-3). |
| INV-LOW-5 | A function that can panic returns `PanicResult<T>`; `Panic` ends only such functions (was INV-CORE-5). |
| INV-LOW-7 | No `NotSet` block ends (= INV-LIR-7). |

## 15.5 Sierra (`HairyCairo.Front.Sierra`, fe-lower)

Generates `HairyCairo.Sierra.Program.Program` (the type `hc-compile` already consumes):
type and libfunc declarations with upstream's long ids, statements, function signatures,
debug names. The target is upstream's own Sierra for the same source, so that the
byte-identity ladder of §15.7 is reachable (store/rename/drop placement as
`cairo-lang-sierra-generator-2.22.0` does it, cited, not copied).

### Optional passes

The default output aims to follow upstream, including its gas. The corpus shows it for its
own programs. Other programs can cost more or less than with upstream, and
`check_front_passes.py` counts the calls that cost more. `--passes` takes a
comma-separated list and runs these passes in the given order, after
specialization and before copies, drops and stores are placed:

| Name | Pass |
|------|------|
| `cse` | reuse the result of an identical total operation on every path to it |
| `dedup` | keep one copy of code that several blocks end with |
| `params` | drop parameters that no execution reads, through recursion too |

`params` never changes an ordinary free function. The front end treats every free
function without generic parameters as an entry point, and an entry point keeps its
signature. Only instances of generic functions and functions of an `impl` can lose a
parameter, unless a coupon refers to them.

The passes live in `HairyCairo.Front.Lower.Passes`. A pass only proposes sites.
The driver compiles the program with and without them and reads the final gas
tables. In each function the two versions are walked together. A site is
refused if any path is charged more at any block, counting entry costs,
withdrawals and refunds, or if a comparison is not possible. Sites are also
refused if they bring no gain. Passes therefore need gas metering and are not
available with `--no-gas`. The final blocks go through the same ownership and
type checks as the default output.

`--inline-below N` inlines functions of fewer than N words. The default is 120. Longer
inlining can save gas or cost it. `hc optimize SOURCE --contract` tries several limits with several orders of
the passes and keeps the cheapest version that the improvement checker accepts
([ADR 0059](../adr/0059-front-versions.md)).

This selection is untrusted, and the output may be called proved only if a
checker with a soundness theorem accepts it. `--facts FILE` writes [value
ranges and recursion limits](19-facts.md) for the result.

```sh
python3 -I tools/check_front_passes.py HC_ORACLE HC_HS O2_RUN --report passes.json
```

The script compares each pass alone and all together with the reference
compiler and the default output, on results, panics, gas and tight budgets.
`make front-passes` runs it on the corpus and the O1 workloads.

## 15.6 Differential testing of the syntax stage

`hc-oracle` gains a `hc-parse-dump` binary: it parses a file with upstream's parser
(`cairo_lang_parser::utils::SimpleParserDatabase`) and prints a canonical dump; the Haskell
side prints the same dump from its tree (`HairyCairo.Front.Syntax.Dump`). The dump is a
bracketed preorder walk over a fixed set of node kinds (expressions, statements, patterns,
items, members, variants, parameters, attributes, generic arguments and parameters, use paths,
arguments, match arms, conditions) that emits the text of identifier, number, string, short
string, `true`, `false` and `_` terminals and of the operator of each unary and binary
expression. Trivia, keywords and separators are not emitted. Equality of dumps checks tree
shape, precedence, associativity and which tokens land where (INV-SYN-4); a file upstream
rejects must be rejected by us too (INV-SYN-3).

## 15.7 Fidelity ladder (per corpus program)

| Level | Meaning | Check |
|-------|---------|-------|
| F0 | not parsed | — |
| F1 | parses with no error | `hc-front-syntax-test` |
| F2 | dump equals upstream's | `hc-parse-dump` differential |
| F3 | resolves and type-checks to Core; Core lint clean | fe-sem tests |
| F4 | lowers and generates Sierra that `hc-sierra` validates (INV-SIERRA-*) | fe-lower tests |
| F5 | our Sierra agrees with the oracle's by execution on generated inputs (D-FRONT, REQ-FID-6) | `hc-conform` |
| F6 | our Sierra equals the oracle's up to debug names | `hc-conform` |

Hairy lesson: reproduce upstream exactly (F6) before improving; improvements to the
front end's output are made only after F6 and only with the cost model's measurements.
Coverage numbers are recorded in `docs/milestones/` from commands, never estimated.

## 15.8 Ownership and merge rules

| Paths | Owner |
|-------|-------|
| `src/HairyCairo/Front/{Syntax,Lexer,Parser,Pretty}*`, `test/syntax/`, `rs/hc-oracle/src/bin/hc-parse-dump.rs` | fe-syntax |
| `src/HairyCairo/Front/{Core,Expand,Resolve,Typecheck,Mono}*`, `test/sem/` | fe-sem |
| `src/HairyCairo/Front/{Lower,Sierra}*`, `src/HairyCairo/Front.hs`, `test/lower/` | fe-lower |

Each agent has its own test-suite (`hc-front-syntax-test`, `hc-front-sem-test`,
`hc-front-lower-test`) so test mains do not conflict; `hc-front.cabal` edits are additive
lines in the owner's block of `exposed-modules`.
