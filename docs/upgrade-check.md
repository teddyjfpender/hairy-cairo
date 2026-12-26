# Check the storage of an upgrade with `hc upgrade-check`

An upgrade replaces the code of a contract and leaves its storage. `hc upgrade-check` compares the storage that two
versions of the source declare, and tells for each variable whether the new version reads what the old one wrote.

```sh
hc upgrade-check deployed-version/ new-version/
hc upgrade-check deployed-version/ new-version/ --only Vault --markdown upgrade.md
```

Both arguments are directories with a `Scarb.toml`. It uses no network, so run `scarb fetch` in both if they have dependencies. It writes nothing into them, but Scarb writes a
`Scarb.lock` if there is none. It needs the pinned Scarb (`HC_SCARB`) and `hc-oracle`.

Cairo 2.22.0 has to compile both sources. If it refuses one, the answer is `unknown` until you have changed what it refuses.
If all errors are in the bodies of functions, or in a `use` that names one item, the report still compares the variables,
but not the classes. A `cairo-version` in the manifest that asks for another version is no obstacle,
and the report names it.

The layout does not come from a search in the text. The official compiler 2.22.0 reads the project with its dependencies,
editions, `cfg` and macros, and `hc-oracle` asks it for the types and for the code that stores them. So a type
in a dependency that changed is seen too, also if no line of your own code did.

## The answers

| Answer | Meaning |
| --- | --- |
| `same` | The same address, and the same values at it |
| `compatible` | Every value that the old version can store reads as the same value. For example, `u64` became `u128`, or a stored struct has a new member at its end |
| `changed` | Some old value reads as another one, fails, or is not reached |
| `removed` | The new version has no variable at this address. The old values stay there, and nothing reads them |
| `new` | The old version has no variable at this address, so it reads as 0 |
| `unknown` | The command cannot tell. Read the reason and the source |

The total is `fits` only if each variable is `same`, `compatible` or `new`, and no other finding is open. It is `changed` if
something is changed or removed, and otherwise `unknown`. The exit code is 0, 1 or 3, and 2 is an error.

**This is a comparison and not a proof.** It compares what two sources declare. It does not show:

- that the old source is the deployed class. Compare the class hash of a build with the one on the network. The report has
  the class hash that Cairo 2.22.0 gives, and another compiler version gives another one;
- that a value with the same name and type has the same meaning. If `fee` was a percentage and is in basis points
  now, the storage fits and the contract is wrong;
- that a migration is right;
- what older versions left at an address. If version 1 had a variable that version 2 removed, version 3 can find its
  values there. Compare with all versions that were deployed.

## What it looks at

- **Addresses.** The address of a variable is the hash of its name, or of the name in `#[rename("…")]`. The name of a component
  is in no address, so a variable that moves from a contract into a component, or into another component, stays where it is.
  For the same reason a new component can take an address that an old variable had.
- **Structs, tuples and arrays** have their members side by side. A new member in front moves all others, and the report says
  which one is read in its place. A new name at the same place is `unknown`: it can be only a name, or another field.
- **Enums** are stored as numbers, which depend on the order of the variants and on `#[default]`. Without a default the first one
  is 1. With one, the default is 0, and only the variants in front of it move up. So a `#[default]` that somebody adds can
  give stored values another meaning.
- **New members** read cells that nobody wrote. This fails for an enum without a variant with the number 0, and for `NonZero`.
- **Maps.** The keys are a part of the address. `Map<(A, B), V>` and `Map<A, Map<B, V>>` have the same addresses.
- **Vectors** have a length and elements, which are two rows.
- **Storage nodes** have one row for each member.
- **Packing.** For a type with a `StorePacking` or a `Store` of its own, the layout is what its code does. The command compares
  this code after compilation. If it is not equal, the answer is `unknown`, or `changed` if the cells cannot fit.

If the two classes have the same class hash, a variable is `same` where the layout alone would leave it `unknown`.

## The new class

The command also compiles both contracts and compares the classes. These lines are findings too:

| Kind | What it says |
| --- | --- |
| `entry` | An entry point is gone, or a caller has to send or read other data. A function with a new name has another selector, so for a caller it is gone. This is the comparison of [`hc diff`](diff.md#abi) |
| `event` | The form of an event changed |
| `upgrade` | No entry point of the new version can replace the class, so this upgrade is the last one. Or an entry point replaces it, and no check of the caller is known. The report lists the checks for the next upgrade as [`hc facts`](facts.md) finds them |
| `unset` | Only the constructor sets a new variable, and an upgrade does not run the constructor |
| `address` | The code uses an address that is computed or that no variable has |
| `code` | The code runs another class with a library call, which can use the storage in any way |
| `source` | There is no answer from the compiler: the source has an error, or needs a build plugin that does not come with Scarb. The command does not run such plugins. If you know that a plugin adds no storage, for example `snforge_scarb_plugin`, which makes tests, say so with `--trust-plugin` |

These rest on an analysis without a proof, as in `hc facts`. For `address` and `code`, an entry point that reaches the same
Sierra in both versions is no finding, because it uses this storage as before. But if there are new variables, or longer
ones, its old writes can already be at their addresses. Then it is a finding too.

A contract that only one version has is `new` or removed. If the compiler refuses the other version, the answer is
`unknown`, because the contract can be in the part that it cannot read. It is `unknown` too if the old version has no
contract at all.

## Accept what you have reviewed

A migration can make a change right, and the command cannot see that. Write the finding into a file, with a reason:

```
# Contract kind name = result # reason
Vault storage balances[ContractAddress] = removed # migrate() copies them to shares, see test_migrate
Vault entry old_fee = removed # no caller since version 2
```

With `--accept FILE` these findings are accepted, and the report still shows them. A line accepts one result: if `removed`
becomes `changed` later, it is open again. The report names lines that no finding needs.

## Options

| Option | Meaning |
| --- | --- |
| `--only NAME` | Only this contract, by name or path. `OLD=NEW` if the contract has another name now. Without it, contracts belong together if they have the same path, or a name that is there only once |
| `--package NAME` | Only contracts of this package of the workspace |
| `--profile NAME` | The Scarb profile, `release` if you do not say |
| `--trust-plugin NAME` | You know that this build plugin adds no storage. Without this, a source that needs one is `unknown`. The command does not run it, and the report says that the answer rests on your word |
| `--accept FILE` | Accepted findings |
| `--json`, `--report FILE`, `--markdown FILE` | [As for all commands](reference/conventions.md) |

`tools/check_upgrade_command.py` tests the command with pairs of contracts. For each pair the old class writes and the
new class reads on the same storage, and where the command says `same` or `compatible`, both have to read the same.
