# Check the storage of an upgrade with `hc upgrade-check`

An upgrade replaces the code of a contract and leaves its storage. `hc upgrade-check` compares the storage that two
versions of the source declare, and tells for each variable whether the new version reads what the old one wrote.

```sh
hc upgrade-check deployed-version/ new-version/
hc upgrade-check deployed-version/ new-version/ --only Vault --markdown upgrade.md
```

Both arguments are directories with a `Scarb.toml`. It uses no network, so run `scarb fetch` in both if they have dependencies.
It needs the pinned Scarb (`HC_SCARB`) and `hc-oracle`.

**Use it only on projects whose build you would run.** The command itself runs no build plugin. But it asks Scarb to read the
project, and for a build plugin in a local directory Scarb starts Cargo there. Cargo obeys the `.cargo/config.toml` of that
directory, which can name any program. `hc` writes nothing into the projects, but Scarb writes a `Scarb.lock` if there is none, and Cargo a
`Cargo.lock` into the directory of such a plugin.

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
| `changed` | Some old value reads as another one, fails, or is not reached. Or the variable is new, and its type cannot be read from an empty cell |
| `removed` | The new version has no variable at this address. The old values stay there, and nothing reads them |
| `new` | The old version has no variable at this address, and an empty cell reads as 0. A new entry of a map or a vector can still need a write before the first read, and the report says so |
| `unknown` | The command cannot tell. Read the reason and the source |

The total is `fits` only if each variable is `same`, `compatible` or `new`, and no other finding is open. It is `changed` if
something is changed or removed, and otherwise `unknown`. The exit code is 0, 1 or 3, and 2 is an error.

**This is a comparison and not a proof.** It compares what two sources declare. It does not show:

- that the old source is the deployed class. Compare the class hash of a build with the one on the network. The report has
  the class hash that Cairo 2.22.0 gives, and another compiler version gives another one;
- that a value with the same name and type has the same meaning. If `fee` was a percentage and is in basis points
  now, the storage fits and the contract is wrong. A type with another name and the same members counts as the same type;
- that a migration is right;
- what older versions left at an address. If version 1 had a variable that version 2 removed, version 3 can find its
  values there. Compare with all versions that were deployed;
- what other builds look like. It reads the contracts that Scarb builds with the default features. If you deploy a build with
  other features, the storage can be another one;
- that code in another contract uses the same impls. If a function in the module of one contract packs a type in another way
  and a second contract calls this function, no line says so;
- a contract that a macro makes behind a `cfg` that is off, or one that got a new name. For a new name, use `--only OLD=NEW`;
- a contract in a file that is missing. If the old source has a module behind a feature that is off, and the file of the module
  is not there, a contract that the new version has at another path can be `fits` as a new one;
- that each stored value belongs to its type. If the old version wrote into the cells of a variable with a system call, a value
  there can be outside of the type. No finding says so, and `same` and `compatible` are only about values of the type;
- that the cells of a variable have only values of its type. If the code keeps values of another type there, for example an enum
  in an array of felts, and that other type changes, no line says so.

Contracts with a `Store` written by hand, such as one for a list type, often get `unknown`, because the command cannot follow
the cells that such code uses.

## What it looks at

- **Addresses.** The address of a variable is the hash of its name, or of the name in `#[rename("…")]`. The name of a component
  is in no address, so a variable that moves from a contract into a component, or into another component, stays where it is.
  For the same reason a new component can take an address that an old variable had. A new name with `#[rename]` at the old
  address is `same`. But if the new name had another address before, or the old name has the address of another variable now,
  the answer is `changed`: the variables have changed places. If the old name is at a new address, it is `unknown`.
- **Structs, tuples and arrays** have their members side by side. A new member in front moves all others, and the report says
  which one is read in its place. A new name at the same place is `unknown`: it can be only a name, or another field.
- **Enums** are stored as numbers, which depend on the order of the variants and on `#[default]`. Without a default the first one
  is 1. With one, the default is 0, and only the variants in front of it move up. So a `#[default]` that somebody adds can
  give stored values another meaning. An enum without variants has no cell, so its first variant moves what comes after it.
- **A type argument without a member**, such as the `T` of a buffer that has only felts, is `unknown` if it changed: the code can
  keep values of it in these felts.
- **New members and new variables** read cells that nobody wrote. This fails for an enum without a variant with the number 0, and for `NonZero`:
  the answer is `changed`. For a type with a packing of its own it is `unknown`, because only its code knows what an empty cell means.
- **Maps.** The keys are a part of the address. `Map<(A, B), V>` and `Map<A, Map<B, V>>` have the same addresses.
- **Vectors** have a length and elements, which are two rows. The length is in the cell where a plain variable with this name has its value.
  So a new `votes: u64` next to a component with `votes: Vec<…>` reads the length, and the answer is `unknown`.
- **Storage nodes** have one row for each member.
- **Packing.** For a type with a `StorePacking` or a `Store` of its own, the layout is what its code does. The command compares
  this code after compilation, and the names of all members and variants in the type, also inside of an `Array` or a `Box`.
  If one of them is not equal, the answer is `unknown`, or `changed` if the cells cannot fit.
- **Two impls for one type.** An impl of `Store`, `StorePacking` or `Hash` in a module of its own holds where the code names it.
  If the packages have a second one that fits the type, any code can use it, and the answer is `unknown`.
- **Long values.** A value has at most 256 cells. If a type grows above that, the answer is `changed`, because the code that
  reads or writes such a value fails.

If the two classes have the same class hash, a variable is `same` where the layout alone would leave it `unknown`.

## The new class

The command also compiles both contracts and compares the classes. These lines are findings too:

| Kind | What it says |
| --- | --- |
| `entry` | An entry point is gone, or a caller has to send or read other data. A function with a new name has another selector, so for a caller it is gone. This is the comparison of [`hc diff`](diff.md#abi) |
| `event` | The form of an event changed |
| `upgrade` | No entry point of the new version can replace the class, so this upgrade is the last one. Or an entry point replaces it, and no check of the caller is known, also if it was so before. A check compares the caller with storage, a constant or the contract. `caller != 0` is none, and neither is a comparison with an argument, or with storage that the same call can write first. A list of callers that are not allowed is none too, because it lets everybody else through. The line is also here if the check needs a new variable: it is 0 after the upgrade, so somebody has to be able to set it. The report lists the checks for the next upgrade as [`hc facts`](facts.md) finds them |
| `unset` | Only the constructor sets a new variable, and an upgrade does not run the constructor |
| `address` | The code uses an address that is computed or that no variable has, or a cell behind the end of a value, also in an entry of a map. Or it uses a value with a `Store` of its own: only that code knows how many cells it has, so the command cannot tell whether the code uses the next cells for something else |
| `code` | The code runs another class with a library call, which can use the storage in any way |
| `source` | There is no answer from the compiler: the source has an error, or needs a build plugin that does not come with Scarb. The command does not run such plugins. If you know that a plugin adds no storage, for example `snforge_scarb_plugin`, which makes tests, say so with `--trust-plugin`. It is also here if two packages of a workspace build the contract in different ways, for example with other features: choose one with `--package`. Nobody can accept this finding |

These rest on an analysis without a proof, as in `hc facts`. For `address` and `code`, an entry point that reaches the same
Sierra in both versions is no finding, because it uses this storage as before. But if there are new variables, or longer
ones, its old writes can already be in their new cells. Then it is a finding too. An old write to a constant address that no
variable has is a finding if there are new entries of maps or vectors, or new members of nodes: the constant can be the hash
of one of them.

A contract that only one version has is `new` or removed. If the compiler refuses the other version, the answer is
`unknown`, because the contract can be in the part that it cannot read. It is `unknown` too if the old version has no
contract at all, or has this contract and Scarb does not build it there. The command looks for it in all packages that the
old targets use, and also behind a `cfg` such as a feature that is off, in the files of such modules too. Only the file of a
module under `#[cfg(test)]` is not read, because Scarb sets `test` for no class. If only the name is the same, or if the
contract is in a package that no old target uses, the answer is `unknown` too, and you can accept it.

## Accept what you have reviewed

A migration can make a change right, and the command cannot see that. The report ends with a line for each open finding.
Copy the line into a file and write a reason after the `#`:

```
# Contract kind name = result mark # reason
Vault storage balances[ContractAddress] = removed 1f0c5a27b3e4 # migrate() copies them to shares, see test_migrate
Vault entry old_fee = removed 90be4417d2ac # no caller since version 2
```

With `--accept FILE` these findings are accepted, and the report still shows them. The mark is a fingerprint of the finding and of
what it rests on: the types of the variable, or the code of the entry point with the variables of both versions. So a line
accepts what somebody has read. If the types or this code change later, the finding is open again and has another mark, and
the report names the old line. It also names lines that no finding needs.

A `source` finding has no line. There is no answer for that source, so there is nothing to review.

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
