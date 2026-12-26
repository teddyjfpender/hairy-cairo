# See what each entry point can do with `hc facts` and `hc panics`

`hc facts` reads the Sierra of a contract and lists for each entry point what it can do: the storage it reads and
writes, calls to other contracts and classes, a replacement of the class, events, messages to L1, and which check of the
caller stands before each of them. `hc panics` lists how an entry point can fail, with the text of the panic. Both take
seconds, need no source, and send nothing.

**Use them only on projects whose build you would run.** If a class file is older than its source, they build the project again, and that [can start programs](reference/conventions.md#projects-from-somebody-else) that the project
names.

```sh
hc facts target/dev/vault_Vault.contract_class.json
hc panics target/dev/vault_Vault.contract_class.json --entry withdraw
```

This is a part of the report on a small vault:

```
pause
  writes      paused, only if caller == self.owner (src/lib.cairo:48)
  reads       owner
  uses        caller
  never       calls, library calls, deploys, replaces the class, emits, messages to L1 (proved)
  panics      in 8 ways, listed by hc panics

upgrade
  replaces    the class by class, without a known check of the caller (src/lib.cairo:53)
  never       writes, reads, calls, library calls, deploys, emits, messages to L1 (proved)
  panics      in 4 ways, listed by hc panics

withdraw
  writes      balances[caller], can be after a call to another contract (src/lib.cairo:41)
  reads       balances[caller], paused, token
  calls       transfer of self.token (src/lib.cairo:40)
  emits       Paid, can be after a call to another contract (src/lib.cairo:42)
  uses        caller
  never       library calls, deploys, replaces the class, messages to L1 (proved)
  panics      in 15 ways, listed by hc panics
```

Two lines there need a closer look. Everyone can replace the class with `upgrade`, and `withdraw` writes the balance
after it has called the token.

## What an answer means

**A missing row means something, and a row alone does not.** The lists have everything that the code can do on any path,
also on paths that no input takes. So an effect that is not in the list does not happen in the code of this class. That rests on
one rule: only an operation that takes the system pointer can make a system call, and the report has each such
operation that the entry point reaches. An operation that takes this pointer and that the command does not know is `unknown`.

| Line | Meaning |
| --- | --- |
| `writes`, `reads` | A storage variable. `balances[caller]` is an entry of a map, with its key. |
| `computed address` | An address that depends on data. The write can go to every variable that such data can name, and the report is `unknown`. |
| `only if …` | A check of the caller, or of the L1 sender, that holds on every path to this line. See below. |
| `without a known check of the caller` | At a class replacement: the command found no such check. There can be one that it does not understand. |
| `can be after a call to another contract` | Some path calls another contract first. That contract can call back before this line. |
| `calls` | The entry point that is called, and where the address of the contract comes from |
| `never … (proved)` | Kinds of system calls that this entry point does not make. The checker proved it. |
| `never … (estimated)` | The same, from the reading of this command alone |
| `never in its own code` | The entry point runs the code of another class, and that code can do anything to this contract |

- The command reads one class. A contract that is called can call other entry points of this one, and their rows count then too.
- `self.token` stands for the value that the storage had when it was read.
- `<arguments, storage>` stands for a value that the command does not follow. Only what it was made of is known.
- An amount, a comparison of times or a signature is not a check of the caller. The JSON has these in `conditions` too.

### Names

The network knows a variable only by the hash of its name. The command takes words from the ABI, from the debug data, and from the
source files if they are on this computer. A word is a name only if its hash is the address, so a class cannot give a
variable a false name. It also tries the names of variables and entry points in common libraries and tokens. A variable without
a known name is `slot 0x…`.

### Checks of the caller

`only if caller == self.owner` means: every path to this line went through this comparison, in this function or in the
functions around it, and it had this result. If there are several ways past the checks, they are joined with `or`.

- It does not say that the check is enough, or that `owner` has the right value.
- `only if self.role_members[…][caller] passes a check` means that something computed from this value is tested, and that the
  command does not know how.
- `which this call can write first` means that the same call can change the storage that the check reads.
- A signature check and a check in another contract are not in this list, because they do not compare the caller.

### What is proved

[`hc-check sierra-effects`](spec/29-same-behaviour.md#299-system-calls-that-a-function-never-makes) proves for each
entry point which system calls it never makes, for all inputs and for all answers of other contracts. The proof is about Sierra
and not about CASM. Everything else in the report is `estimated`: the names, addresses, conditions, and the
texts of the panics. No theorem is about them.

## Panics

`hc panics` prints the text of each panic, as the source has it, and the line. A line can be that of other code nearby,
because the compiler joins the same endings of several functions.

| Text | Meaning |
| --- | --- |
| `'not the owner'` | The data of the panic |
| `computed data: …` | The text depends on data, such as a number in a message |
| `the error of the other code in call_contract` | The called contract failed, and its error goes on to the caller |
| `the error of the system call storage_read` | The network refuses the system call |

It has the panics of this class only. A call also fails if the called contract does, or if the transaction runs out of gas in
the network. Many rows in a small contract are normal: each argument and each stored value can have a wrong form.

## Options

| Option | Meaning |
| --- | --- |
| `--entry NAME` | Only this entry point, by name or selector. You can repeat it. A name that no class has is an error. |
| `--markdown FILE` | Also write a table for a pull request |
| `--json`, `--report FILE`, `--allow-unknown`, `--allow-stale` | As in [all commands](reference/conventions.md#options) |

With a directory, the commands read all `*.contract_class.json` files in it.

The exit code is 0 if the report is complete, 2 on an error, and 3 if something is unknown: a computed address, code of another class, or
an operation that the command does not know. There is no code for a finding, because the command cannot know which
effects you want. To notice a new one, keep the JSON and compare it with that of the next version.

## JSON

The formats are `hc-facts/v1` and `hc-panics/v1`. They have the [common fields](reference/conventions.md#json) and, for each entry of
`classes[].entry_points[]`:

| Field | Meaning |
| --- | --- |
| `writes[]`, `reads[]` | `place` as text, `variable`, `address` in full, the `keys` of a map, and `cells`: the felts of the value, or `null` for any of them. `text` is true for a stored `ByteArray`, whose parts have addresses of their own. `values` has what is written. |
| `calls[]` | `kind` (`call`, `library call`, `deployment` or `meta transaction`), `target` and `entry_point` |
| `replaces_class[]`, `events[]`, `messages[]` | `class`, `event` and `to` |
| `…[].conditions[]` | `text`, whether it compares the `caller`, and `own_write` if this call can change what it reads |
| `…[].after_call`, `…[].places[]`, `…[].sites` | Whether another contract can run before it, the lines, and how many operations the row stands for |
| `uses`, `questions`, `reads_gas` | Fields of the execution info, block hashes and class hashes of contracts, and the gas counter |
| `computations` | System calls that only compute, such as Keccak |
| `never[]` | `effect` and `basis` |
| `own_code_only` | Whether `never` is only about the code of this class |
| `unknown[]` | `text`, `places`, and `computed_address` |
| `view` | Whether the ABI calls it a view |
| `panics[]` | `text` or `null`, `known`, `data`, `failed_call` and `places` |

`classes[].checker_problem` says why there is no proof, and is `null` if there is one.

## How it was tested

`tools/check_facts_command.py` has a contract with effects behind calls, loops, recursion, generic code, library
calls and enum values, and with checks that hold on some paths only. The report must have each of them, and no more. The
same test runs every entry point on the official runner with many inputs, and each address, call, event, message and panic of a run
must be in the report. We also did this with network classes, among them the STRK token. A run shows only
what its inputs reach, so this is a test and not a proof.
