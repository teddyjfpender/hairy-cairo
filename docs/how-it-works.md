# How it works

This page is for engineers who know Cairo or compilers and have never used Lean. It explains why you
can rely on a result without trusting the compiler, and what is left to trust.

## The problem

A Cairo program becomes *Sierra*, a simple form with types. Sierra becomes *CASM*, the machine code that the
Cairo virtual machine (VM) runs. A prover then makes a proof that some run of the CASM happened. The verifier
of that proof never sees your Cairo code.

So a fault in the compiler matters twice. The program can compute the wrong thing, as with every compiler. And
it can leave a gap that a dishonest prover uses.

Here is such a gap. To divide 17 by 5, CASM does not compute the quotient. A *hint* asks the prover for a
quotient and a remainder, and the code checks that `17 = q * 5 + r` with `r < 5`. If the compiler forgets the
check `r < 5`, an honest prover still answers 3 and 2, and every test passes. A dishonest prover can answer
2 and 7. No test with an honest VM finds this.

## The idea: check each result

It is very hard to prove that a compiler is always right, and each change of the compiler breaks the proof. We
do something else. The compiler can be wrong. For each program, a small separate program, the *checker*,
decides if this one result is right.

```mermaid
flowchart LR
  source["Cairo source"] --> front["Front end<br/>(Haskell)"]
  front --> sierra["Sierra"]
  sierra --> back["Two compilers<br/>(Rust and Haskell)"]
  back --> casm["CASM"]
  back --> cert["Certificate"]
  sierra --> checker
  casm --> checker
  cert --> checker
  costs["Gas costs<br/>(official compiler)"] --> checker
  checker["hc-check<br/>(Lean)"] --> answer{"accepted<br/>or refused"}
  rules["Meaning of Sierra<br/>and CASM (Lean)"] --> checker
  classDef trusted fill:#fff3cd,stroke:#8a6d00,stroke-width:3px,color:#000
  classDef untrusted fill:#f1f3f5,stroke:#868e96,color:#000
  class checker,rules,costs trusted
  class front,back,cert untrusted
```

| In the diagram | Do you have to trust it? | If it is wrong |
| --- | --- | --- |
| Front end | Not for the step from Sierra to CASM. But most reports do not cover the step before it. | The Sierra may not match your source. For most programs, nothing in the report would show it. |
| The two compilers | No | The checker refuses, or the two disagree and the run stops |
| Certificate | No | The checker refuses |
| `hc-check` and the meaning of Sierra and CASM | **Yes** | It could accept a wrong program |
| Gas costs | **Yes**, for programs with gas | The amounts of gas could be wrong |

A contract class needs one more step, which is not in the diagram. The class holds its Sierra in a packed form,
and `hc` unpacks it. **You have to trust this step**: if it is wrong, the proof is about another program. To make
a fault less likely, the official code in `hc-oracle` unpacks the class too, and any difference stops the run.

With the option `--frontend upstream`, the official front end takes the place of ours in the diagram. It is needed for
programs that ours does not support yet, such as one with `println!`. Then no claim covers the step before the Sierra.

## What the checker does

The certificate says which words of the CASM belong to each Sierra statement, and where each variable is in
memory. The checker does not believe it. For each statement it

1. builds the CASM that this operation must have, and compares it word by word with the real one,
2. follows every variable through the program, including branches, loops and calls,
3. checks that each hint is the expected one, and that the code after it leaves the prover no choice that
   the Sierra operation does not allow.

If one statement has no rule, the program is not certified.

## What Lean adds

Lean is a language for programs and for mathematical proofs. The checker is a Lean program, and there is a
theorem about it, `check_sound`. In plain words:

> If the checker accepts a program, then take **any** memory and **any** run of the CASM that starts correctly,
> meets the listed assumptions and returns. The cells that it returns are a result that the Sierra function
> allows, or the Sierra run reaches an operation with a value of the wrong type.

*Any* is the important word. The theorem is not about the runs that we tried. It covers memory that no honest VM
would make, which is what a dishonest prover would use. [Honest runs and accepted runs](honest-runs.md) has
an example.

The operations have proofs of their own, such as the division above. Lean checks all of these proofs again when
the checker is built. The checks in `make check` refuse a proof with a gap or with an additional axiom.

The part after "or" is the open case. Another check follows the types of the values. If it accepts, the
report has the claim `typed` or `typed-family`, and the open case cannot happen for arguments that fit the
parameter types.

For contracts there is a second theorem, `Certified.within`. It is about whole calls: if the checker accepts an entry
point, every call of it that ends is a call of the Sierra program, with the same system calls in the same order, the
same gas and the same result or panic. It uses a model of Starknet that we wrote, and it takes the replies of
Starknet as given. [Certify a contract](guide/certify-a-contract.md#what-the-result-covers) says what it leaves out.

## What the theorem does not say

* **That a run exists or ends.** Few claims say so.
* **That the Sierra matches your source**, unless the report has a claim about the source. Those claims use our own
  model of Cairo, and only some kinds of programs have them. With a gas counter, some of them stop where the source
  can run out of gas. Without one, most of them hold only for an [honest placement of
  memory](guide/read-a-report.md#honest-placement), and not for every run that a prover could get accepted. For a few files that the checker knows by their
  exact text, the meaning is a specification that we wrote for that one file.
* **That the program is what you want.** A correct translation of a wrong program is a wrong program.
* **Anything about the network.** The replies of Starknet are an assumption. The network also compiles the
  Sierra again with its own compiler.
* **Anything about a deployed verifier.** We use a model of the CPU rules of the proof system.

[Assumptions](assumptions.md) is the complete list, in plain words.

## Why two compilers

Proofs find what does not fit the rules. They do not find a rule that we wrote down wrongly. So we also compare:
the Rust and the Haskell compiler must make the same CASM, and our tests compare it with the official compiler.
These are tests and not proofs, and the reports never count them as a claim.

## Go deeper

| If you want | Read |
| --- | --- |
| The exact theorem | [`check_sound`](../checker/HairyCairoChecker/SierraCasm/Kernel.lean) and [the Lean specification](spec/05-lean-spec.md) |
| The format of a certificate | [Certificates](spec/04-certificates.md) |
| The exact trust base | [Trust base](spec/02-trust-base.md) |
| Machine models | [The two machine models](spec/23-machine-models.md) |
| How we attack the checker | [Conformance and forgeries](spec/09-conformance-and-forgeries.md) |
