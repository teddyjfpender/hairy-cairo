# Honest runs and accepted runs

A VM shows what an **honest** run does. A proof about compiled code must cover
**every run a prover could get accepted**, which can include runs no VM would
produce. So we use three models of the Cairo machine:

| Model | What it describes | How we use it |
| --- | --- | --- |
| The published CPU relation of [Avigad et al.](https://arxiv.org/abs/2109.14534) | Which CPU steps the proof system allows, over field elements | The target for claims about compiled code |
| `Casm.Step` | Our own machine model | Internal proofs. For checked code, steps of the published relation are proved to be steps of it. |
| cairo-vm-lean, a separate project | What an honest VM does | A cross-check. Its successful runs are proved to be runs of `Casm.Step`. |

The repository of cairo-vm-lean is not public, so you cannot inspect it or repeat this cross-check. No result
of `hc certify` depends on it.

> **Example.** A cell holds the plain number `21`, and other data sits at
> address 21. cairo-vm-lean refuses to read through that cell, because a number
> is not an address. The proof system sees only field elements, where the number
> 21 and the address 21 are the same, so the read is a valid step. A proof about
> honest runs alone would miss it.

Neither model is wrong: they answer different questions. The published relation
does not cover builtins or the newer Blake2s and QM31 instructions. For those we
rely on our own clauses and on named assumptions. No claim here covers a deployed
verifier. See [the machine models](spec/23-machine-models.md) for the exact
theorems and limits.
