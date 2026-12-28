import MyToken.Property
import HairyCairoChecker.Contract.OpenZeppelin
import HairyCairoChecker.Improve.OpenZeppelin.Erc20

/-! The property for the CASM of a class, in two ways. The hypotheses are what a program has to find out about your class.
What a run has to satisfy is inside `Answers` and `Keeps`. -/

namespace MyToken

open HairyCairoChecker

section Original

open Improve Improve.OpenZeppelin

/-- **From the pinned class.** `valid` says that `accept` accepts `new`, with the CASM `casm`, as a successor of `old`. `reads` and
`leads` say that the theorem about `transfer` is about this class. `Check.lean` finds out all three for the files of a class. -/
theorem announced_by_original {x : Optimized} {old new : V1.Sierra} {casm : V1.Casm} {cert : V1.Cert} {doors : Doors}
    (valid : x.Valid old new casm cert) (reads : x.join.reads transferCode = true)
    (leads : x.leads cert doors transferSelector transferCode.entry = true) :
    x.Answers casm cert doors transferSelector Announced :=
  (transfer_answers valid reads leads).mono fun _ _ _ runs => transfer_announced runs

end Original

section Source

open HairyCairoSpec V1.Contract V1.Contract.OpenZeppelin

variable {p : V1.Sierra} {costs : V1.Starknet.Class Gas.Costs} {b : V1.Starknet.Class V1.Target.Artifact}
  {P : Cairo.Program} {e : HairyCairoSpec.Contract.Elab.Entry}

/-- **From the Cairo source.** `link` and `accepted` say that `hc-check contract-source` accepts the row of the entry point `e`, and
`text` that its source is the one of `transfer`. Then the row has a `summary`. For a source without a summary, use `link.carry`: it
asks for a proof about the source itself. -/
theorem announced_by_source (link : Link p costs b P e) (accepted : link.gap = none) (text : e.act = .ok transferAct) :
    Keeps p b e.make e.selector Announced :=
  (summarized link accepted text ⟨.transfer, fun _ => transfer_meets⟩).mono fun _ _ _ _ runs => transfer_announced runs

end Source

end MyToken
