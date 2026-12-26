import HairyCairoChecker.SourceSierra.Transfer.Code

/-!
# One recorded Sierra run for every u128 triple

The contexts supply a cell for the append. No precondition on CASM placement
or on a prover's choice of address enters these existence proofs. The proof
about every recorded run will separately use the source validator.
-/

namespace HairyCairoChecker.V1.SourceSierra.Transfer

open HairyCairoSpec
open HairyCairoSpec.Refine (Returns Env)

/-- Every possible input of one u128 argument. -/
abbrev Word := Fin (2^128)

/-- A u128 value occupies one felt. -/
def cell (n : Word) : Felt := Felt.ofNat' n.val

/-- A u128 fits in the field. -/
theorem value (n : Word) : (cell n).val = n.val := by
  rw [cell, Felt.val_ofNat', Nat.mod_eq_of_lt]
  have := n.isLt
  rw [PRIME_eq]; omega

/-- The four parameters at the entry of the checked program. -/
def arguments (rc : Felt) (payer payee amount : Word) : List Sierra.Value :=
  [[rc], [cell payer], [cell payee], [cell amount]]

/-- One possible address for a one-word allocation. -/
def context (word : Felt) : Sierra.RunContext :=
  ⟨fun x => if x = 100 then some word else none, 0⟩

private theorem builds (word : Felt) :
    Returns code (context word) 36 (Env.ofList [0] [[word]]) [[100,101]] := by
  refine .invoke (b := 0) rfl rfl rfl ⟨rfl, rfl, 100, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) (outs := [[100,101]]) rfl rfl
    ⟨_, _, _, rfl⟩ ⟨⟨rfl, _, _, _, rfl, rfl⟩, fun _ a e v same => ?_⟩ rfl rfl ?_
  · cases same; rfl
  refine .invoke (b := 0) rfl rfl trivial ⟨rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl trivial ⟨rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  exact .ret rfl rfl

private theorem insufficient : Returns code (context debit) 32 [] [[100,101]] := by
  refine .invoke (b := 0) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  exact .call rfl rfl (builds debit) rfl (.ret rfl rfl)

private theorem full : Returns code (context credit) 28 [] [[100,101]] := by
  refine .invoke (b := 0) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  exact .call rfl rfl (builds credit) rfl (.ret rfl rfl)

private theorem fits (x : Word) : (cell x).val < 2^128 := (value x).symm ▸ x.isLt

/-- The debit check is first, even if the credit would fail too. -/
theorem debit_run (rc : Felt) (x y z : Word) (short : x.val < z.val) :
    Returns code (context debit) 0 (Env.ofList [0,1,2,3] (arguments rc x y z))
      [[rc+1], [1,100,101]] := by
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  let u : Word := ⟨x.val + 2^128 - z.val, by omega⟩
  refine .invoke (b := 1) rfl rfl ⟨_, _, _, rfl, fits x, fits z⟩
    ⟨_, _, _, cell u, rfl, rfl, .inr ⟨rfl, ?_, ?_⟩⟩ rfl rfl ?_
  · rwa [value,value]
  · rw [value,value,value]
  refine .invoke (b := 0) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, ⟨_, rfl⟩, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, ⟨_, rfl⟩, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, ⟨_, rfl⟩, rfl⟩ rfl rfl ?_
  refine .call rfl rfl insufficient rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  exact .ret rfl rfl

private theorem funded {rc : Felt} {x y z : Word} {H : Sierra.RunContext}
    {vs : List Sierra.Value} (ok : z.val ≤ x.val)
    (next : Returns code H 3 [(6,[Felt.ofNat' (x.val - z.val)]), (5,[rc+1]),
      (3,[cell z]), (2,[cell y])] vs) :
    Returns code H 0 (Env.ofList [0,1,2,3] (arguments rc x y z)) vs := by
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  let u : Word := ⟨x.val - z.val, by omega⟩
  refine .invoke (b := 0) rfl rfl ⟨_, _, _, rfl, fits x, fits z⟩
    ⟨_, _, _, cell u, rfl, rfl, .inl ⟨rfl, ?_, ?_⟩⟩ rfl rfl ?_
  · rwa [value,value]
  · rw [value,value,value]
  exact .invoke (b := 0) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl next

/-- The addition overflows after a funded debit. -/
theorem credit_run (rc : Felt) (x y z : Word) (ok : z.val ≤ x.val)
    (overflow : 2^128 ≤ y.val + z.val) :
    Returns code (context credit) 0 (Env.ofList [0,1,2,3] (arguments rc x y z))
      [[rc+1+1], [1,100,101]] := by
  refine funded ok ?_
  let u : Word := ⟨y.val + z.val - 2^128, by omega⟩
  refine .invoke (b := 1) rfl rfl ⟨_, _, _, rfl, fits y, fits z⟩
    ⟨_, _, _, cell u, rfl, rfl, .inr ⟨rfl, ?_, ?_⟩⟩ rfl rfl ?_
  · rwa [value,value]
  · rw [value,value,value]
  refine .invoke (b := 0) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, ⟨_, rfl⟩, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, ⟨_, rfl⟩, rfl⟩ rfl rfl ?_
  refine .call rfl rfl full rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  exact .ret rfl rfl

/-- On success the two returned cells give the new balances. -/
theorem paid_run (rc : Felt) (x y z : Word) (ok : z.val ≤ x.val)
    (room : y.val + z.val < 2^128) :
    Returns code (context 0) 0 (Env.ofList [0,1,2,3] (arguments rc x y z))
      [[rc+1+1], [0,Felt.ofNat' (x.val - z.val), Felt.ofNat' (y.val + z.val)]] := by
  refine funded ok ?_
  let u : Word := ⟨y.val + z.val, room⟩
  refine .invoke (b := 0) rfl rfl ⟨_, _, _, rfl, fits y, fits z⟩
    ⟨_, _, _, cell u, rfl, rfl, .inl ⟨rfl, ?_, ?_⟩⟩ rfl rfl ?_
  · rwa [value,value]
  · rw [value,value,value]
  refine .invoke (b := 0) rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl trivial ⟨rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl trivial ⟨rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  refine .invoke (b := 0) rfl rfl ⟨_, rfl⟩ ⟨rfl, _, rfl, rfl⟩ rfl rfl ?_
  exact .ret rfl rfl

end HairyCairoChecker.V1.SourceSierra.Transfer
