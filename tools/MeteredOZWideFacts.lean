import MeteredOZWideRanges

/-! Only these program-specific range and nonzero conclusions are
available to the generic affine instruction checker. -/
open CairoVM
open MeteredPayment (B)

namespace MeteredOZ.Wide

def grantTags (u : Branch) : List Tag :=
  match u.gate with
  | .finite last c =>
    let g := grantWords u
    .nz ((if last then g.hi else g.lo).minus (lit (B-1))) :: cutTags c g
  | _ => []

def Branch.tags (u : Branch) :=
  [Tag.small av,.small ah] ++ grantTags u ++
    (if u.gate.denied then [] else cutTags u.debit (Wide.debit u)) ++
    (if u.debit.denied then [] else riseTags u.credit (Wide.credit u))

variable {x : Data} {u : Branch}

private theorem grants (h : Fits u x) : Facts x (grantTags u) := by
  unfold grantTags
  split
  · rename_i last c eq
    have read := grant_eval h (by rw [eq]; simp [Gate.directCall])
    obtain ⟨cap,other,sub⟩ := finite_spec h eq
    have normal := cut_ok h.amount h.grant read
    rw [sub] at normal
    rw [Facts,List.forall_mem_cons]
    refine ⟨?_,normal⟩
    simp only [Tag.holds,Form.run_minus,lit,Form.run_const]
    split
    · rename_i high
      rw [read.2]
      exact nonzero h.grant.2 (by decide) (other high)
    · rename_i low
      rw [read.1]
      exact nonzero h.grant.1 (by decide) (fun h => low (cap.mp h))
  · simp [Facts]

private theorem append {a b : List Tag} (l : Facts x a) (r : Facts x b) : Facts x (a ++ b) := by
  intro d hd
  exact (List.mem_append.mp hd).elim (l d) (r d)

theorem facts (h : Fits u x) : Facts x u.tags := by
  refine append (append (append ?_ (grants h)) ?_) ?_
  · have lo := (Nat.mod_le x.amount.lo feltModulus).trans_lt h.amount.1
    have hi := (Nat.mod_le x.amount.hi feltModulus).trans_lt h.amount.2
    rw [Facts,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨by rw [Tag.holds,show av.eval x.env = _ from (spend_eval x).1]; exact lo,
      by rw [Tag.holds,show ah.eval x.env = _ from (spend_eval x).2]; exact hi, by simp⟩
  · split
    · simp [Facts]
    · rename_i used
      rw [← h.debit used]
      exact cut_ok h.amount h.payer (debit_eval h used)
  · split
    · simp [Facts]
    · rename_i used
      rw [← h.credit used]
      exact rise_ok h.amount h.recipient (credit_eval h used)

#print axioms facts
end MeteredOZ.Wide
