import HairyCairoChecker.Contract.ByteReceipt

/-!
# State changes of a checked metadata call

A successful call has no failed syscall. Its journal of domain-zero writes and
events therefore reconstructs the entire committed world, including overwritten
cells. This lets us reason about both getters after a constructor without
assuming that distinct source fields have distinct addresses.
-/

namespace HairyCairoChecker.V1.Contract.ByteReceipt

open HairyCairoSpec HairyCairoSpec.EndToEnd
open HairyCairoSpec.Starknet (Frame World Net host commit fault step act decode text)
open HairyCairoSpec.Contract.Bytes (Cell field store metadata_iff survives Returns)
open HairyCairoSpec.Contract.Metadata (Args Layout contents writeRequests readRequests requests)
open HairyCairoChecker.Improve (requestOf wordsOf codeOf exchangesBy)

variable {cap : Nat}

private def supported : Calls.Request → Prop
  | .read .. | .write .. | .emit .. => True
  | _ => False

private def applyOne (a : HairyCairoSpec.Starknet.Hash) (w : World) : Calls.Request → World
  | .write k v => w.write a (Felt.ofNat' k) (Felt.ofNat' v)
  | .emit ks ds => w.publish a (.event (ks.map Felt.ofNat') (ds.map Felt.ofNat'))
  | _ => w

private theorem words_inverse (xs : List Felt) : (wordsOf xs).map Felt.ofNat' = xs := by
  simp [wordsOf, List.map_map, Function.comp_def, Felt.ofNat'_val]

private theorem permitted (n : Net) (i : Frame cap) (w : World) (q : Request)
    (ok : supported (requestOf q.selector q.args)) :
    ∃ op, decode q = some op ∧ ∀ g, ∃ data, act n i w g op =
      .answer ⟨g, .done data⟩ (applyOne i.address w (requestOf q.selector q.args)) := by
  have codes : codeOf "StorageRead" = text "StorageRead" ∧ codeOf "StorageWrite" = text "StorageWrite" ∧
      codeOf "EmitEvent" = text "EmitEvent" := by decide +kernel
  have neq : (text "StorageWrite" = text "StorageRead") = False ∧
      (text "EmitEvent" = text "StorageRead") = False ∧
      (text "EmitEvent" = text "StorageWrite") = False := by decide +kernel
  simp only [requestOf, codes] at ok ⊢
  split at ok
  · cases ok
  · rename_i no
    rw [ite_eq_right no]
    split at ok
    · rename_i isRead
      rw [ite_eq_left isRead]
      split at ok
      · rename_i d k args
        split at ok
        · rename_i zero
          subst d
          simp [decode, isRead, args, act, applyOne]
        · cases ok
      · cases ok
    · rename_i noRead
      rw [ite_eq_right noRead]
      split at ok
      · rename_i isWrite
        rw [ite_eq_left isWrite]
        split at ok
        · rename_i d k v args
          split at ok
          · rename_i zero
            subst d
            simp [decode, isWrite, args, neq, act, applyOne, Felt.ofNat'_val]
          · cases ok
        · cases ok
      · rename_i noWrite
        rw [ite_eq_right noWrite]
        split at ok
        · rename_i isEmit
          rw [ite_eq_left isEmit]
          split at ok
          · rename_i keys data args
            simp [decode, isEmit, args, neq, act, applyOne, words_inverse]
          · cases ok
        · cases ok

private theorem one {n : Net} {i : Frame cap} {q : Request} {w : World}
    (ok : supported (requestOf q.selector q.args))
    {result : List (List Felt)} (done : ((host cap n).serve i w q).1.answer = .done result) :
    ((host cap n).serve i w q).2 = applyOne i.address w (requestOf q.selector q.args) := by
  obtain ⟨op, found, action⟩ := permitted n i w q ok
  obtain ⟨_, exactAct⟩ := action (q.gas - op.price)
  by_cases live : w.stop.isSome
  · simp [host, step, live] at done
  by_cases inflated : i.gas.val < q.gas
  · simp [host, step, live, found, inflated, Starknet.quit] at done
  by_cases short : q.gas < op.price
  · simp [host, step, live, found, inflated, short, Starknet.fail] at done
  simp [host, step, live, found, inflated, short, exactAct]

private def Success (xs : List Calls.Exchange) : Prop :=
  ∀ x ∈ xs, ∃ data, x.answer = .done data

private theorem returned {b : Calls.Behaviour} {xs : List Calls.Exchange} {data : List Calls.Word}
    (run : Calls.Runs b xs (.returned data)) : Success xs := by
  generalize eq : Calls.Ending.returned data = e at run
  induction run with
  | stop => simp [Success]
  | done _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, rfl⟩
    · exact ih eq x mem
  | enough _ ih => exact ih eq
  | failed | short => cases eq

private theorem replay_effect {n : Net} {i : Frame cap} {w v : World} {t : Trace Request EndToEnd.Reply}
    {xs : List Calls.Exchange} (ran : replay n i w t = some v)
    (read : exchangesBy answerIn t = some xs) (good : Success xs)
    (allowed : ∀ x ∈ xs.map Calls.Exchange.request, supported x) :
    v = (xs.map Calls.Exchange.request).foldl (applyOne i.address) w := by
  induction t generalizing w xs with
  | nil =>
    cases read
    rw [replay] at ran
    split at ran <;> cases ran
    rfl
  | cons e t ih =>
    rcases e with ⟨q, r⟩
    rw [replay] at ran
    split at ran
    · cases ran
    · dsimp only at ran
      split at ran
      · next reply =>
        subst r
        rw [exchangesBy] at read
        dsimp only at read
        split at read
        · rename_i response rest responseEq restEq
          cases read
          simp only [List.map_cons, List.foldl_cons] at allowed ⊢
          obtain ⟨_, ok⟩ := good _ List.mem_cons_self
          change response = _ at ok
          subst response
          have done : ∃ data, ((host cap n).serve i w q).1.answer = .done data := by
            unfold answerIn at responseEq
            split at responseEq
            · exact ⟨_, ‹_›⟩
            · cases responseEq
            · cases responseEq
          rw [← one (allowed _ List.mem_cons_self) done.choose_spec]
          exact ih ran restEq (fun x mem => good x (List.mem_cons_of_mem _ mem))
            (fun x mem => allowed x (List.mem_cons_of_mem _ mem))
        · cases read
      · cases ran


private theorem returned_effect {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {data : List Felt} {c : Calls.Call}
    (ok : check p n i w t ⟨.returned data, gas⟩ = some post)
    (read : readCall i.calldata.val t (.returned data) = some c)
    (allowed : ∀ x ∈ c.exchanges.map Calls.Exchange.request, supported x) :
    post = (c.exchanges.map Calls.Exchange.request).foldl (applyOne i.address) w := by
  obtain ⟨b, _, _, ⟨c', read', _, follows⟩, fine, _, _, _⟩ := check_sound ok
  cases read.symm.trans read'
  have paid : replay n i w t = some post := by
    unfold check at ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
      · split at ok
        · cases ok
        · obtain ⟨u, play, eq⟩ := Option.bind_eq_some_iff.mp ok
          have active := (replay_sound play (Follows b)).1
          cases eq
          simpa [commit, active, fine] using play
  unfold readCall at read
  simp only [Improve.endedAs] at read
  cases eq : exchangesIn t with
  | none => rw [eq] at read; cases read
  | some xs =>
    rw [eq] at read
    cases read
    exact replay_effect paid eq (returned follows) allowed

/-- Reading a metadata field keeps the entire world intact. -/
theorem getter_unchanged {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {data : List Felt}
    (kind : i.kind = .external)
    (ok : check p n i w t ⟨.returned data, gas⟩ = some post) : post = w := by
  obtain ⟨_, c, base, v, _, read, _, _, _, _, reqs⟩ := checked_getter kind ok
  rw [returned_effect ok read (by
    rw [reqs]
    intro x mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    trivial), reqs]
  clear reqs
  generalize field p.layout.pages base v = fields
  induction fields with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem applyWrites (w : World) (a : HairyCairoSpec.Starknet.Hash) (t : List Cell) :
    (writeRequests t).foldl (applyOne a) w = store w a t := by
  induction t generalizing w with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨k, v⟩
    simp only [writeRequests, List.map_cons, List.foldl_cons, applyOne, Felt.ofNat'_val] at *
    exact ih _

private theorem stores_event (w : World) (a : HairyCairoSpec.Starknet.Hash)
    (notice : HairyCairoSpec.Starknet.Notice) (t : List Cell) :
    store (w.publish a notice) a t = (store w a t).publish a notice := by
  induction t generalizing w with
  | nil => rfl
  | cons x t ih => exact ih (w.write a x.1 x.2)

/-- First the ownership fields, then both metadata fields, then the two u256 credits. -/
def deployment (f : Layout) (p : Args) (supply balance : Nat) : List Cell :=
  let credit := fun (k amount : Nat) =>
    [(Felt.ofNat' k, Felt.ofNat' (Calls.low amount)), (Felt.ofNat' (k + 1), Felt.ofNat' (Calls.high amount))]
  [(f.pendingOwner, 0), (f.owner, p.owner)] ++ contents f p ++
    (credit f.supply.val (supply + p.amount) ++
     credit (Calls.Erc20.balanceCell f.maps p.recipient.val) (balance + p.amount))

/-- A successful constructor commits exactly these writes and appends the ownership and mint events. -/
def deployed (w : World) (a : HairyCairoSpec.Starknet.Hash)
    (f : Layout) (p : Args) (previous supply balance : Nat) : World :=
  let withOwner := (store w a (deployment f p supply balance)).publish a
    (.event [f.changed, Felt.ofNat' previous, p.owner] [])
  withOwner.publish a (.event [Felt.ofNat' Calls.Erc20.transferName, 0, p.recipient] [p.lo, p.hi])
private theorem applyDeployment (w : World) (a : HairyCairoSpec.Starknet.Hash)
    (f : Layout) (p : Args) (previous supply balance : Nat) :
    (requests f p previous supply balance).foldl (applyOne a) w =
      deployed w a f p previous supply balance := by
  simp only [requests, HairyCairoSpec.Contract.Metadata.creditRequests, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, applyOne, applyWrites, Felt.ofNat'_val,
    stores_event, deployed, deployment, HairyCairoSpec.Contract.Bytes.store_append]
  rfl

private theorem deployment_details {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {data : List Felt}
    (kind : i.kind = .constructor)
    (ok : check p n i w t ⟨.returned data, gas⟩ = some post) :
    ∃ (args : Args) (previous supply balance : Nat),
      args.Valid ∧ i.calldata.val = args.encode ∧
      args.name.size < 2 ^ 32 ∧ args.symbol.size < 2 ^ 32 ∧
      post = deployed w i.address p.layout args previous supply balance := by
  obtain ⟨_, _, c, args, previous, supply, balance, read, valid, encoded, sizeN, sizeS, _, _, _, _, _, actual⟩ :=
    bounded_constructor kind ok
  have allowed : ∀ x ∈ c.exchanges.map Calls.Exchange.request, supported x := by
    rw [actual]
    intro x mem
    simp only [requests, HairyCairoSpec.Contract.Metadata.creditRequests, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at mem
    rcases mem with ((((rfl | rfl | rfl | rfl) | writes) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl)) | rfl <;>
      try trivial
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp writes
    trivial
  exact ⟨args, previous, supply, balance, valid, encoded, sizeN, sizeS, by
    rw [returned_effect ok read allowed, actual, applyDeployment]⟩

/-- Application of the journal to the actual world of a checked constructor.
All later writes are included, even if they hit a metadata cell. -/
theorem constructor_committed {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {data : List Felt}
    (kind : i.kind = .constructor)
    (ok : check p n i w t ⟨.returned data, gas⟩ = some post) :
    ∃ (args : Args) (previous supply balance : Nat),
      args.Valid ∧ i.calldata.val = args.encode ∧
      post = deployed w i.address p.layout args previous supply balance := by
  obtain ⟨args, previous, supply, balance, valid, encoded, _, _, committed⟩ :=
    deployment_details kind ok
  exact ⟨args, previous, supply, balance, valid, encoded, committed⟩

/-- Exact criterion for recovering both fields after the deployment.
This includes aliases with the total supply or recipient balance. -/
theorem readback_iff (w : World) (a : HairyCairoSpec.Starknet.Hash) (f : Layout)
    (p : Args) (previous supply balance : Nat) (valid : p.Valid)
    (name : p.name.size < 2 ^ 32) (symbol : p.symbol.size < 2 ^ 32) :
    let post := deployed w a f p previous supply balance
    survives (contents f p) (deployment f p supply balance) = true ↔
      Returns post a f.pages f.name p.name.encode ∧ Returns post a f.pages f.symbol p.symbol.encode := by
  unfold deployment
  exact metadata_iff w a f.pages f.name f.symbol valid.1 valid.2.1 name symbol
    [(f.pendingOwner, 0), (f.owner, p.owner)] _

private theorem getter_returns {p : Profile} {n : Net} {i : Frame cap} {w post : World}
    {t : Trace Request EndToEnd.Reply} {gas : Nat} {data : List Felt} {base : Felt}
    (kind : i.kind = .external)
    (called : (i.selector = p.name ∧ base = p.layout.name) ∨ (i.selector = p.symbol ∧ base = p.layout.symbol))
    (ok : check p n i w t ⟨.returned data, gas⟩ = some post) :
    Returns w i.address p.layout.pages base data := by
  have separate : p.name ≠ p.symbol := by
    obtain ⟨_, _, selected, _⟩ := check_sound ok
    unfold select at selected
    split at selected
    · cases selected
    · next good => exact fun eq => good (.inr eq)
  obtain ⟨_, _, key, value, chosen, _, valid, small, held, output, _⟩ := checked_getter kind ok
  have eq : key = base := by
    rcases chosen with ⟨s, k⟩ | ⟨s, k⟩ <;> rcases called with ⟨r, b⟩ | ⟨r, b⟩
    · exact k.trans b.symm
    · exact (separate (s.symm.trans r)).elim
    · exact (separate (r.symm.trans s)).elim
    · exact k.trans b.symm
  subst key
  exact ⟨value, HairyCairoSpec.Contract.Bytes.read_complete valid small held, output⟩

private theorem returns_unique {w : World} {a : HairyCairoSpec.Starknet.Hash}
    {lane : HairyCairoSpec.Contract.Bytes.Lane} {base : Felt} {xs ys : List Felt}
    (left : Returns w a lane base xs) : Returns w a lane base ys ↔ xs = ys := by
  refine ⟨?_, fun eq => eq ▸ left⟩
  rintro ⟨v, read, rfl⟩
  obtain ⟨u, other, rfl⟩ := left
  cases (Prod.mk.inj (other.symm.trans read)).2
  rfl

/-- Three linked, successful receipts. Both getters preserve the entire
deployed world. Their *actual returned data* agree with both constructor
arguments exactly when the last writes preserve the metadata footprint.
There is no distinct-address or initial-storage assumption. -/
theorem checked_readback_iff {p : Profile} {n : Net} {ctor name symbol : Frame cap}
    {initial installed after final : World}
    {tc tn ts : Trace Request EndToEnd.Reply} {gc gn gs : Nat} {dc dn ds : List Felt}
    (kind : ctor.kind = .constructor)
    (nameCall : name.kind = .external ∧ name.selector = p.name ∧ name.address = ctor.address)
    (symbolCall : symbol.kind = .external ∧ symbol.selector = p.symbol ∧ symbol.address = ctor.address)
    (created : check p n ctor initial tc ⟨.returned dc, gc⟩ = some installed)
    (first : check p n name installed tn ⟨.returned dn, gn⟩ = some after)
    (second : check p n symbol after ts ⟨.returned ds, gs⟩ = some final) :
    after = installed ∧ final = installed ∧
      ∃ (args : Args) (previous supply balance : Nat),
        args.Valid ∧ ctor.calldata.val = args.encode ∧
        installed = deployed initial ctor.address p.layout args previous supply balance ∧
        (survives (contents p.layout args) (deployment p.layout args supply balance) = true ↔
         dn = args.name.encode ∧ ds = args.symbol.encode) := by
  obtain ⟨args, previous, supply, balance, valid, encoded, sizeN, sizeS, committed⟩ :=
    deployment_details kind created
  have kept := getter_unchanged nameCall.1 first
  subst after
  have left := getter_returns nameCall.1 (.inl ⟨nameCall.2.1, rfl⟩) first
  have right := getter_returns symbolCall.1 (.inr ⟨symbolCall.2.1, rfl⟩) second
  rw [nameCall.2.2] at left
  rw [symbolCall.2.2] at right
  refine ⟨rfl, getter_unchanged symbolCall.1 second, args, previous, supply, balance, valid, encoded, committed, ?_⟩
  have criterion := readback_iff initial ctor.address p.layout args previous supply balance valid sizeN sizeS
  dsimp only at criterion
  rwa [← committed, returns_unique left, returns_unique right] at criterion

end HairyCairoChecker.V1.Contract.ByteReceipt
