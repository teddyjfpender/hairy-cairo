import MeteredPaymentEntryFacts
import MeteredPaymentReply

/-! Original ERC20Upgradeable 4.0.1, as pinned by conformance/host/erc20-cells.json.
Read the compiled instructions for any successful owner or supply execution.
Neither a private stack nor the response words are input to this reader. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open MeteredTrace MeteredPrice MeteredPayment MeteredPayment.Progress MeteredPayment.Entries

namespace MeteredOZ
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

inductive View where
  | owner | supply | alias
  deriving DecidableEq, Repr

def views := [View.owner,.supply,.alias]

def ownerKey := 1239149872729906871793169171313897310809028090219849129902089947133222824240
def supplyKey := 482148859801725464274198147480840119334382080162606228723774290742111978842

def View.entry : View → Entry
  | .owner => ⟨.external,907111799109225873672206001743429201758838553092777504370151546632448000192,115,[.rc]⟩
  | .supply => ⟨.external,603278275252936218847294002513349627170936020082667936993356353388973422646,582,[.rc]⟩
  | .alias => ⟨.external,227334030968744315992796982100494617316223563777432855541120004521101595501,2463,[.rc]⟩

theorem port (v : View) : v.entry.ports = [.rc] := by cases v <;> rfl

def addressFacts : List Fact :=
  [.scale 17 15 limb,.sum 14 17 16,.load 15 0 1,.load 16 0 2,
   .plus 18 16 bias,.load 18 0 3]

def ownerSpan : List Fact :=
  [.load 14 21 0,.copy 26 21,.plus 27 21 1,.plus 24 2 7]

def ownerGoal : Flow.Goal :=
  ⟨28,addressFacts ++ (ownerSpan ++ storageAt 2 false 0 12 11 13 14 ownerKey),[],[]⟩

def supplyFacts : List Fact :=
  [.plus 10 0 1,.copy 12 2,.load 19 10 0,.load 26 10 1,
   .plus 47 12 14,.copy 54 47]

def supplySpan : List Fact :=
  [.copy 49 19,.copy 50 26,.load 49 51 0,.load 50 51 1,.copy 56 51,.plus 57 51 2]

def upperKey : List Fact :=
  [.lit 24 (ascii "StorageRead"),.load 24 12 7,.plus 23 13 1,.load 23 12 10,
   .lit 25 0,.load 25 12 12,.load 26 12 13]

def supplyGoal : Flow.Goal :=
  ⟨58,supplyFacts ++ (supplySpan ++ (storageAt 12 false 0 17 13 18 19 supplyKey ++ upperKey)),[],[]⟩

def View.goal : View → Flow.Goal
  | .owner => ownerGoal
  | _ => supplyGoal

def recognizes (cls : Class) (v : View) :=
  decide (v.entry ∈ cls.entries) && checked cls v.entry v.goal

theorem enforced {q : Request} {r : Receipt} {w : Witness} {m : Store} {v : View}
    (ok : recognizes q.cls v) (c : Certified q v.entry r w m)
    (success : r.outcome.panic = false) : v.goal.Valid m w.fixture.final.ap :=
  path c (port v) (Bool.and_eq_true_iff.mp ok).2 success

#print axioms enforced
end MeteredOZ
