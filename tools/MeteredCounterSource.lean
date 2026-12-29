import HairyCairoSpec.Contract.Entry
import HairyCairoSpec.Contract.Reader
import HairyCairoChecker.SierraCasm.Keccak

/-!
# The four counter actions, checked against the original source

The concrete syntax below is a proof target. `accepts` only succeeds if the
contract reader produces this exact target, including the tail of the callback
which cannot run in the empty registry. No general expression equality, hash of
the action tree, or hand-written translation of Cairo source is trusted.
-/

namespace MeteredCounter.Source

open HairyCairoSpec HairyCairoSpec.Cairo HairyCairoSpec.Contract

def unsigned : IntTy := ⟨false, .w128⟩

def countKey : Felt := 223925651276572801467025322450506123433664924558092583619131301620304795732
def targetKey : Felt := 376313616497945473624065492941162130666019289552693032300931764466904068779
def increased : Felt := 373502242078911797297509776863854163679541038429883461174855360031674187824
def callback : Felt := 111544887057963339087585932406486273909854462006621624506100316242821434072

def storageRead : Sierra.SystemCall := ⟨"StorageRead", [1,1], [1]⟩
def storageWrite : Sierra.SystemCall := ⟨"StorageWrite", [1,1,1], []⟩
def emitEvent : Sierra.SystemCall := ⟨"EmitEvent", [2,2], []⟩
def callContract : Sierra.SystemCall := ⟨"CallContract", [1,1,2], [2]⟩

private def first : Felt := 485748461484230571791265682659113160264223489397539653310998840191492913
private def second : Felt := 485748461484230571791265682659113160264223489397539653310998840191492914
private def extra : Felt := 7733229381460288120802334208475838166080759535023995805565484692595
private def badCount : Felt := 476442828812030857794232422692155113556837216824
private def badAddress : Felt := 1749165063169615148890104124711417950509560691
private def badReply : Felt := 7891998437966260601762371672023996916393715052535837300

def slot (n : Nat) : Place := ⟨n, []⟩
def unitExpr : Expr := .lit (.tup [])
def wrap : Expr := .struct [(0, .place (slot 1))]

def createAction : Act :=
  .take (.int unsigned) first <| .take .address second <| .over extra <|
  .letE (.place (slot 0)) <|
  .ask storageWrite [[.word 0], [.word countKey], [.at (slot 2) (.int unsigned)]] none <|
  .letE unitExpr <| .letE wrap <|
  .ask storageWrite [[.word 0], [.word targetKey], [.at ⟨4,[0]⟩ .address]] none <|
  .letE unitExpr <| .letE unitExpr (.ret [])

def readAction : Act :=
  .over extra <| .ask storageRead [[.word 0], [.word countKey]] none <|
  .take (.int unsigned) badCount <| .letE (.place (slot 0)) <|
  .ret [.at (slot 1) (.int unsigned)]

def changeAction (op : Ar) (v : Nat) (topic : Felt) : Act :=
  .ask storageRead [[.word 0], [.word countKey]] none <|
  .take (.int unsigned) badCount <| .letE (.place (slot v)) <|
  .letE (.prim (.ar op unsigned) [.place (slot (v+1)), .place (slot 0)]) <|
  .ask storageWrite [[.word 0], [.word countKey], [.at (slot (v+2)) (.int unsigned)]] none <|
  .letE unitExpr <| .letE (.place (slot 0)) <|
  .ask emitEvent [[.word topic], [.at (slot (v+4)) (.int unsigned)]] none <|
  .letE unitExpr <| .letE unitExpr (.ret [])

def incAction : Act :=
  .take (.int unsigned) first <| .over extra (changeAction .add 1 increased)

def decAction : Act :=
  .take (.int unsigned) first <| .over extra <|
  .ask storageRead [[.word 0], [.word targetKey]] none <|
  .take .address badAddress <| .letE wrap <| .letE (.place (slot 2)) <|
  .ask callContract [[.at ⟨3,[0]⟩ .address], [.word callback], []] none <|
  .take .bool badReply <| .letE (.place (slot 4)) <| .letE (.place (slot 5)) <|
  .test (slot 6)
    (changeAction .sub 7 364451368385661037075321874576483508309644891427381190745986300576661518140)
    (.letE unitExpr (.ret []))

def createEntry : Contract.Elab.Entry :=
  ⟨"constructor", true, 1159040026212278395030414237414753050475174923702621880048416706425641521556, .ok createAction⟩
def readEntry : Contract.Elab.Entry :=
  ⟨"get_counter", false, 1454131624882653923801074100246919813598937444531062224904860922716369684170, .ok readAction⟩
def incEntry : Contract.Elab.Entry :=
  ⟨"increase_counter", false, 1028261819384194161047102501488837600688088977484230110208021485489964681064, .ok incAction⟩
def decEntry : Contract.Elab.Entry :=
  ⟨"decrease_counter", false, 868649840632845957108320363961619866010040237027963019701094646503132577433, .ok decAction⟩

def counter : Contract.Elab.Contract :=
  ⟨"counter_contract", [], [createEntry, readEntry, incEntry, decEntry], []⟩

-- A partial equality check. Refusal, insufficient fuel or any unsupported
-- expression yields no proof. Proofs are erased from the executable test.
private abbrev Check (p : Prop) := Option (PLift p)

private def same {α : Type} [DecidableEq α] (x y : α) : Check (x = y) :=
  if h : x = y then some ⟨h⟩ else none

private def expression : (x y : Expr) → Check (x = y)
  | .lit (.tup []), .lit (.tup []) => some ⟨rfl⟩
  | .place p, .place q =>
    (same p q).bind fun ⟨h⟩ =>
    some ⟨by rw [h]⟩
  | .struct [(0, .place p)], .struct [(0, .place q)] =>
    (same p q).bind fun ⟨h⟩ =>
    some ⟨by rw [h]⟩
  | .prim (.ar op t) [.place a, .place b], .prim (.ar op' t') [.place a', .place b'] =>
    (same (op,t,a,b) (op',t',a',b')).bind fun ⟨h⟩ =>
    some ⟨by simp only [Prod.mk.injEq] at h; rw [h.1,h.2.1,h.2.2.1,h.2.2.2]⟩
  | _, _ => none

deriving instance DecidableEq for Contract.Arg

private def action : Nat → (x y : Act) → Check (x = y)
  | n+1, .take k v a, .take k' v' a' =>
    (same k k').bind fun ⟨hk⟩ =>
    (same v v').bind fun ⟨hv⟩ =>
    (action n a a').bind fun ⟨ha⟩ =>
    some ⟨by rw [hk,hv,ha]⟩
  | n+1, .over v a, .over v' a' =>
    (same v v').bind fun ⟨hv⟩ =>
    (action n a a').bind fun ⟨ha⟩ =>
    some ⟨by rw [hv,ha]⟩
  | n+1, .letE e a, .letE e' a' =>
    (expression e e').bind fun ⟨he⟩ =>
    (action n a a').bind fun ⟨ha⟩ =>
    some ⟨by rw [he,ha]⟩
  | n+1, .ask op args none a, .ask op' args' none a' =>
    (same op op').bind fun ⟨ho⟩ =>
    (same args args').bind fun ⟨hg⟩ =>
    (action n a a').bind fun ⟨ha⟩ =>
    some ⟨by rw [ho,hg,ha]⟩
  | n+1, .test p a b, .test p' a' b' =>
    (same p p').bind fun ⟨hp⟩ =>
    (action n a a').bind fun ⟨ha⟩ =>
    (action n b b').bind fun ⟨hb⟩ =>
    some ⟨by rw [hp,ha,hb]⟩
  | _+1, .ret xs, .ret ys =>
    (same xs ys).bind fun ⟨h⟩ =>
    some ⟨by rw [h]⟩
  | _, _, _ => none

private def entry : (x y : Contract.Elab.Entry) → Check (x = y)
  | ⟨n,m,s,.ok a⟩, ⟨n',m',s',.ok a'⟩ =>
    (same n n').bind fun ⟨hn⟩ =>
    (same m m').bind fun ⟨hm⟩ =>
    (same s s').bind fun ⟨hs⟩ =>
    (action 32 a a').bind fun ⟨ha⟩ =>
    some ⟨by rw [hn,hm,hs,ha]⟩
  | _, _ => none

private def recognize : (c : Contract.Elab.Contract) → Check (c = counter)
  | ⟨name, [], [a,b,c,d], []⟩ =>
    (same name "counter_contract").bind fun ⟨hn⟩ =>
    (entry a createEntry).bind fun ⟨ha⟩ =>
    (entry b readEntry).bind fun ⟨hb⟩ =>
    (entry c incEntry).bind fun ⟨hc⟩ =>
    (entry d decEntry).bind fun ⟨hd⟩ =>
    some ⟨by rw [hn,ha,hb,hc,hd]; rfl⟩
  | _ => none

def sourceFiles (src : ByteArray) : List (List String × ByteArray) :=
  [(["cairo_level_tests", "contracts", "new_syntax_test_contract"], src)]

def read (src : ByteArray) := readContract HairyCairoChecker.Keccak.starknet (some "counter_contract") (sourceFiles src)

def accepts (src : ByteArray) : Bool :=
  match read src with
  | .ok c => (recognize c).isSome
  | .error _ => false

theorem accepts_sound {src : ByteArray} (ok : accepts src) : read src = .ok counter := by
  unfold accepts at ok
  cases h : read src with
  | error e => simp [h] at ok
  | ok c =>
    cases k : recognize c with
    | none => simp [h,k] at ok
    | some cert => rw [cert.down]

/-- A reader-independent certificate. The decoded source tokens are the
printing of a tree whose elaboration gives precisely the four proof targets. -/
def SpellsWith (hash : String → Nat) (src : ByteArray) : Prop :=
  let files := sourceFiles src
  ∃ (p : Contract.Elab.Project) (n : Nat),
    (files.map (·.1)).Nodup ∧
    files.length = p.length ∧ (∀ x ∈ files.zip p, x.1.1 = x.2.1 ∧
      ∃ ts, Cairo.tokenize (Contract.letters x.1.2) = .ok ts ∧ x.2.2.toks = some (ts.map Contract.mark)) ∧
    Contract.Elab.contract hash p ((files.map (·.1)).headD []) (some "counter_contract") n = .ok counter

def Spells := SpellsWith HairyCairoChecker.Keccak.starknet

theorem spells {src : ByteArray} (ok : accepts src) : Spells src :=
  readContract_sound (accepts_sound ok)

#print axioms accepts_sound
#print axioms spells

end MeteredCounter.Source
