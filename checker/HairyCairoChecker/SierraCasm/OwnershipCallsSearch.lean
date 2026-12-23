import HairyCairoChecker.SierraCasm.OwnershipCalls

/-! # A search for the plan of a program

`solve` proposes the `Plan` that `Calls.planOk` checks. It starts every
function with what its signature gives and iterates to a fixed point: a claim is
weakened to what each call site has, and a frame to what each edge into it has.
Nothing here is trusted; a wrong plan is refused.

The search keeps at most two alternatives per offset, told apart by a cell that
is zero in one of them. That is how a compiled function returns either its
result or a panic.
-/

namespace HairyCairoChecker.V1.Calls.Search

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Refine.Ownership
open HairyCairoSpec.Refine.Ownership.Abstract (moves)
open HairyCairoSpec.Refine.Ownership.Calls
open HairyCairoSpec.Trust HairyCairoChecker.V1.Own HairyCairoChecker.V1.Flow

/-- At most two alternatives. With `tag` empty only `zero` is used; otherwise the
cells of `tag` are zero in `zero` and not in `nonzero`. -/
structure State where
  /-- Cells that tell the alternatives apart. -/
  tag : List CellRef := []
  /-- The first alternative. -/
  zero : Option Frame := none
  /-- The second alternative. -/
  nonzero : Option Frame := none
  deriving BEq, Inhabited

/-- One alternative. -/
def plain (f : Frame) : State := ⟨[], some f, none⟩

/-- `ap - fp`, if both alternatives agree on it. -/
def State.up (s : State) : Option Nat := (s.zero.or s.nonzero).bind (·.up)

/-- The alternatives with their tags, as the check wants them. -/
def State.frames (s : State) : List Frame :=
  let mark := fun (b : Bool) (f : Frame) => {f with tags := add (s.tag.map (·, b)) f.tags}
  (s.zero.map (mark true)).toList ++ (s.nonzero.map (mark false)).toList

/-- The tag cells an instruction copies. -/
def copyTag (ins : Instr) (u : Option Nat) (t : List CellRef) : List CellRef :=
  match ins.body with
  | .assertEq a (.deref b) =>
    let a := norm u a; let b := norm u b
    (if t.contains b then [a] else []) ++ if t.contains a then [b] else []
  | _ => []

/-- One instruction, and whether its read was placed. -/
def State.exec (len : Nat) (sites : List AllocSite) (o : Nat) (ins : Instr) (s : State) : State × Bool :=
  let z := s.zero.map (Frame.exec len sites o ins)
  let n := s.nonzero.map (Frame.exec len sites o ins)
  let tag := (add (copyTag ins s.up s.tag) s.tag).filterMap (moveCell (moves ins))
  (if tag.isEmpty && !s.tag.isEmpty then plain {} else ⟨tag, z.map (·.1), n.map (·.1)⟩,
    z.all (·.2) && n.all (·.2))

/-- `[c]` is zero, or is not. -/
def State.assume (c : CellRef) (b : Bool) (s : State) : State :=
  if s.tag.isEmpty then ⟨[], s.zero.bind (·.assume c b), none⟩
  else if s.tag.contains (norm s.up c) then
    ⟨[], (if b then s.zero else s.nonzero).bind (·.assume c b), none⟩
  else ⟨s.tag, s.zero.bind (·.assume c b), s.nonzero.bind (·.assume c b)⟩

/-- The names of a cell: by `fp`, and by `ap` when `ap - fp` is known. -/
def names (u : Option Nat) (c : CellRef) : List CellRef :=
  match c.register, u with
  | .fp, some d => [c, ⟨.ap, c.offset - d⟩]
  | _, _ => [c]

/-- The strongest distance both follow from. -/
def meetDist (a b : Dist) : Dist :=
  let m := fun (w w' e e' : Nat) =>
    let w := Nat.gcd (Nat.gcd w w') (max e e' - min e e')
    if w == 0 then .at e else
      let e := min e e'
      .mul w e
  match a, b with
  | .at d, .at d' => m 0 0 d d'
  | .at d, .mul w e => m 0 w d e
  | .mul w e, .at d => m 0 w d e
  | .mul w e, .mul w' e' => m w w' e e'
  | .gap s, .gap s' => if s == s' then .gap s else .any
  | _, _ => .any

/-- A frame both follow from. -/
def meetFrame (a b : Frame) : Frame := Id.run do
  let up := if a.up == b.up then a.up else none
  let expand := fun (f : Frame) (e : CellRef) => (names f.up e).filter fun c => up.isNone || c.register == .fp
  let mut rest := b.rights
  let mut rights : List Cells := []
  let mut lost : Safes := []
  for t in a.rights do
    let inter := fun (s : Cells) => (t.flatMap fun (c, d) => (expand a c).filterMap fun c' =>
      match s.filter fun (e, d') => (expand b e).contains c' && d'.ptr == d.ptr with
      | [] => none
      | h :: hs => if d.ptr then some (c', (h :: hs).foldl (fun x y => if x == .any then meetDist d y.2 else x) (meetDist d h.2)) else if h.2 == d then some (c', d) else none).eraseDups
    match rest.find? (fun s => (inter s).any (·.2 matches .at _)) with
    | some s => rights := rights ++ [inter s]; rest := rest.erase s
    | none => lost := freed [t] ++ lost
  let sa := (lost ++ a.safe).flatMap fun e => (expand a e.1).map (·, e.2)
  let sb := (freed rest ++ b.safe).flatMap fun e => (expand b e.1).map (·, e.2)
  let mut safe : Safes := []
  for (c, r) in sa do
    unless safe.any (fun e => e.1 == c && Kind.le r e.2) do
    match (sb.filter (·.1 == c)).foldl (init := (none : Option Kind)) (fun acc e => match acc with
        | none => some e.2
        | some x => some (if Kind.le x e.2 then e.2 else x)) with
    | some r' => if Kind.le r r' then safe := (c, r) :: safe else if Kind.le r' r then safe := (c, r') :: safe else if Kind.le .any r && Kind.le .any r' then safe := (c, .any) :: safe
    | none => pure ()
  let ta := a.tags.flatMap fun e => (expand a e.1).map (·, e.2)
  let tb := b.tags.flatMap fun e => (expand b e.1).map (·, e.2)
  return ⟨rights, safe, ta.filter tb.contains, up⟩

/-- `meetFrame`, where a missing alternative is impossible. -/
def meetOpt : Option Frame → Option Frame → Option Frame
  | none, b => b
  | a, none => a
  | some a, some b => some (meetFrame a b)

/-- A state both follow from. -/
def meetState (a b : State) : State :=
  if a.tag.isEmpty && b.tag.isEmpty then ⟨[], meetOpt a.zero b.zero, none⟩ else
  let ua := a.up; let ub := b.up
  let fa := a.tag.flatMap (names ua); let fb := b.tag.flatMap (names ub)
  let common := (fa.filter fb.contains).filter fun c => c.register == .fp || ua.isNone || ua != ub
  if common.isEmpty then ⟨[], meetOpt (meetOpt a.zero a.nonzero) (meetOpt b.zero b.nonzero), none⟩
  else ⟨common, meetOpt a.zero b.zero, meetOpt a.nonzero b.nonzero⟩

/-- What the search knows of a function. -/
structure Info where
  /-- Its wants so far. -/
  wants : Wants
  /-- The result cell that tells a value from a panic. -/
  tag : Option CellRef := none
  /-- The words it returns. -/
  width : Nat := 0
  /-- Its returns so far, if it was seen to return. -/
  post : Option State := none
  /-- Every read was placed so far. -/
  clean : Bool := true
  /-- The offsets of the calls to it. -/
  callers : List Nat := []
  deriving Inhabited

/-- One frame for both alternatives. -/
def State.flat (s : State) : Frame := (meetOpt s.zero s.nonzero).getD {}

/-- Weaken what a function wants to what this call site has. -/
def meetWants (w : Wants) (s : Frame) : Wants := Id.run do
  let at_ := fun c => norm s.up (pull c)
  let mut rest := s.rights
  let mut rights := []
  let mut asked := w.safe
  for t in w.rights do
    let both := fun (r : Cells) => t.filterMap fun (c, d) =>
      match r.filter (fun e => e.1 == at_ c && e.2.ptr) with
      | [] => none
      | h :: hs => some (c, if (h :: hs).any (fun e => d.le none e.2) then d else meetDist d h.2)
    match rest.find? (fun r => (both r).any (·.2 matches .at _)) with
    | some r => rights := rights ++ [both r]; rest := rest.erase r
    | none => asked := asked ++ freed [t]
  let have_ := freed rest ++ s.safe
  let safe := asked.filterMap fun (c, r) =>
    let hs := have_.filter (·.1 == at_ c)
    if hs.any (fun e => r.le e.2) then some (c, r)
    else if hs.any (fun e => Kind.any.le e.2) && Kind.any.le r then some (c, .any)
    else (hs.filter (fun e => e.2.le r)).head?.map fun e => (c, e.2)
  return ⟨rights, safe⟩

/-- The result cells of a frame at a `ret`. -/
def outFrame (w : Nat) (f : Frame) : Frame :=
  let cv := fun (c : CellRef) =>
    ((names f.up c).filter fun c => c.register == .ap && -(w : Int) ≤ c.offset && c.offset < 0).head?
  let rights := f.rights.map fun t =>
    ((t.filter (·.2.ptr)).filterMap fun e => (cv e.1).map (·, e.2)).eraseDups
  let safe := (f.safe.filterMap fun e => (cv e.1).map (·, if e.2 matches .code _ then .any else e.2)).eraseDups
  ⟨rights.filter (·.any (·.2 matches .at _)), safe, [], f.up⟩

/-- The returns of a function in state `s`, told apart by its tag cell. -/
def outState (i : Info) (s : State) : State :=
  let all := s.zero.toList ++ s.nonzero.toList
  let arm := fun b => ((match i.tag with
      | none => all
      | some g =>
        if s.tag.contains (norm s.up g) then (if b then s.zero else s.nonzero).toList
        else all.filter fun f => !f.tags.contains (norm f.up g, !b)).map (outFrame i.width)).foldl
      (fun a f => meetOpt a (some f)) none
  ⟨i.tag.toList, arm true, if i.tag.isSome then arm false else none⟩

/-- Join returns without renaming cells: they are all by `ap`. -/
def meetOut (a b : State) : State :=
  let j := fun (x y : Option Frame) => match x, y with
    | some x, some y =>
      let f := meetFrame {x with up := none} {y with up := none}
      some {f with up := if x.up == y.up then x.up else none}
    | none, y => y
    | x, none => x
  ⟨a.tag, j a.zero b.zero, j a.nonzero b.nonzero⟩

/-- The caller's state after a return. Both alternatives move `ap` by the same
known amount or by an unknown one, so that they name cells alike. -/
def State.back (k : Frame) (back : Nat) (post : State) : State :=
  let same := post.zero.isNone || post.nonzero.isNone ||
    post.zero.bind (·.up) == post.nonzero.bind (·.up)
  let arm := fun (f : Frame) => k.resume back (if same then f else {f with up := none})
  let s : State := ⟨post.tag, post.zero.map arm, post.nonzero.map arm⟩
  {s with tag := post.tag.map (norm s.up)}

/-- The result cell that holds the variant of a two-variant enum. -/
def tagOf (p : Sierra) (f : SFunc) : Option CellRef :=
  let sizes := f.rets.map fun t => (p.typeSize t).getD 0
  let two := fun t => match p.types.lookup t with
    | some d => d.generic == "Enum" && (d.args.filterMap typeArg).length == 2
    | none => false
  match f.rets.findIdx? two with
  | some i => some ⟨.ap, ((sizes.take i).sum : Int) - sizes.sum⟩
  | none => none

/-- What is known of a function before the search. -/
def infoOf (p : Sierra) (f : SFunc) : Info :=
  let s := shapeFrame (shapeOf p f)
  {wants := ⟨s.rights, s.safe⟩, tag := tagOf p f, width := (f.rets.map fun t => (p.typeSize t).getD 0).sum}

/-- The offset a relative jump or call goes to. -/
def goal (o : Nat) (ins : Instr) : Option Nat :=
  match ins.body with
  | .jump (.imm v) _ | .jnz (.imm v) _ | .call (.imm v) _ => target o v
  | _ => none

/-- **Propose a plan** by a worklist from all call targets. The fuel only bounds the search. -/
def solve (len : Nat) (t : Table) (sites : List AllocSite) (entries : List (Nat × Info)) : Plan := Id.run do
  let mut st : Array (Option State) := Array.replicate t.size none
  let mut info : Array (Option Info) := Array.replicate t.size none
  let mut owner := Array.replicate t.size 0
  for (e, i) in entries do info := info.setIfInBounds e (some i)
  for o in List.range t.size do
    if let some (ins, _) := t.at o then
      if isCall ins then
        if let some x := goal o ins then
          if t.start x && (info[x]?).join.isNone then info := info.setIfInBounds x (some {wants := {}})
  let mut work : List Nat := []
  for x in List.range t.size do
    if let some i := (info[x]?).join then
      st := st.setIfInBounds x (some (plain i.wants.frame))
      owner := owner.setIfInBounds x x
      work := x :: work
  let mut fuel := 400 * t.size
  while fuel > 0 do
    fuel := fuel - 1
    let o :: rest := work | break
    work := rest
    let some (ins, _) := t.at o | continue
    let some s := (st[o]?).join | continue
    let me := owner[o]?.getD 0
    let mut outs : List (Nat × State) := []
    match ins.body with
    | .ret =>
      if let some i := (info[me]?).join then
        let q := match i.post with
          | none => outState i s
          | some old => meetOut old (outState i s)
        if i.post != some q then
          info := info.setIfInBounds me (some {i with post := some q})
          work := i.callers ++ work
    | .call (.imm v) _ =>
      let some x := target o v | continue
      let f := s.flat
      let back := o + ins.size
      match (info[x]?).join with
      | none => outs := [(back, plain (f.resume back ⟨[], [], [], some 0⟩))]
      | some i =>
        let mut i := i
        unless i.callers.contains o do i := {i with callers := o :: i.callers}
        let w := meetWants i.wants f
        if w != i.wants then
          i := {i with wants := w}
          st := st.setIfInBounds x (some (match (st[x]?).join with
            | some q => meetState q (plain w.frame)
            | none => plain w.frame))
          work := x :: work
        info := info.setIfInBounds x (some i)
        unless i.clean do
          if let some j := (info[me]?).join then
            if j.clean then
              info := info.setIfInBounds me (some {j with clean := false})
              work := j.callers ++ work
        if let some q := i.post then
          outs := [(back, match f.give i.wants i.clean with
            | some k => State.back k back q
            | none => plain {})]
    | _ =>
      unless dead ins do
        let (s', placed) := s.exec len sites o ins
        unless placed do
          if let some j := (info[me]?).join then
            if j.clean then
              info := info.setIfInBounds me (some {j with clean := false})
              work := j.callers ++ work
        match ins.body with
        | .jnz (.imm v) c =>
          if let some c := moveCell (moves ins) c then
            outs := (o + ins.size, s'.assume c true) :: (target o v).toList.map (·, s'.assume c false)
        | .jump (.imm v) _ => outs := (target o v).toList.map (·, s')
        | _ => outs := [(o + ins.size, s')]
    for (a, s') in outs do
      if t.start a && !(s'.zero.or s'.nonzero).isNone then
        owner := owner.setIfInBounds a me
        match (st[a]?).join with
        | none =>
          st := st.setIfInBounds a (some s')
          work := a :: work
        | some old =>
          let m := meetState old s'
          unless old.frames.all (·.coversAny m.frames) && m.frames.all (·.coversAny old.frames) do
            st := st.setIfInBounds a (some m)
            work := a :: work
  let claim := fun (i : Info) =>
    ({wants := i.wants, posts := (i.post.map State.frames).getD [], split := i.tag, clean := i.clean} : Claim)
  return ⟨st.map fun s => (s.map State.frames).getD [], owner, info.map (·.map claim)⟩

/-- The plan of a program. -/
def planOf (p : Sierra) (c : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (sites : List AllocSite) : Plan :=
  solve c.bytecode.size (table p c cert md envs) sites
    ((p.funcs.zip cert.entries).filterMap fun (f, e) => e.map (·, infoOf p f))

end HairyCairoChecker.V1.Calls.Search
