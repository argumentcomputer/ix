import IxCC.Cfg.Rc.NatCells
import IxCC.Src.Proof.NatMap

/-! # The static refusals of the `Nat` library as propositions

`NatCells.libraryRefusal` read positively (`LibraryOk`). The library `libSet F slow` is the set
of functions of the `Fir` program `F` reached by calls from the slow entries of `slow`; the user
side `userSet F slow` is the set reached from the other exports. Both are closed under calls
(`reachFrom_closed`, given that every function of `F` is numbered below `F.size`, which
`Cfg.Rc.sourceDense` checks), and they are disjoint (`librarySharing`). Every binding of every
library function passes the word, cell and procedure clauses (`WordOk`, `CellOk`, `PrimOk`).

Of the four clauses only the procedure clause (`libraryPrimRefusal`) carries the conclusion that a
library function stops only with `.heap`: every other `Nat` overflow inside the library is a stop
of the function's own blocks, which `Rt.NatCells.libraryStops` makes `.heap`. The word and cell
clauses keep the library from stopping on ordinary operands, and the sharing clause keeps every
function of the program out of the library's lowering. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells

open IxCC.Src (NatMap NatSet)

/-! ## Sets of naturals -/

theorem natSet_insert_contains (s : NatSet) (k x : Nat) :
    (NatSet.insert s k).contains x = true ↔ x = k ∨ s.contains x = true := by
  simp only [NatSet.insert, NatMap.contains, NatMap.get?_insert]
  by_cases h : x = k <;> simp [h]

theorem natSet_ofList_contains (ks : List Nat) (x : Nat) :
    (NatSet.ofList ks).contains x = true ↔ x ∈ ks := by
  have key : ∀ (ks : List Nat) (s : NatSet),
      ((ks.map (·, ())).foldl (fun m (p : Nat × Unit) => NatMap.insert m p.1 p.2) s).contains x =
        true ↔ x ∈ ks ∨ s.contains x = true := by
    intro ks
    induction ks with
    | nil => intro s; simp
    | cons k ks ih =>
      intro s
      simp only [List.map_cons, List.foldl_cons]
      rw [ih]
      have := natSet_insert_contains s k x
      simp only [NatSet.insert] at this
      rw [this]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
  refine (key ks .leaf).trans ?_
  simp [show (NatMap.leaf : NatSet).contains x = false from rfl]

theorem natSet_mem_toList {s : NatSet} {x : Nat} (h : s.contains x = true) :
    x ∈ s.toList.map (·.1) := by
  simp only [NatMap.contains, Option.isSome_iff_exists] at h
  obtain ⟨u, hu⟩ := h
  exact List.mem_map.mpr ⟨(x, u), NatMap.mem_toList hu, rfl⟩

/-! ## The breadth-first search -/

/-- What a fold of the search does from the frontier so far `acc` and the seen set `s` to `r`:
`s` only grows, every newly seen function is in the new frontier `r.1`, and every member of the
new frontier is from `acc` or newly seen. -/
def FoldSpec (acc : List Nat) (s : NatSet) (r : List Nat × NatSet) : Prop :=
  (∀ x, s.contains x = true → r.2.contains x = true) ∧
  (∀ x, r.2.contains x = true → s.contains x = true ∨ x ∈ r.1) ∧
  (∀ x ∈ r.1, x ∈ acc ∨ (r.2.contains x = true ∧ s.contains x = false)) ∧
  (∀ x ∈ acc, x ∈ r.1)

theorem FoldSpec.refl (acc : List Nat) (s : NatSet) : FoldSpec acc s (acc, s) :=
  ⟨fun _ h => h, fun _ h => .inl h, fun _ h => .inl h, fun _ h => h⟩

theorem FoldSpec.trans {acc : List Nat} {s : NatSet} {r r' : List Nat × NatSet}
    (h : FoldSpec acc s r) (h' : FoldSpec r.1 r.2 r') : FoldSpec acc s r' := by
  obtain ⟨a, b, c, e⟩ := h
  obtain ⟨a', b', c', e'⟩ := h'
  refine ⟨fun x hx => a' x (a x hx), fun x hx => ?_, fun x hx => ?_, fun x hx => e' x (e x hx)⟩
  · rcases b' x hx with h1 | h1
    · rcases b x h1 with h2 | h2
      · exact .inl h2
      · exact .inr (e' x h2)
    · exact .inr h1
  · rcases c' x hx with h1 | ⟨h1, h2⟩
    · rcases c x h1 with h3 | ⟨h3, h4⟩
      · exact .inl h3
      · exact .inr ⟨a' x h3, h4⟩
    · refine .inr ⟨h1, ?_⟩
      cases hs : s.contains x
      · rfl
      · rw [a x hs] at h2; cases h2

/-- The inner fold over a function's callees. -/
theorem reach_inner {step : List Nat × NatSet → Nat → List Nat × NatSet}
    (hs : ∀ acc s g, step (acc, s) g =
      if s.contains g = true then (acc, s) else (g :: acc, NatSet.insert s g)) :
    ∀ (gs acc : List Nat) (s : NatSet),
      FoldSpec acc s (gs.foldl step (acc, s)) ∧
        ∀ g ∈ gs, (gs.foldl step (acc, s)).2.contains g = true
  | [], acc, s => ⟨FoldSpec.refl acc s, by simp⟩
  | g :: gs, acc, s => by
    rw [List.foldl_cons, hs]
    by_cases hg : s.contains g = true
    · simp only [hg, ↓reduceIte]
      obtain ⟨h1, h2⟩ := reach_inner hs gs acc s
      refine ⟨h1, fun g' hg' => ?_⟩
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact h1.1 _ hg
      · exact h2 g' hg'
    · simp only [hg]
      obtain ⟨h1, h2⟩ := reach_inner hs gs (g :: acc) (NatSet.insert s g)
      have hins : (NatSet.insert s g).contains g = true :=
        (natSet_insert_contains s g g).mpr (.inl rfl)
      have hstep : FoldSpec acc s (g :: acc, NatSet.insert s g) := by
        refine ⟨fun x hx => (natSet_insert_contains s g x).mpr (.inr hx), fun x hx => ?_,
          fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ hx⟩
        · rcases (natSet_insert_contains s g x).mp hx with rfl | hx
          · exact .inr List.mem_cons_self
          · exact .inl hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inr ⟨hins, by simpa using hg⟩
          · exact .inl hx
      refine ⟨hstep.trans h1, fun g' hg' => ?_⟩
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact h1.1 _ hins
      · exact h2 g' hg'

/-- The outer fold over the frontier: every callee of a frontier function is seen, and a
frontier of no functions changes nothing. -/
theorem reach_outer (F : Fir.Program) {step : List Nat × NatSet → Nat → List Nat × NatSet}
    (hs : ∀ acc s g, step (acc, s) g =
      if s.contains g = true then (acc, s) else (g :: acc, NatSet.insert s g))
    {outer : List Nat × NatSet → Nat → List Nat × NatSet}
    (ho : ∀ acc s f, outer (acc, s) f = match F.fun? f with
      | some fd => (Raw.calleesCode fd.body).foldl step (acc, s)
      | none => (acc, s)) :
    ∀ (fs acc : List Nat) (s : NatSet),
      FoldSpec acc s (fs.foldl outer (acc, s)) ∧
      (∀ f ∈ fs, ∀ fd, F.fun? f = some fd → ∀ g ∈ Raw.calleesCode fd.body,
        (fs.foldl outer (acc, s)).2.contains g = true) ∧
      ((∀ f ∈ fs, F.fun? f = none) → fs.foldl outer (acc, s) = (acc, s))
  | [], acc, s => ⟨FoldSpec.refl acc s, by simp, fun _ => rfl⟩
  | f :: fs, acc, s => by
    rw [List.foldl_cons, ho]
    cases hf : F.fun? f with
    | none =>
      obtain ⟨h1, h2, h3⟩ := reach_outer F hs ho fs acc s
      refine ⟨h1, fun f' hf' fd hfd g hg => ?_, fun hn => h3 fun f' hf' => hn f' (List.mem_cons_of_mem _ hf')⟩
      rcases List.mem_cons.mp hf' with rfl | hf'
      · rw [hf] at hfd; cases hfd
      · exact h2 f' hf' fd hfd g hg
    | some fd =>
      dsimp only
      generalize hr : (Raw.calleesCode fd.body).foldl step (acc, s) = r
      obtain ⟨i1, i2⟩ := reach_inner hs (Raw.calleesCode fd.body) acc s
      rw [hr] at i1 i2
      obtain ⟨h1, h2, -⟩ := reach_outer F hs ho fs r.1 r.2
      refine ⟨i1.trans h1, fun f' hf' fd' hfd' g hg => ?_, fun hn => ?_⟩
      · rcases List.mem_cons.mp hf' with rfl | hf'
        · rw [hf] at hfd'
          cases hfd'
          exact h1.1 _ (i2 g hg)
        · exact h2 f' hf' fd' hfd' g hg
      · have := hn f List.mem_cons_self
        rw [hf] at this; cases this

/-- The seen set is closed under calls. -/
def Closed (F : Fir.Program) (s : NatSet) : Prop :=
  ∀ f fd g, s.contains f = true → F.fun? f = some fd → g ∈ Raw.calleesCode fd.body →
    s.contains g = true

/-- The search's invariant: the frontier is seen, and every seen function off the frontier has its
callees seen. -/
def ReachInv (F : Fir.Program) (frontier : List Nat) (seen : NatSet) : Prop :=
  (∀ x ∈ frontier, seen.contains x = true) ∧
  ∀ f fd g, seen.contains f = true → f ∉ frontier → F.fun? f = some fd →
    g ∈ Raw.calleesCode fd.body → seen.contains g = true

/-- The functions numbered below `F.size` not yet seen. -/
def unseen (F : Fir.Program) (s : NatSet) : Nat :=
  (List.range F.size).countP fun f => !s.contains f

theorem countP_lt {l : List Nat} {p q : Nat → Bool} (hpq : ∀ x ∈ l, q x = true → p x = true)
    {y : Nat} (hy : y ∈ l) (hp : p y = true) (hq : q y = false) : l.countP q < l.countP p := by
  induction l with
  | nil => cases hy
  | cons z zs ih =>
    simp only [List.countP_cons]
    have hmono : zs.countP q ≤ zs.countP p :=
      List.countP_mono_left fun x hx => hpq x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp hy with rfl | hy
    · simp [hp, hq]; omega
    · have := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx)) hy
      have hz := hpq z List.mem_cons_self
      cases hqz : q z <;> cases hpz : p z <;> simp_all <;> omega

/-- One callee of the search (`reachFrom.go`'s inner step). -/
def reachInner (p : List Fir.FunId × NatSet) (g : Fir.FunId) : List Fir.FunId × NatSet :=
  if p.2.contains g then (p.1, p.2) else (g :: p.1, NatSet.insert p.2 g)

/-- One frontier function of the search (`reachFrom.go`'s outer step). -/
def reachOuter (F : Fir.Program) (p : List Fir.FunId × NatSet) (f : Fir.FunId) :
    List Fir.FunId × NatSet :=
  match F.fun? f with
  | some fd => (Raw.calleesCode fd.body).foldl reachInner p
  | none => p

theorem reachFrom_go_succ_cons (F : Fir.Program) (fuel : Nat) (x : Fir.FunId)
    (xs : List Fir.FunId) (seen : NatSet) :
    reachFrom.go F (fuel + 1) (x :: xs) seen =
      reachFrom.go F fuel ((x :: xs).foldl (reachOuter F) ([], seen)).1
        ((x :: xs).foldl (reachOuter F) ([], seen)).2 := by
  rw [reachFrom.go]
  <;> first | rfl | simp

theorem reach_outer_search (F : Fir.Program) (fs acc : List Nat) (s : NatSet) :
    FoldSpec acc s (fs.foldl (reachOuter F) (acc, s)) ∧
      (∀ f ∈ fs, ∀ fd, F.fun? f = some fd → ∀ g ∈ Raw.calleesCode fd.body,
        (fs.foldl (reachOuter F) (acc, s)).2.contains g = true) ∧
      ((∀ f ∈ fs, F.fun? f = none) → fs.foldl (reachOuter F) (acc, s) = (acc, s)) :=
  reach_outer F (step := reachInner) (fun _ _ _ => rfl) (fun _ _ _ => rfl) fs acc s

theorem reachFrom_go_closed (F : Fir.Program) (hd : ∀ f fd, F.fun? f = some fd → f < F.size) :
    ∀ (fuel : Nat) (frontier : List Nat) (seen : NatSet), ReachInv F frontier seen →
      ((∀ f ∈ frontier, F.fun? f = none) ∨ unseen F seen < fuel) →
      Closed F (reachFrom.go F fuel frontier seen)
  | 0, frontier, seen, hinv, hm => by
    rw [reachFrom.go]
    intro f fd g hf hfd hg
    by_cases hmem : f ∈ frontier
    · rcases hm with hm | hm
      · rw [hm f hmem] at hfd; cases hfd
      · exact absurd hm (Nat.not_lt_zero _)
    · exact hinv.2 f fd g hf hmem hfd hg
  | _ + 1, [], seen, hinv, _ => by
    rw [reachFrom.go]
    intro f fd g hf hfd hg
    exact hinv.2 f fd g hf (by simp) hfd hg
  | fuel + 1, x :: xs, seen, hinv, hm => by
    rw [reachFrom_go_succ_cons]
    obtain ⟨⟨a, b, c, -⟩, hcal, hnone⟩ := reach_outer_search F (x :: xs) [] seen
    generalize (x :: xs).foldl (reachOuter F) ([], seen) = r at a b c hcal hnone ⊢
    refine reachFrom_go_closed F hd fuel _ _ ⟨fun y hy => ?_, fun f fd g hf hnot hfd hg => ?_⟩ ?_
    · rcases c y hy with h | ⟨h, -⟩
      · cases h
      · exact h
    · rcases b f hf with h | h
      · by_cases hmem : f ∈ x :: xs
        · exact hcal f hmem fd hfd g hg
        · exact a g (hinv.2 f fd g h hmem hfd hg)
      · exact absurd h hnot
    · cases hall : r.1.all (fun y => (F.fun? y).isNone)
      · right
        obtain ⟨y, hy, hfy⟩ := List.all_eq_false.mp hall
        obtain ⟨fd, hfd⟩ : ∃ fd, F.fun? y = some fd := by
          cases h : F.fun? y with
          | none => simp [h] at hfy
          | some fd => exact ⟨fd, rfl⟩
        rcases c y hy with h | ⟨hy2, hy1⟩
        · cases h
        have hlt : unseen F r.2 < unseen F seen := by
          refine countP_lt (fun z _ hz => ?_) (List.mem_range.mpr (hd y fd hfd)) (by simp [hy1])
            (by simp [hy2])
          cases hs : seen.contains z
          · rfl
          · simp [a z hs] at hz
        rcases hm with hm | hm
        · simp [hnone hm] at hy
        · omega
      · left
        intro y hy
        simpa using List.all_eq_true.mp hall y hy

/-- **The search is closed under calls**, for a program whose functions are numbered below its
size. -/
theorem reachFrom_closed {F : Fir.Program} (hd : ∀ f fd, F.fun? f = some fd → f < F.size)
    (roots : List Fir.FunId) : Closed F (reachFrom F roots) := by
  unfold reachFrom
  refine reachFrom_go_closed F hd _ _ _ ⟨fun x hx => (natSet_ofList_contains roots x).mpr hx,
    fun f _ _ hf hnot => absurd ((natSet_ofList_contains roots f).mp hf) hnot⟩ (.inr ?_)
  exact Nat.lt_succ_of_le (Nat.le_trans List.countP_le_length (by simp))

theorem reachFrom_go_mono (F : Fir.Program) :
    ∀ (fuel : Nat) (frontier : List Nat) (seen : NatSet) (x : Nat), seen.contains x = true →
      (reachFrom.go F fuel frontier seen).contains x = true
  | 0, _, _, _, h => by rw [reachFrom.go]; exact h
  | _ + 1, [], _, _, h => by rw [reachFrom.go]; exact h
  | fuel + 1, y :: ys, seen, x, h => by
    rw [reachFrom_go_succ_cons]
    obtain ⟨⟨a, -⟩, -⟩ := reach_outer_search F (y :: ys) [] seen
    exact reachFrom_go_mono F fuel _ _ x (a x h)

/-- The roots are reached. -/
theorem reachFrom_roots {F : Fir.Program} {roots : List Fir.FunId} {r : Fir.FunId}
    (h : r ∈ roots) : (reachFrom F roots).contains r = true :=
  reachFrom_go_mono F _ _ _ r ((natSet_ofList_contains roots r).mpr h)

/-- Nothing is reached from no roots. -/
theorem reachFrom_nil (F : Fir.Program) (x : Nat) : (reachFrom F []).contains x = false := by
  unfold reachFrom
  rw [reachFrom.go]
  rfl

/-! ## Every binding of a body -/

/-- Every binding `x := rhs` of a body satisfies `p x rhs`, in every join point, arm and
default. -/
inductive AllBinds (p : Fir.Var → Fir.Rhs → Prop) : Fir.Code → Prop
  | bind {x : Fir.Var} {rhs : Fir.Rhs} {k : Fir.Code} :
      p x rhs → AllBinds p k → AllBinds p (.bind x rhs k)
  | jp {j : Fir.JoinId} {ps : List Fir.Var} {r : Bool} {b k : Fir.Code} :
      AllBinds p b → AllBinds p k → AllBinds p (.jp j ps r b k)
  | case {x : Fir.Var} {alts : List Fir.Alt} {d : Option Fir.Code} :
      (∀ a ∈ alts, AllBinds p a.body) → (∀ c, d = some c → AllBinds p c) →
      AllBinds p (.case x alts d)
  | jmp {j : Fir.JoinId} {as : List Fir.Arg} : AllBinds p (.jmp j as)
  | ret {a : Fir.Arg} : AllBinds p (.ret a)
  | tcall {g : Fir.FunId} {as : List Fir.Arg} : AllBinds p (.tcall g as)
  | trap : AllBinds p .trap

theorem orElse_eq_none {α : Type} {a : Option α} {b : Unit → Option α}
    (h : a.orElse b = none) : a = none ∧ b () = none := by
  cases a <;> simp_all [Option.orElse]

/-! ## The word clause -/

/-- The clause `libraryWordRefusal` checks at `x := rhs` of the library function `f` (certified
shapes `fs`, taint `t`): a growing `Nat` operation on a limb read as a natural has a result
certified below `2^64`. -/
def WordOk (fs : Fir.Shape.FunShapes) (t : Taint) (f : Fir.FunId) : Fir.Var → Fir.Rhs → Prop
  | x, .prim op as => growing op = true → (∃ a ∈ as, t.has f a = true) →
      (fs.var x).le (.natLt (2 ^ 64)) = true
  | _, _ => True

section
variable {fs : Fir.Shape.FunShapes} {t : Taint} {f : Fir.FunId}

mutual
theorem wordRefusedCode_sound :
    ∀ c : Fir.Code, wordRefusedCode fs t f c = none → AllBinds (WordOk fs t f) c
  | .bind x rhs k, h => by
    cases rhs with
    | prim op as =>
      simp only [wordRefusedCode] at h
      split at h
      · cases h
      · next hc =>
        refine .bind (fun hg ⟨a, ha, ht⟩ => ?_) (wordRefusedCode_sound k h)
        cases hle : (fs.var x).le (.natLt (2 ^ 64))
        · exfalso
          apply hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
          exact ⟨⟨hg, a, ha, ht⟩, hle⟩
        · rfl
    | _ => simp only [wordRefusedCode] at h; exact .bind trivial (wordRefusedCode_sound k h)
  | .jp j ps r b k, h => by
    simp only [wordRefusedCode] at h
    obtain ⟨hb, hk⟩ := orElse_eq_none h
    exact .jp (wordRefusedCode_sound b hb) (wordRefusedCode_sound k hk)
  | .case x alts d, h => by
    simp only [wordRefusedCode] at h
    obtain ⟨ha, hd⟩ := orElse_eq_none h
    exact .case (wordRefusedAlts_sound alts ha) (wordRefusedOpt_sound d hd)
  | .jmp .., _ => .jmp
  | .ret _, _ => .ret
  | .tcall .., _ => .tcall
  | .trap, _ => .trap
theorem wordRefusedAlts_sound :
    ∀ alts : List Fir.Alt, wordRefusedAlts fs t f alts = none →
      ∀ a ∈ alts, AllBinds (WordOk fs t f) a.body
  | [], _ => by simp
  | .mk key b :: rest, h => by
    simp only [wordRefusedAlts] at h
    obtain ⟨hb, hr⟩ := orElse_eq_none h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact wordRefusedCode_sound b hb
    · exact wordRefusedAlts_sound rest hr a ha
theorem wordRefusedOpt_sound :
    ∀ d : Option Fir.Code, wordRefusedOpt fs t f d = none →
      ∀ c, d = some c → AllBinds (WordOk fs t f) c
  | none, _ => by simp
  | some c, h => by
    simp only [wordRefusedOpt] at h
    intro c' e
    cases e
    exact wordRefusedCode_sound c h
end
end

/-- **The word clause is sound**: every library function's bindings are `WordOk`. -/
theorem libraryWordRefusal_sound {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {lib : List Fir.FunId} (h : libraryWordRefusal F cert lib = none) :
    ∀ f ∈ lib, ∀ fd, F.fun? f = some fd →
      AllBinds (WordOk (cert.fn f) (libraryTaint F lib) f) fd.body := by
  intro f hf fd hfd
  simp only [libraryWordRefusal, List.findSome?_eq_none_iff] at h
  have := h f hf
  simp only [hfd, Option.bind_some, Option.map_eq_none_iff] at this
  exact wordRefusedCode_sound _ this

/-! ## The cell clause -/

/-- The clause `libraryCellRefusal` checks at `x := rhs` of the library function `f` (layout
`L`, register shapes `S`): a `Nat` primitive lowered tagged and not folded at compile time
(`Rt.NatCells.litFold`) has no operand that may be a limb cell. -/
def CellOk (L : Raw.ArrLayout) (S : Src.NatMap IxCC.Shape.Shape) (f : Fir.FunId) :
    Fir.Var → Fir.Rhs → Prop
  | x, .prim op as => Rt.NatCells.natPrims.contains op = true → rawLowered L S f x op as = false →
      Rt.NatCells.litFold op as = none → ∀ a ∈ as, cellOperand S a = false
  | _, _ => True

section
variable {L : Raw.ArrLayout} {S : Src.NatMap IxCC.Shape.Shape} {f : Fir.FunId}

mutual
theorem cellRefusedCode_sound :
    ∀ c : Fir.Code, cellRefusedCode L S f c = none → AllBinds (CellOk L S f) c
  | .bind x rhs k, h => by
    cases rhs with
    | prim op as =>
      simp only [cellRefusedCode] at h
      split at h
      · cases h
      · next hc =>
        refine .bind (fun hn hr hl a ha => ?_) (cellRefusedCode_sound k h)
        cases hco : cellOperand S a
        · rfl
        · exfalso
          apply hc
          simp only [cellRefused, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
            Option.isNone_iff_eq_none]
          exact ⟨⟨⟨hn, hr⟩, hl⟩, a, ha, hco⟩
    | _ => simp only [cellRefusedCode] at h; exact .bind trivial (cellRefusedCode_sound k h)
  | .jp j ps r b k, h => by
    simp only [cellRefusedCode] at h
    obtain ⟨hb, hk⟩ := orElse_eq_none h
    exact .jp (cellRefusedCode_sound b hb) (cellRefusedCode_sound k hk)
  | .case x alts d, h => by
    simp only [cellRefusedCode] at h
    obtain ⟨ha, hd⟩ := orElse_eq_none h
    exact .case (cellRefusedAlts_sound alts ha) (cellRefusedOpt_sound d hd)
  | .jmp .., _ => .jmp
  | .ret _, _ => .ret
  | .tcall .., _ => .tcall
  | .trap, _ => .trap
theorem cellRefusedAlts_sound :
    ∀ alts : List Fir.Alt, cellRefusedAlts L S f alts = none →
      ∀ a ∈ alts, AllBinds (CellOk L S f) a.body
  | [], _ => by simp
  | .mk key b :: rest, h => by
    simp only [cellRefusedAlts] at h
    obtain ⟨hb, hr⟩ := orElse_eq_none h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact cellRefusedCode_sound b hb
    · exact cellRefusedAlts_sound rest hr a ha
theorem cellRefusedOpt_sound :
    ∀ d : Option Fir.Code, cellRefusedOpt L S f d = none →
      ∀ c, d = some c → AllBinds (CellOk L S f) c
  | none, _ => by simp
  | some c, h => by
    simp only [cellRefusedOpt] at h
    intro c' e
    cases e
    exact cellRefusedCode_sound c h
end
end

/-- **The cell clause is sound**: every library function's bindings are `CellOk` under the
layout `L`. -/
theorem libraryCellRefusal_sound {F : Fir.Program} {L : Raw.ArrLayout} {lib : List Fir.FunId}
    (h : libraryCellRefusal F L lib = none) :
    ∀ f ∈ lib, ∀ fd, F.fun? f = some fd → AllBinds (CellOk L (regShapes L f fd) f) fd.body := by
  intro f hf fd hfd
  simp only [libraryCellRefusal, List.findSome?_eq_none_iff] at h
  have := h f hf
  simp only [hfd, Option.bind_some, Option.map_eq_none_iff] at this
  exact cellRefusedCode_sound _ this

/-! ## The procedure clause -/

/-- The clause `libraryPrimRefusal` checks at `x := rhs`: no primitive whose runtime procedure
stops with `natOverflow` from its own blocks (`procPrim`). -/
def PrimOk : Fir.Var → Fir.Rhs → Prop
  | _, .prim op _ => procPrim op = false
  | _, _ => True

mutual
theorem primRefusedCode_sound :
    ∀ c : Fir.Code, primRefusedCode c = none → AllBinds PrimOk c
  | .bind x rhs k, h => by
    cases rhs with
    | prim op as =>
      simp only [primRefusedCode] at h
      split at h
      · cases h
      · next hc => exact .bind (by simpa [PrimOk] using hc) (primRefusedCode_sound k h)
    | _ => simp only [primRefusedCode] at h; exact .bind trivial (primRefusedCode_sound k h)
  | .jp j ps r b k, h => by
    simp only [primRefusedCode] at h
    obtain ⟨hb, hk⟩ := orElse_eq_none h
    exact .jp (primRefusedCode_sound b hb) (primRefusedCode_sound k hk)
  | .case x alts d, h => by
    simp only [primRefusedCode] at h
    obtain ⟨ha, hd⟩ := orElse_eq_none h
    exact .case (primRefusedAlts_sound alts ha) (primRefusedOpt_sound d hd)
  | .jmp .., _ => .jmp
  | .ret _, _ => .ret
  | .tcall .., _ => .tcall
  | .trap, _ => .trap
theorem primRefusedAlts_sound :
    ∀ alts : List Fir.Alt, primRefusedAlts alts = none → ∀ a ∈ alts, AllBinds PrimOk a.body
  | [], _ => by simp
  | .mk key b :: rest, h => by
    simp only [primRefusedAlts] at h
    obtain ⟨hb, hr⟩ := orElse_eq_none h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact primRefusedCode_sound b hb
    · exact primRefusedAlts_sound rest hr a ha
theorem primRefusedOpt_sound :
    ∀ d : Option Fir.Code, primRefusedOpt d = none → ∀ c, d = some c → AllBinds PrimOk c
  | none, _ => by simp
  | some c, h => by
    simp only [primRefusedOpt] at h
    intro c' e
    cases e
    exact primRefusedCode_sound c h
end

/-- **The procedure clause is sound**: no library function applies a `procPrim` primitive. -/
theorem libraryPrimRefusal_sound {F : Fir.Program} {lib : List Fir.FunId}
    (h : libraryPrimRefusal F lib = none) :
    ∀ f ∈ lib, ∀ fd, F.fun? f = some fd → AllBinds PrimOk fd.body := by
  intro f hf fd hfd
  simp only [libraryPrimRefusal, List.findSome?_eq_none_iff] at h
  have := h f hf
  simp only [hfd, Option.bind_some, Option.map_eq_none_iff] at this
  exact primRefusedCode_sound _ this

/-! ## The sharing clause -/

/-- **The sharing clause is sound**: no function reached from the exports other than `entries`
is in `lib`. -/
theorem librarySharing_sound {F : Fir.Program} {lib : NatSet} {entries : List Fir.FunId}
    (h : librarySharing F lib entries = none) (f : Fir.FunId)
    (hf : (reachFrom F (F.exports.filter fun f => !entries.contains f)).contains f = true) :
    lib.contains f = false := by
  simp only [librarySharing, Option.map_eq_none_iff, List.find?_eq_none] at h
  have := h f (natSet_mem_toList hf)
  simpa using this

/-! ## The library -/

/-- The library of the slow entries of `slow`: the functions reached from them, as
`libraryRefusal` and `lowerFunctions` compute it. -/
def libSet (F : Fir.Program) (slow : Rt.NatCells.NatSlow) : NatSet :=
  reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)

/-- The program's side: the functions reached from the exports that are not entries. -/
def userSet (F : Fir.Program) (slow : Rt.NatCells.NatSlow) : NatSet :=
  reachFrom F (F.exports.filter fun f => !(Rt.NatCells.natPrims.filterMap slow.entry).contains f)

/-- The library as the list the clauses run over. -/
def libList (F : Fir.Program) (slow : Rt.NatCells.NatSlow) : List Fir.FunId :=
  (libSet F slow).toList.map (·.1)

/-- **What `libraryRefusal` gives**, by function of the library `libSet F slow`. Closure under
calls is separate (`libSet_closed`, `userSet_closed`): it holds for any search. -/
structure LibraryOk (F : Fir.Program) (arrL : Raw.ArrLayout) (W : WordDefs.WordDefs)
    (slow : Rt.NatCells.NatSlow) : Prop where
  sharing : ∀ f, (userSet F slow).contains f = true → (libSet F slow).contains f = false
  word : ∀ f fd, (libSet F slow).contains f = true → F.fun? f = some fd →
    AllBinds (WordOk (arrL.cert.fn f) (libraryTaint F (libList F slow)) f) fd.body
  cell : ∀ f fd, (libSet F slow).contains f = true → F.fun? f = some fd →
    AllBinds (CellOk (cellsLayout W arrL) (regShapes (cellsLayout W arrL) f fd) f) fd.body
  prim : ∀ f fd, (libSet F slow).contains f = true → F.fun? f = some fd → AllBinds PrimOk fd.body

/-- **The library refusals are sound.** -/
theorem libraryRefusal_sound {F : Fir.Program} {arrL : Raw.ArrLayout} {W : WordDefs.WordDefs}
    {slow : Rt.NatCells.NatSlow} (h : libraryRefusal F arrL W slow = none) :
    LibraryOk F arrL W slow := by
  by_cases he : (Rt.NatCells.natPrims.filterMap slow.entry).isEmpty = true
  · have hnil : Rt.NatCells.natPrims.filterMap slow.entry = [] := List.isEmpty_iff.mp he
    have hlib : ∀ f, (libSet F slow).contains f = false := fun f => by
      simp only [libSet, hnil]
      exact reachFrom_nil F f
    refine ⟨fun f _ => hlib f, ?_, ?_, ?_⟩ <;>
      · intro f fd hf
        rw [hlib f] at hf
        cases hf
  · simp only [libraryRefusal, he, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨h1, h⟩ := orElse_eq_none h
    obtain ⟨h2, h⟩ := orElse_eq_none h
    obtain ⟨h3, h4⟩ := orElse_eq_none h
    exact ⟨fun f hf => librarySharing_sound h1 f hf,
      fun f fd hf hfd => libraryWordRefusal_sound h2 f (natSet_mem_toList hf) fd hfd,
      fun f fd hf hfd => libraryCellRefusal_sound h3 f (natSet_mem_toList hf) fd hfd,
      fun f fd hf hfd => libraryPrimRefusal_sound h4 f (natSet_mem_toList hf) fd hfd⟩

/-- The library is closed under calls. -/
theorem libSet_closed {F : Fir.Program} (hd : ∀ f fd, F.fun? f = some fd → f < F.size)
    (slow : Rt.NatCells.NatSlow) : Closed F (libSet F slow) :=
  reachFrom_closed hd _

/-- The program's side is closed under calls. -/
theorem userSet_closed {F : Fir.Program} (hd : ∀ f fd, F.fun? f = some fd → f < F.size)
    (slow : Rt.NatCells.NatSlow) : Closed F (userSet F slow) :=
  reachFrom_closed hd _

/-- Every entry is in the library. -/
theorem entry_libSet {F : Fir.Program} {slow : Rt.NatCells.NatSlow} {op : Lam.Prim}
    {g : Fir.FunId} (hop : op ∈ Rt.NatCells.natPrims) (hg : slow.entry op = some g) :
    (libSet F slow).contains g = true :=
  reachFrom_roots (List.mem_filterMap.mpr ⟨op, hop, hg⟩)

end IxCC.Cfg.Rc.NatCells
