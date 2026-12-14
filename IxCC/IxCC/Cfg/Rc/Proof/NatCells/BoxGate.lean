import IxCC.Cfg.Rc.NatCells

/-! # The word-boxing check as a proposition

`NatCells.wordBoxingRefusal` read positively: on every block of every checked function, each
instruction satisfies `BoxInstrOk` and the terminator `BoxTermOk`. Under the tables `R` of the
cells layout, a word-defined register (`WordOperand`) never reaches a tagged position, and a
64-bit word result bound tagged is certified below `2^63`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells

/-- `a` is a word-defined register of `f`. -/
def WordOperand (W : WordDefs.WordDefs) (f : Fir.FunId) (a : Fir.Arg) : Prop :=
  ∃ y, a = .var y ∧ W.mem f y = true

/-- No word-defined operand of `as` sits at a tagged position of `ws`: one whose entry is `none`,
or one past the end of `ws`. -/
def TaggedArgsOk (W : WordDefs.WordDefs) (f : Fir.FunId) (ws : List (Option Src.Width))
    (as : List Fir.Arg) : Prop :=
  ∀ i a, as[i]? = some a → ws.getD i none = none → ¬ WordOperand W f a

/-- Against an empty width list every position is tagged: no operand is word-defined. -/
theorem TaggedArgsOk.wordFree_of_nil {W : WordDefs.WordDefs} {f : Fir.FunId}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} (h : TaggedArgsOk W f ws as)
    (hws : ws = []) : ∀ a ∈ as, ¬ WordOperand W f a := by
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  exact h i a hi (by subst hws; rfl)

/-- The clauses of `boxingRefusedInstr` for one instruction of `f` (register shapes `S`):
- a 64-bit word result bound tagged is certified below `2^63`;
- a copy into a tagged register is not of a word-defined register;
- a constructor takes no word-defined argument;
- a call passes no word-defined argument to a tagged parameter, and a call of a function with a
  word result is not bound tagged;
- a `Nat` primitive lowered tagged takes no word-defined operand. -/
def BoxInstrOk (R : Rt.LowerRaw.RawTables) (L : Raw.ArrLayout)
    (S : Src.NatMap IxCC.Shape.Shape) (W : WordDefs.WordDefs) (f : Fir.FunId) :
    Cfg.Instr → Prop
  | .bind x (.fir (.prim (.word w op) _)) =>
    WordDefs.wordResult op = true → op.resultWidth w = .w64 → R.varWidth f x = none →
      (S.getD x .any).le (.natLt (2 ^ 63)) = true
  | .bind x (.fir (.arg a)) => R.varWidth f x = none → ¬ WordOperand W f a
  | .bind _ (.alloc _ as _) => ∀ a ∈ as, ¬ WordOperand W f a
  | .bind x (.fir (.call g as)) =>
    TaggedArgsOk W f (R.paramWidths g 0) as ∧ (R.varWidth f x = none → W.ret g = false)
  | .bind x (.fir (.prim op as)) =>
    Rt.NatCells.isNatPrim op = true → rawLowered L S f x op as = false →
      ∀ a ∈ as, ¬ WordOperand W f a
  | _ => True

/-- The clauses of `boxingRefusedTerm` for the terminator of a block of `fd`, the function `f`:
no edge passes a word-defined argument to a tagged parameter of its target; a word-defined value
is not returned tagged; a tail call passes no word-defined argument to a tagged parameter, and
does not return a word result from a function whose result is tagged. -/
def BoxTermOk (R : Rt.LowerRaw.RawTables) (W : WordDefs.WordDefs) (f : Fir.FunId) (fd : Cfg.Fun)
    (t : Cfg.Term) : Prop :=
  (∀ e ∈ t.edges, ∀ b, fd.block? e.target = some b →
    ∀ p a, (p, a) ∈ b.params.zip e.args → R.varWidth f p.1 = none → ¬ WordOperand W f a) ∧
  match t with
  | .ret a => R.retWidth f = none → ¬ WordOperand W f a
  | .tcall g as =>
    TaggedArgsOk W f (R.paramWidths g 0) as ∧ (R.retWidth f = none → W.ret g = false)
  | _ => True

section
variable {R : Rt.LowerRaw.RawTables} {L : Raw.ArrLayout} {S : Src.NatMap IxCC.Shape.Shape}
  {W : WordDefs.WordDefs} {f : Fir.FunId}

private theorem ite_some_none {α : Type} {c : Prop} [Decidable c] {a : α} {b : Option α}
    (h : (if c then some a else b) = none) : ¬ c ∧ b = none := by
  split at h
  · cases h
  · exact ⟨by assumption, h⟩

private theorem not_any {α : Type} {p : α → Bool} {l : List α} (h : ¬ l.any p = true) :
    ∀ x ∈ l, ¬ p x = true :=
  fun x hx hp => h (List.any_eq_true.mpr ⟨x, hx, hp⟩)

/-- **The instruction clause is sound**. -/
theorem boxingRefusedInstr_sound {i : Cfg.Instr} (h : boxingRefusedInstr R L S W f i = none) :
    BoxInstrOk R L S W f i := by
  obtain ⟨x, r⟩ := i
  cases r with
  | fir r =>
    cases r with
    | arg a =>
      simp only [boxingRefusedInstr] at h
      have hc := (ite_some_none h).1
      simp only [BoxInstrOk]
      rintro ht ⟨y, rfl, hy⟩
      apply hc
      rw [ht]
      exact hy
    | call g as =>
      simp only [boxingRefusedInstr] at h
      obtain ⟨h1, h⟩ := ite_some_none h
      have h2 := (ite_some_none h).1
      simp only [BoxInstrOk]
      refine ⟨?_, fun ht => ?_⟩
      · rintro i a ha hw ⟨y, rfl, hy⟩
        exact not_any h1 (.var y, i) (List.mem_zipIdx_iff_getElem?.mpr ha)
          (by simp only [hw, hy, Option.isNone_none, Bool.and_self])
      · cases hg : W.ret g
        · rfl
        · exact absurd (by rw [ht, hg]; rfl) h2
    | prim op as =>
      cases op with
      | word w op =>
        simp only [boxingRefusedInstr] at h
        have hc := (ite_some_none h).1
        simp only [BoxInstrOk]
        intro h1 h2 h3
        cases hle : (S.getD x .any).le (.natLt (2 ^ 63))
        · exact absurd (by simp [h1, h2, h3, hle]) hc
        · rfl
      | _ =>
        simp only [boxingRefusedInstr] at h
        have hc := (ite_some_none h).1
        simp only [BoxInstrOk]
        rintro h1 h2 a ha ⟨y, rfl, hy⟩
        apply hc
        rw [h1, h2]
        exact List.any_eq_true.mpr ⟨_, ha, hy⟩
    | _ => simp [BoxInstrOk]
  | alloc c as κ =>
    simp only [boxingRefusedInstr] at h
    have hc := (ite_some_none h).1
    simp only [BoxInstrOk]
    rintro a ha ⟨y, rfl, hy⟩
    exact not_any hc _ ha hy
  | proj => simp [BoxInstrOk]

/-- **The terminator clause is sound**. -/
theorem boxingRefusedTerm_sound {fd : Cfg.Fun} {t : Cfg.Term}
    (h : boxingRefusedTerm R W f fd t = none) : BoxTermOk R W f fd t := by
  simp only [boxingRefusedTerm] at h
  obtain ⟨hedge, h⟩ := ite_some_none h
  refine ⟨?_, ?_⟩
  · intro e he b hb p a hm hp
    rintro ⟨y, rfl, hy⟩
    apply hedge
    refine List.any_eq_true.mpr ⟨e, he, ?_⟩
    rw [hb]
    refine List.any_eq_true.mpr ⟨(p, .var y), hm, ?_⟩
    rw [hp]
    exact hy
  · cases t with
    | ret a =>
      have hc := (ite_some_none h).1
      rintro hr ⟨y, rfl, hy⟩
      apply hc
      rw [hr]
      exact hy
    | tcall g as =>
      obtain ⟨h1, h⟩ := ite_some_none h
      have h2 := (ite_some_none h).1
      refine ⟨?_, fun hr => ?_⟩
      · rintro i a ha hw ⟨y, rfl, hy⟩
        exact not_any h1 (.var y, i) (List.mem_zipIdx_iff_getElem?.mpr ha)
          (by simp only [hw, hy, Option.isNone_none, Bool.and_self])
      · cases hg : W.ret g
        · rfl
        · exact absurd (by rw [hr, hg]; rfl) h2
    | _ => trivial

/-- **The word-boxing check is sound**: when it refuses nothing, every block of every function
below `n` present in both programs has `BoxInstrOk` instructions and a `BoxTermOk` terminator. -/
theorem wordBoxingRefusal_sound {F : Fir.Program} {P : Cfg.Program} {n : Nat}
    (h : wordBoxingRefusal F R L W P n = none) :
    ∀ f < n, ∀ fd ffd, P.fun? f = some fd → F.fun? f = some ffd → ∀ b ∈ fd.blocks,
      (∀ i ∈ b.body, BoxInstrOk R L (regShapes L f ffd) W f i) ∧ BoxTermOk R W f fd b.term := by
  intro f hf fd ffd hP hF b hb
  simp only [wordBoxingRefusal, List.findSome?_eq_none_iff] at h
  have := h f (List.mem_range.mpr hf)
  rw [hP, hF] at this
  simp only [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at this
  have hb' := this b hb
  cases hi : b.body.findSome? (boxingRefusedInstr R L (regShapes L f ffd) W f) with
  | some _ => rw [hi] at hb'; simp [Option.orElse] at hb'
  | none =>
    rw [hi] at hb'
    simp only [Option.orElse] at hb'
    rw [List.findSome?_eq_none_iff] at hi
    exact ⟨fun i hi' => boxingRefusedInstr_sound (hi i hi'), boxingRefusedTerm_sound hb'⟩

end

end IxCC.Cfg.Rc.NatCells
