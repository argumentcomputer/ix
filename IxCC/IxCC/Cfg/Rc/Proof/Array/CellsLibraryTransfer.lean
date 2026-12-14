import IxCC.Cfg.Rc.Proof.Array.CellsLibraryLayout

/-! # Running a program whose library stops are rewritten (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`LibStopped lp' lp lib`: `lp` is `lp'` with the blocks of each function `g` with `lib g` mapped by
`libStopBlock` (`libStopFunc`), which turns a `fail natOverflow` terminator into `fail heap` and
changes nothing else. A step of `lp` is the step of `lp'`, except that inside a function of `lib`
an overflow stop becomes the heap stop (`step_libStopped`). So a run of `lp'` is a run of `lp`
(`Star.libStopped`), a run of `lp'` ending in any result ends in the same result in `lp` or, for
the overflow stop, in the heap stop (`Reaches.libStopped`, `Reaches.libStopped_heap`), and an
overflow stop reached inside a function of `lib` is the heap stop in `lp`
(`FailsHeap.of_libStopped`).

The unpruned blocks `funBlocks R f raw` of `Rt.NatCells.function` are `libStopFunc` of the raw
blocks exactly for the library functions (`funBlocks_func`), and a program and its image under
`libStopFunc` at the indices of `lib` are `LibStopped` (`libStopped_ofList`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.Rt.Lower

/-! ## The relation -/

/-- A function with its blocks mapped by `libStopBlock`. -/
def libStopFunc (F : Lir.Func) : Lir.Func := { F with blocks := F.blocks.map libStopBlock }

/-- `lp` is `lp'` with the functions of `lib` mapped by `libStopFunc`. -/
structure LibStopped (lp' lp : Lir.Program) (lib : Nat → Bool) : Prop where
  main : lp.main = lp'.main
  funcs : ∀ g, lp.funcs[g]? = lp'.funcs[g]?.map fun F => if lib g then libStopFunc F else F

/-- The running function of `s` is one of `lib`. -/
def topLib (lib : Nat → Bool) (s : Lir.State) : Bool :=
  match s.stack with
  | fr :: _ => lib fr.fn
  | [] => false

/-- A step's overflow stop made the heap stop. -/
def liftStop : Lir.Step → Lir.Step
  | .fail .natOverflow => .fail .heap
  | st => st

theorem liftStop_next (s : Lir.State) (c : Bool) : liftStop (.next s c) = .next s c := rfl

theorem enter_libStopped {lp' lp : Lir.Program} {lib : Nat → Bool} (h : LibStopped lp' lp lib) :
    Lir.enter lp = Lir.enter lp' := by
  funext g vals
  unfold Lir.enter
  rw [h.funcs g]
  cases lp'.funcs[g]? with
  | none => rfl
  | some F =>
    cases lib g <;> rfl

theorem takeEdge_libStop (F : Lir.Func) (s : Lir.State) (fr : Lir.Frame) (rest : List Lir.Frame)
    (ρ : Lir.Env) (e : Lir.Edge) :
    Lir.takeEdge (libStopFunc F) s fr rest ρ e = Lir.takeEdge F s fr rest ρ e := by
  unfold Lir.takeEdge
  simp only [libStopFunc, Array.getElem?_map]
  cases F.blocks[e.target]? with
  | none => simp
  | some b =>
    cases Lir.evalArgs ρ e.args with
    | none => rfl
    | some vals => simp only [Option.map_some, libStopBlock_params]

theorem liftStop_of_ne {st : Lir.Step} (h : st ≠ .fail .natOverflow) : liftStop st = st := by
  unfold liftStop
  split
  · exact absurd rfl h
  · rfl

theorem takeEdge_ne_fail (F : Lir.Func) (s : Lir.State) (fr : Lir.Frame) (rest : List Lir.Frame)
    (ρ : Lir.Env) (e : Lir.Edge) (r : Sem.Resource) : Lir.takeEdge F s fr rest ρ e ≠ .fail r := by
  unfold Lir.takeEdge
  split
  · split <;> intro h <;> cases h
  · intro h; cases h

/-- **One step of a `LibStopped` program**: the step of `lp'`, with its overflow stop made the
heap stop inside a function of `lib`. -/
theorem step_libStopped {lp' lp : Lir.Program} {lib : Nat → Bool} (h : LibStopped lp' lp lib)
    (s : Lir.State) :
    Lir.step lp s = if topLib lib s then liftStop (Lir.step lp' s) else Lir.step lp' s := by
  obtain ⟨mem, ctx, stack⟩ := s
  have henter := enter_libStopped h
  cases stack with
  | nil => simp [Lir.step, topLib]
  | cons fr rest =>
    have hf := h.funcs fr.fn
    cases hF' : lp'.funcs[fr.fn]? with
    | none =>
      rw [hF'] at hf
      simp [Lir.step, hf, hF', topLib, liftStop]
    | some F' =>
      rw [hF'] at hf
      cases hl : lib fr.fn with
      | false =>
        simp only [hl, Option.map_some, Bool.false_eq_true, ↓reduceIte] at hf
        simp only [topLib, hl, Bool.false_eq_true, ↓reduceIte]
        simp only [Lir.step, hf, hF', henter]
      | true =>
        simp only [hl, ↓reduceIte, Option.map_some] at hf
        simp only [topLib, hl, ↓reduceIte]
        cases hb' : F'.blocks[fr.label]? with
        | none =>
          simp [Lir.step, hf, hF', libStopFunc, hb', liftStop]
        | some b' =>
          have hb : (libStopFunc F').blocks[fr.label]? = some (libStopBlock b') := by
            simp [libStopFunc, hb']
          obtain ⟨ps, bd, t, cold⟩ := b'
          simp only [Lir.step, hf, hF', hb, hb', henter, takeEdge_libStop]
          by_cases hp : fr.pos < bd.size
          · have hp' : fr.pos < (libStopBlock ⟨ps, bd, t, cold⟩).body.size := by
              unfold libStopBlock; split <;> exact hp
            rw [dite_eq_left hp, dite_eq_left hp']
            have hbd : (libStopBlock ⟨ps, bd, t, cold⟩).body = bd := by
              unfold libStopBlock; split <;> rfl
            simp only [hbd]
            refine (liftStop_of_ne ?_).symm
            split <;> (try split) <;> intro h <;> cases h
          · have hp' : ¬ fr.pos < (libStopBlock ⟨ps, bd, t, cold⟩).body.size := by
              unfold libStopBlock; split <;> exact hp
            rw [dite_eq_right hp, dite_eq_right hp']
            by_cases ht : t = .fail .natOverflow
            · subst ht
              rfl
            · have hlt : libStopBlock ⟨ps, bd, t, cold⟩ = ⟨ps, bd, t, cold⟩ := by
                unfold libStopBlock
                split
                · next h => exact absurd h ht
                · rfl
              rw [hlt]
              refine (liftStop_of_ne ?_).symm
              dsimp only
              cases t <;> (repeat' split) <;>
                first
                | contradiction
                | exact ht ‹_›
                | exact takeEdge_ne_fail _ _ _ _ _ _ _
                | (intro h; cases h; try exact ht ‹_›)

theorem semStep_next_libStopped {lp' lp : Lir.Program} {lib : Nat → Bool}
    (h : LibStopped lp' lp lib) {s s' : Lir.State} {c : Bool}
    (hs : Lir.semStep lp' s = .next s' c) : Lir.semStep lp s = .next s' c := by
  rw [Lir.semStep_next] at hs ⊢
  rw [step_libStopped h, hs]
  split <;> rfl

/-! ## Runs -/

/-- **A run of `lp'` is a run of `lp`.** -/
theorem Star.libStopped {lp' lp : Lir.Program} {lib : Nat → Bool} (h : LibStopped lp' lp lib)
    {s s' : Lir.State} {c : Nat} (hs : Sem.Star (Lir.semStep lp') s c s') :
    Sem.Star (Lir.semStep lp) s c s' := by
  induction hs with
  | refl => exact .refl _
  | free hs _ ih => exact .free (semStep_next_libStopped h hs) ih
  | charge hs _ ih => exact .charge (semStep_next_libStopped h hs) ih

theorem final_libStopped {lp' lp : Lir.Program} {lib : Nat → Bool} (h : LibStopped lp' lp lib)
    {s : Lir.State} {r : Sem.Result (List Word × X86.Memory)}
    (hr : Sem.Final (Lir.semStep lp' s) r) :
    Sem.Final (Lir.semStep lp s) r ∨
      (r = .resource .natOverflow ∧ topLib lib s = true ∧
        Lir.semStep lp s = .fail .heap) := by
  have hs := step_libStopped h s
  unfold Lir.semStep at hr ⊢
  rw [hs]
  cases hl : topLib lib s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact .inl hr
  | true =>
    simp only [↓reduceIte]
    cases hst : Lir.step lp' s with
    | fail res =>
      rw [hst] at hr
      cases hr
      cases res with
      | natOverflow => exact .inr ⟨rfl, by trivial, rfl⟩
      | heap => exact .inl .fail
      | stack => exact .inl .fail
    | next s' c => rw [hst] at hr; cases hr
    | done vals mem => rw [hst] at hr; exact .inl hr
    | trap => rw [hst] at hr; exact .inl hr
    | stuck => rw [hst] at hr; exact .inl hr

/-- **A clocked run of `lp'` in `lp`**: the same result, or the heap stop for the overflow stop. -/
theorem Reaches.libStopped {lp' lp : Lir.Program} {lib : Nat → Bool} (h : LibStopped lp' lp lib)
    {s : Lir.State} {k : Nat} {r : Sem.Result (List Word × X86.Memory)}
    (hr : Sem.Reaches (Lir.semStep lp') s k r) :
    Sem.Reaches (Lir.semStep lp) s k r ∨
      (r = .resource .natOverflow ∧ Sem.Reaches (Lir.semStep lp) s k (.resource .heap)) := by
  induction hr with
  | final hf =>
    rcases final_libStopped h hf with hf | ⟨hr, -, hs⟩
    · exact .inl (.final hf)
    · exact .inr ⟨hr, .final (by rw [hs]; exact .fail)⟩
  | free hs _ ih =>
    rcases ih with ih | ⟨hr, ih⟩
    · exact .inl (.free (semStep_next_libStopped h hs) ih)
    · exact .inr ⟨hr, .free (semStep_next_libStopped h hs) ih⟩
  | charge hs _ ih =>
    rcases ih with ih | ⟨hr, ih⟩
    · exact .inl (.charge (semStep_next_libStopped h hs) ih)
    · exact .inr ⟨hr, .charge (semStep_next_libStopped h hs) ih⟩
  | timeout hs => exact .inl (.timeout (semStep_next_libStopped h hs))

/-- **The heap stop of `lp'` is the heap stop of `lp`.** -/
theorem Reaches.libStopped_heap {lp' lp : Lir.Program} {lib : Nat → Bool}
    (h : LibStopped lp' lp lib) {s : Lir.State} {k : Nat}
    (hr : Sem.Reaches (Lir.semStep lp') s k (.resource .heap)) :
    Sem.Reaches (Lir.semStep lp) s k (.resource .heap) := by
  rcases Reaches.libStopped h hr with hr | ⟨hr, -⟩
  · exact hr
  · cases hr

/-- **The overflow stop of `lp'` in a function of `lib` is the heap stop of `lp`.** -/
theorem FailsHeap.of_libStopped {lp' lp : Lir.Program} {lib : Nat → Bool}
    (h : LibStopped lp' lp lib) {s s' : Lir.State} {c : Nat}
    (hs : Sem.Star (Lir.semStep lp') s c s') (hf : Lir.semStep lp' s' = .fail .natOverflow)
    (hl : topLib lib s' = true) : FailsHeap lp s := by
  refine ⟨c, s', Star.libStopped h hs, ?_⟩
  rw [Lir.semStep_fail] at hf ⊢
  rw [step_libStopped h, hl, hf]
  rfl

/-- `FailsHeap` of `lp'` is `FailsHeap` of `lp`. -/
theorem FailsHeap.libStopped {lp' lp : Lir.Program} {lib : Nat → Bool}
    (h : LibStopped lp' lp lib) {s : Lir.State} (hf : FailsHeap lp' s) : FailsHeap lp s := by
  obtain ⟨c, s', hs, hheap⟩ := hf
  refine ⟨c, s', Star.libStopped h hs, ?_⟩
  rw [Lir.semStep_fail] at hheap ⊢
  rw [step_libStopped h, hheap]
  split <;> rfl

/-! ## The pair the cell lowering produces -/

/-- **The unpruned blocks of `Rt.NatCells.function`** are `libStopFunc` of the raw blocks for a
library function and the raw blocks otherwise. -/
theorem funBlocks_func (R : Rt.NatCells.CellTables) (f : Fir.FunId) (G : Lir.Func)
    (raw : List Lir.Block) :
    { G with blocks := (funBlocks R f raw).toArray } =
      if R.slow.library f then libStopFunc { G with blocks := raw.toArray }
      else { G with blocks := raw.toArray } := by
  unfold funBlocks libStopFunc
  cases R.slow.library f with
  | false => rfl
  | true => simp [libraryStops_eq_map, List.map_toArray]

/-- A list of functions and its image under `libStopFunc` at the indices of `lib`. -/
theorem libStopped_ofList (Fs : List Lir.Func) (lib : Nat → Bool) (main : Nat) :
    LibStopped { funcs := Fs.toArray, main }
      { funcs := (Fs.mapIdx fun i F => if lib i then libStopFunc F else F).toArray, main } lib where
  main := rfl
  funcs g := by
    simp only [List.getElem?_toArray, List.getElem?_mapIdx]

end IxCC.Cfg.Rc.Proof.Array.Cells
