import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.Cfg.Rc.Proof.Array.CellsConsumedLower

/-! # The calls, tail calls and primitives of the consumed program come from `F`

`ConsumedFromFir F consumed`: every call below `F.size`, every tail call below `F.size` and every
primitive binding of a function of `consumed` is one of the `Fir` body of the same function. A
call at `F.size` or above is a marker or a runtime procedure, not a function of `F`.

It holds of the consumed program of any accepted `ArrayNative.consumeAll` over a program the scoped
gate admits (`consumedFromFir_of_consumeAll`), at every layout, uniqueness table and flag:
`Cfg.Rc.generate` lowers the owned body, whose erasure is the `Fir` body
(`lowerFunction_from`), and `consume` keeps an instruction, or replaces it by an argument binding
or by a call of a runtime procedure, numbered at `P.base.size` or above (`consume_out`). The cells
compile is the instance `consumedFromFir_of_admission`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc.Array (ElemKind)

/-- Every call, tail call and primitive of a function of the consumed program comes from the
`Fir` body of the same function. A call of a runtime procedure or marker (id `≥ F.size`) is
excepted. -/
def ConsumedFromFir (F : Fir.Program) (consumed : Cfg.Program) : Prop :=
  ∀ f cfd ffd, consumed.fun? f = some cfd → F.fun? f = some ffd → ∀ b ∈ cfd.blocks,
    (∀ x g as, Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body → g < F.size →
      g ∈ Raw.calleesCode ffd.body) ∧
    (∀ g as, b.term = .tcall g as → g < F.size → g ∈ Raw.calleesCode ffd.body) ∧
    (∀ x op as, Cfg.Instr.bind x (.fir (.prim op as)) ∈ b.body →
      HasBind ffd.body x (.prim op as))

/-! ## The runtime procedures are numbered after the source functions -/

section ids
variable (l : Layout)

theorem sourceCount_le_arrBase : l.sourceCount ≤ ArrayNative.arrBase l := by
  simp only [ArrayNative.arrBase, Layout.init, Layout.incProc]
  omega

theorem sourceCount_le_freeLeafId : l.sourceCount ≤ ArrayNative.freeLeafId l := by
  have := sourceCount_le_arrBase l
  simp only [ArrayNative.freeLeafId]
  omega

theorem sourceCount_le_ensureUniqId (k : ElemKind) :
    l.sourceCount ≤ ArrayUniq.ensureUniqId l k := by
  simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, Layout.init, Layout.incProc]
  omega

theorem sourceCount_le_setUniqId (k : ElemKind) : l.sourceCount ≤ ArrayUniq.setUniqId l k := by
  simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, Layout.init, Layout.incProc]
  omega

theorem sourceCount_le_pushUniqId {k : ElemKind} {g : Nat}
    (h : ArrayNative.pushUniqId l k = some g) : l.sourceCount ≤ g := by
  have := sourceCount_le_arrBase l
  cases k with
  | boxed => cases h
  | packed pw =>
    simp only [ArrayNative.pushUniqId, Option.some.injEq] at h
    subst h
    simp only [ArrayNative.pushUniqWrapId]
    omega

theorem sourceCount_le_arrStaticOpId {k : ElemKind} {op : Src.ArrOp} {nc : Bool} {g : Nat}
    (h : ArrayNative.arrStaticOpId l k op nc = some g) : l.sourceCount ≤ g := by
  have := sourceCount_le_arrBase l
  unfold ArrayNative.arrStaticOpId at h
  repeat' split at h
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
       simp only [ArrayNative.arrOpWrapperId, ArrayNative.arrPackedWrapperId,
         ArrayNative.arrPackedWrapperBase]
       omega)
    | (simp only [Option.some.injEq] at h
       subst h
       simp only [ArrayNative.arrOpWrapperId, ArrayNative.toLimbsId, ArrayNative.ofLimbsId]
       omega)
    | cases h

theorem sourceCount_le_reuseWrappers (i : Nat) :
    l.sourceCount ≤ ArrayNative.arrResetWrapper l i ∧
      l.sourceCount ≤ ArrayNative.arrResetUWrapper l i ∧
      l.sourceCount ≤ ArrayNative.arrReuseWrapper l i ∧
      l.sourceCount ≤ ArrayNative.arrReuseUWrapper l i := by
  have := sourceCount_le_arrBase l
  simp only [ArrayNative.arrResetWrapper, ArrayNative.arrResetUWrapper,
    ArrayNative.arrReuseWrapper, ArrayNative.arrReuseUWrapper, ArrayNative.arrReuseBase]
  omega

end ids

/-! ## What `consume` emits -/

/-- What `consume` emits for the instruction `i`: `i` itself, an argument binding, or a call of a
function numbered at `n` or above. -/
def ConsumeOut (n : Nat) (i out : Instr) : Prop :=
  out = i ∨ (∃ x a, out = .bind x (.fir (.arg a))) ∨
    ∃ x g as, out = .bind x (.fir (.call g as)) ∧ n ≤ g

theorem consume_out {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat} {i out : Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consume P l L f i uniqSets allowReuse natCells = .ok out) :
    ConsumeOut l.sourceCount i out := by
  unfold ArrayNative.consume at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hres : reserved P.base.size i
  · simp only [hres, Bool.false_eq_true, ↓reduceIte] at h
    cases hreuse : isReuseOp P.base.size i
    · simp only [hreuse, Bool.false_eq_true, ↓reduceIte] at h
      cases hens : isEnsureUniqOp P.base.size i
      · simp only [hens, Bool.false_eq_true, ↓reduceIte] at h
        repeat' split at h
        all_goals try (cases h; done)
        all_goals try (simp only [Except.ok.injEq] at h; subst h)
        all_goals try exact Or.inl rfl
        all_goals refine Or.inr (Or.inr ⟨_, _, _, rfl, ?_⟩)
        all_goals try (simp only [Layout.allocWrapper]; omega)
        rename_i heq _
        split at heq
        · simp only [Option.some.injEq] at heq
          subst heq
          exact sourceCount_le_setUniqId l _
        · split at heq
          · exact sourceCount_le_pushUniqId l heq
          · exact sourceCount_le_arrStaticOpId l heq
      · simp only [hens, ↓reduceIte] at h
        repeat' split at h
        all_goals try (cases h; done)
        all_goals (simp only [Except.ok.injEq] at h; subst h)
        exact Or.inr (Or.inr ⟨_, _, _, rfl, sourceCount_le_ensureUniqId l _⟩)
    · simp only [hreuse, ↓reduceIte] at h
      repeat' split at h
      all_goals try (cases h; done)
      all_goals try (simp only [Except.ok.injEq] at h; subst h)
      all_goals refine Or.inr (Or.inr ⟨_, _, _, rfl, ?_⟩)
      all_goals try (split <;> simp only [ArrayNative.arrResetWrapper, ArrayNative.arrResetUWrapper,
        ArrayNative.arrReuseWrapper, ArrayNative.arrReuseUWrapper, ArrayNative.arrReuseBase,
        ArrayNative.arrBase, Layout.init, Layout.incProc] <;> omega)
      all_goals (simp only [ArrayNative.arrResetWrapper, ArrayNative.arrResetUWrapper,
        ArrayNative.arrReuseWrapper, ArrayNative.arrReuseUWrapper, ArrayNative.arrReuseBase,
        ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
  · simp only [hres, ↓reduceIte] at h
    repeat' split at h
    all_goals try (cases h; done)
    all_goals try (simp only [Except.ok.injEq] at h; subst h)
    all_goals try exact Or.inl rfl
    all_goals try exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    all_goals exact Or.inr (Or.inr ⟨_, _, _, rfl, sourceCount_le_freeLeafId l⟩)

/-! ## `consumeAll` -/

theorem mapM_ok_mem {α β ε : Type} {g : α → Except ε β} {l : List α} {r : List β}
    (h : l.mapM g = .ok r) {y : β} (hy : y ∈ r) : ∃ x ∈ l, g x = .ok y := by
  obtain ⟨hlen, each⟩ := Rt.Proof.except_mapM h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
  have hjl : j < l.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨y', hg, hy'⟩ := each (List.getElem?_eq_getElem hjl)
  rw [hj] at hy'
  cases hy'
  exact ⟨_, List.getElem_mem hjl, hg⟩

theorem consumeFunction_block {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat}
    {fd act : Cfg.Fun} {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeFunction P l L f fd uniqSets allowReuse natCells = .ok act)
    {b : Block} (hb : b ∈ act.blocks) :
    ∃ b0 ∈ fd.blocks, b.term = b0.term ∧ ∀ i ∈ b.body, ∃ i0 ∈ b0.body,
      ArrayNative.consume P l L f i0 uniqSets allowReuse natCells = .ok i := by
  unfold ArrayNative.consumeFunction at h
  cases hbs : fd.blocks.mapM (fun b => do
      let body ← b.body.mapM (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells)
      pure { b with body }) with
  | error e => rw [hbs] at h; cases h
  | ok blocks =>
    rw [hbs] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst act
    obtain ⟨b0, hb0, hc⟩ := mapM_ok_mem hbs hb
    refine ⟨b0, hb0, ?_⟩
    cases hm : b0.body.mapM (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells) with
    | error e => rw [hm] at hc; cases hc
    | ok body =>
      simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hc
      subst hc
      exact ⟨rfl, fun i hi => mapM_ok_mem hm hi⟩

private theorem mem_of_get?_foldl {α : Type} (xs : List (Nat × α)) (m : Src.NatMap α)
    (k : Nat) (v : α)
    (h : (xs.foldl (fun acc (p : Nat × α) => acc.insert p.1 p.2) m).get? k = some v) :
    (k, v) ∈ xs ∨ m.get? k = some v := by
  induction xs generalizing m with
  | nil => exact Or.inr h
  | cons p rest ih =>
    rcases ih (m.insert p.1 p.2) h with hmem | hins
    · exact Or.inl (List.mem_cons_of_mem _ hmem)
    · by_cases heq : k = p.1
      · subst heq
        rw [Src.NatMap.get?_insert_self] at hins
        cases hins
        exact Or.inl List.mem_cons_self
      · rw [Src.NatMap.get?_insert_ne m p.2 heq] at hins
        exact Or.inr hins

theorem consumeAll_fun {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse natCells = .ok pairs) {f : Nat}
    {cfd : Cfg.Fun} (hf : (consumed P pairs).fun? f = some cfd) :
    ∃ orig, P.base.fun? f = some orig ∧
      ArrayNative.consumeFunction P (layoutOf P) L f orig uniqSets allowReuse natCells = .ok cfd := by
  have hmem : (f, cfd) ∈ pairs := by
    rcases mem_of_get?_foldl pairs .leaf f cfd hf with hm | hl
    · exact hm
    · simp [Src.NatMap.get?] at hl
  unfold ArrayNative.consumeAll at h
  obtain ⟨f', _, hf'⟩ := mapM_ok_mem h hmem
  cases hfd : P.base.fun? f' with
  | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at hf'
  | some orig =>
    simp only [hfd] at hf'
    cases hc : ArrayNative.consumeFunction P (layoutOf P) L f' orig uniqSets allowReuse natCells with
    | error e =>
      have hc' : ArrayNative.consumeFunction P
          ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩ L f' orig uniqSets allowReuse
          natCells = .error e := hc
      simp [hc', bind, Except.bind] at hf'
    | ok act =>
      have hc' : ArrayNative.consumeFunction P
          ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩ L f' orig uniqSets allowReuse
          natCells = .ok act := hc
      simp only [hc', bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hf'
      obtain ⟨rfl, rfl⟩ := hf'
      exact ⟨orig, hfd, hc⟩

/-! ## The bridge -/

/-- **The consumed program's calls, tail calls and primitives come from `F`**, for any accepted
`consumeAll` over a program the scoped gate admits. -/
theorem consumedFromFir_of_consumeAll {nc : Bool} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {L : Raw.ArrLayout} {uniqSets : ArrayUniq.ProgramUniqSets}
    {allowReuse natCells : Bool} {pairs : List (Nat × Cfg.Fun)}
    (gate : checkScopedProgramN nc F bodies P borrows uniqs = true)
    (consuming : ArrayNative.consumeAll P L uniqSets allowReuse natCells = .ok pairs) :
    ConsumedFromFir F (consumed P pairs) := by
  intro f cfd ffd hcf hff b hb
  obtain ⟨orig, horig, hcons⟩ := consumeAll_fun consuming hcf
  have hgen := checkScopedProgramN_generate gate
  have hsize : P.base.size = F.size := generate_size hgen
  have hlt : f < F.size := checkScopedProgramN_dense gate hff
  obtain ⟨fd', _, hfd', _, source, body, hs, hbody, hlow, _, _⟩ := generate_entry hgen hlt
  rw [horig] at hfd'
  cases hfd'
  rw [hff] at hs
  cases hs
  obtain ⟨-, -, hbc, -, -⟩ := checkScopedProgramN_ownedParts gate
  obtain ⟨body', hb', herase, -⟩ := hbc f ffd hlt hff
  rw [hbody] at hb'
  cases hb'
  obtain ⟨b0, hb0, hterm, hins⟩ := consumeFunction_block hcons hb
  subst hlow
  have hl := lowerFunction_from F.size f ffd body F.ctors b0 hb0
  rw [herase] at hl
  have hcount : (layoutOf P).sourceCount = F.size := hsize
  refine ⟨?_, ?_, ?_⟩
  · intro x g as hm hg
    obtain ⟨i0, hi0, hci⟩ := hins _ hm
    rcases consume_out hci with e | ⟨_, _, e⟩ | ⟨_, g', _, e, hge⟩
    · subst e
      exact hl.1 x g as hi0 hg
    · cases e
    · simp only [Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.call.injEq] at e
      obtain ⟨-, rfl, -⟩ := e
      have hge' : F.size ≤ g := hcount ▸ hge
      exact absurd hg (Nat.not_lt.mpr hge')
  · intro g as ht _
    rw [hterm] at ht
    exact hl.2.1 g as ht
  · intro x op as hm
    obtain ⟨i0, hi0, hci⟩ := hins _ hm
    rcases consume_out hci with e | ⟨_, _, e⟩ | ⟨_, _, _, e, _⟩
    · subst e
      exact hl.2.2 x op as hi0
    · cases e
    · cases e

/-- **The bridge for a cells compile**: the consumed program of an admitted cells compile. -/
theorem consumedFromFir_of_admission {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : Rt.Rc.Array.ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat}
    {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    ConsumedFromFir F (consumed P pairs) :=
  consumedFromFir_of_consumeAll adm.scopedProgram adm.consuming

end IxCC.Cfg.Rc.Proof.Array.Cells
