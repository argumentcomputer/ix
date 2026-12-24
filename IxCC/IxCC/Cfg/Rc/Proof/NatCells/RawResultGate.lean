import IxCC.Cfg.Rc.Proof.NatCells.BigLitGate

/-! # The raw-result and layout-key checks as propositions

`NatCells.rawResultRefusal` read positively (`RawResultOk`): a call whose callee's result is raw
at 64 bits, bound to a tagged register, binds a register whose certified shape is below `2^63`.
`NatCells.layoutKeysRefusal` read positively: every register the layout gives a width is a
variable of its function. Both hold on every accepted `lowerFunctions`
(`lowerFunctions_rawResult`, `lowerFunctions_layoutKeys`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells

/-- The clause `rawResultRefusedInstr` checks at instruction `i` of `f`. -/
def RawResultOk (R : Rt.LowerRaw.RawTables) (L : Raw.ArrLayout) (f : Fir.FunId) :
    Cfg.Instr → Prop
  | .bind x (.fir (.call g _)) =>
    R.retWidth g = some .w64 → R.varWidth f x = none →
      ((L.cert.fn f).var x).le (.natLt (2 ^ 63)) = true
  | _ => True

section
variable {R : Rt.LowerRaw.RawTables} {L : Raw.ArrLayout} {f : Fir.FunId}

theorem rawResultRefusedInstr_sound {i : Cfg.Instr} (h : rawResultRefusedInstr R L f i = none) :
    RawResultOk R L f i := by
  obtain ⟨x, r⟩ := i
  cases r with
  | fir r =>
    cases r with
    | call g as =>
      simp only [rawResultRefusedInstr] at h
      simp only [RawResultOk]
      intro hg hx
      cases hle : ((L.cert.fn f).var x).le (.natLt (2 ^ 63))
      · simp [hg, hx, hle] at h
      · rfl
    | _ => simp [RawResultOk]
  | _ => simp [RawResultOk]

/-- **The raw-result check is sound**: when it refuses nothing, every instruction of every block
of every function of `P` satisfies `RawResultOk`. -/
theorem rawResultRefusal_sound {F : Fir.Program} {P : Cfg.Program}
    (h : rawResultRefusal F R L P = none) :
    ∀ f fd, P.fun? f = some fd → ∀ b ∈ fd.blocks, ∀ i ∈ b.body, RawResultOk R L f i := by
  intro f fd hP b hb i hi
  simp only [rawResultRefusal, List.findSome?_eq_none_iff] at h
  have hf := h (f, fd) (Src.NatMap.mem_toList hP)
  simp only [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at hf
  exact rawResultRefusedInstr_sound (hf b hb i hi)

end

/-- **The layout-key check is sound**: every register `L` gives a width in a function of `F` is
below the function's variable count. -/
theorem layoutKeysRefusal_sound {F : Fir.Program} {L : Raw.ArrLayout}
    (h : layoutKeysRefusal F L = none) :
    ∀ f fd, (f, fd) ∈ F.funs.toList → ∀ x w, (x, w) ∈ (L.vars.getD f .leaf).toList →
      x < fd.vars := by
  intro f fd hm x w hx
  simp only [layoutKeysRefusal, Option.map_eq_none_iff, List.find?_eq_none] at h
  have hf := h (f, fd) hm
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, decide_eq_true_eq] at hf
  exact hf (x, w) hx

/-- **The register-bound check is sound**: a register that `regShapes L` bounds below `2^64` is
so bounded by the certificate of `L`. -/
theorem regBoundRefusal_sound {F : Fir.Program} {L : Raw.ArrLayout}
    (h : regBoundRefusal F L = none) :
    ∀ f fd, (f, fd) ∈ F.funs.toList → ∀ y σ, (y, σ) ∈ (regShapes L f fd).toList →
      σ.le (.natLt (2 ^ 64)) = true → ((L.cert.fn f).var y).le (.natLt (2 ^ 64)) = true := by
  intro f fd hm y σ hy hσ
  simp only [regBoundRefusal, Option.map_eq_none_iff, List.find?_eq_none] at h
  have hf := h (f, fd) hm
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hf
  have hyσ := hf (y, σ) hy
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hyσ
  rcases hyσ with h1 | h1
  · rw [hσ] at h1
    cases h1
  · exact h1

/-- The clause `missingEntryRefusedInstr` checks at instruction `i` of `f`: the primitive whose
slow entry the lowering consults there has one. -/
def EntryOk (R : Rt.NatCells.CellTables) (f : Fir.FunId) (i : Cfg.Instr) : Prop :=
  ∀ op, consultedEntry R f i = some op → (R.slow.entry op).isSome = true

theorem missingEntryRefusedInstr_sound {R : Rt.NatCells.CellTables} {f : Fir.FunId}
    {i : Cfg.Instr} (h : missingEntryRefusedInstr R f i = none) : EntryOk R f i := by
  intro op hop
  unfold missingEntryRefusedInstr at h
  rw [hop] at h
  simp only [Option.bind_some] at h
  cases he : R.slow.entry op with
  | some _ => rfl
  | none =>
    rw [he] at h
    obtain ⟨x, r⟩ := i
    simp at h

/-- **The slow-entry check is sound**: outside the library, every instruction of every block of
every function of `P` has the slow entry its lowering consults. -/
theorem missingEntryRefusal_sound {F : Fir.Program} {R : Rt.NatCells.CellTables}
    {P : Cfg.Program} (h : missingEntryRefusal F R P = none) :
    ∀ f fd, P.fun? f = some fd → R.slow.library f = false → ∀ b ∈ fd.blocks, ∀ i ∈ b.body,
      EntryOk R f i := by
  intro f fd hP hlib b hb i hi
  simp only [missingEntryRefusal, List.findSome?_eq_none_iff] at h
  have hf := h (f, fd) (Src.NatMap.mem_toList hP)
  simp only [hlib, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff,
    List.findSome?_eq_none_iff] at hf
  exact missingEntryRefusedInstr_sound (hf b hb i hi)

theorem compareOp_of_compareOf {op : Lam.Prim} {c : Lir.Cond}
    (h : Rt.Lower.compareOf op = some c) :
    Rt.NatCells.compareOp c = op ∧ Rt.NatCells.isNatPrim op = true := by
  cases op <;> simp [Rt.Lower.compareOf] at h <;> subst h <;> exact ⟨rfl, rfl⟩

/-- **The slow-entry sites of a function**: on a function all of whose instructions satisfy
`EntryOk`, a `Nat` primitive read tagged and neither lowered raw nor folded (`primCells`), the
`natSucc` field of a tagged register not known to be an immediate (`projCells`), and a fused
comparison that is tag-tested (`blockCodeRaw`) each have their primitive's slow entry. -/
theorem entrySites_of_entryOk {R : Rt.NatCells.CellTables} {f : Fir.FunId} {fd : Cfg.Fun}
    (hok : ∀ b ∈ fd.blocks, ∀ i ∈ b.body, EntryOk R f i) :
    (∀ b ∈ fd.blocks, ∀ x op as, Cfg.Instr.bind x (.fir (.prim op as)) ∈ b.body →
      Rt.NatCells.isNatPrim op = true →
      (∀ a a', as = [a, a'] → (Rt.Lower.compareOf op).isSome = true →
        R.rawCompare f a a' = false) →
      R.rawNat64 f x op as = false → Rt.NatCells.litFold op as = none →
      (R.slow.entry op).isSome = true) ∧
    (∀ b ∈ fd.blocks, ∀ x y c i, Cfg.Instr.bind x (.proj y c i) ∈ b.body →
      R.base.known.natSucc = some c → R.varWidth f y = none → R.immVar f y = false →
      (R.slow.entry .natPred).isSome = true) ∧
    (∀ b ∈ fd.blocks, ∀ init c a a',
      Rt.Lower.fusable R.base (Rt.Lower.useCounts fd) b = some (init, c, a, a') →
      Rt.NatCells.fusedTested f R c a a' = true →
      (R.slow.entry (Rt.NatCells.compareOp c)).isSome = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb x op as hi hnp hcmp hraw hfold
    apply hok b hb _ hi op
    simp only [consultedEntry, hnp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · next c a a' hc =>
      rw [hcmp a a' rfl (by simp [hc])]
      rfl
    · simp [hraw, hfold]
  · intro b hb x y c i hi hs hw himm
    apply hok b hb _ hi .natPred
    simp [consultedEntry, hs, hw, himm]
  · intro b hb init c a a' hfu ht
    obtain ⟨x, op, _, _, hbody, hc, _⟩ := Rt.Proof.fusable_some hfu
    have hi : Cfg.Instr.bind x (.fir (.prim op [a, a'])) ∈ b.body := by
      rw [hbody]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    obtain ⟨hop, hnp⟩ := compareOp_of_compareOf hc
    rw [hop]
    simp only [Rt.NatCells.fusedTested, Bool.and_eq_true, Bool.not_eq_true'] at ht
    apply hok b hb _ hi op
    simp only [consultedEntry, hnp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc, ht.1]

/-- **A cells compile passed the raw-result check** under the tables it lowers with. -/
theorem lowerFunctions_rawResultOk {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    ∀ f fd, consumed.fun? f = some fd → ∀ b ∈ fd.blocks, ∀ i ∈ b.body,
      RawResultOk (lowerTables F l arrL W consumed slow).toRawTables arrL f i := by
  apply rawResultRefusal_sound (F := F)
  unfold lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : rawResultRefusal F (lowerTables F l arrL W consumed slow).toRawTables arrL
      consumed with
  | none => rfl
  | some why =>
    exfalso
    simp only [lowerTables] at hr
    simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals simp_all

/-- **A raw 64-bit call result bound tagged is certified below `2^63`** on an accepted
`lowerFunctions`: the certificate's shape of the destination. -/
theorem lowerFunctions_rawResult {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    ∀ (f x g : Nat) (as : List Fir.Arg) (fd : Cfg.Fun) (b : Cfg.Block),
      consumed.fun? f = some fd → b ∈ fd.blocks →
      Cfg.Instr.bind x (.fir (.call g as)) ∈ b.body →
      (lowerTables F l arrL W consumed slow).retWidth g = some .w64 →
      (lowerTables F l arrL W consumed slow).varWidth f x = none →
      ((arrL.cert.fn f).var x).le (.natLt (2 ^ 63)) = true :=
  fun f _ _ _ fd b hP hb hi => lowerFunctions_rawResultOk h f fd hP b hb _ hi

/-- **A cells compile passed the packed-store check** (`WordDefs.checkPackedStores`) at the layout
and word-defined registers it lowers with. -/
theorem lowerFunctions_packedStores {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    WordDefs.checkPackedStores F arrL W = true := by
  unfold WordDefs.checkPackedStores
  unfold lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : WordDefs.packedStoreRefusal F arrL W with
  | none => rfl
  | some p =>
    exfalso
    simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals simp_all

/-- **A cells compile passed the packed-`toList` check** (`ArrayNative.packedToListRefusal`) at the
layout it lowers with. -/
theorem lowerFunctions_packedToList {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    ArrayNative.packedToListRefusal F arrL = none := by
  unfold lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : ArrayNative.packedToListRefusal F arrL with
  | none => rfl
  | some p =>
    exfalso
    simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals simp_all

/-- **A cells compile passed the map check**: its function table and the layout's register maps
are tries `insert` builds, as `Src.NatMap.invB` decides. -/
theorem lowerFunctions_mapInv {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    Src.NatMap.invB F.funs = true ∧ Src.NatMap.invNestedB arrL.vars = true := by
  have hr : mapInvRefusal F arrL = none := by
    unfold lowerFunctions at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hr : mapInvRefusal F arrL with
    | none => rfl
    | some why =>
      exfalso
      simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
      repeat' split at h
      all_goals simp_all
  unfold mapInvRefusal at hr
  cases hb : (Src.NatMap.invB F.funs && Src.NatMap.invNestedB arrL.vars)
  · simp [hb] at hr
  · exact Bool.and_eq_true .. |>.mp hb

/-- **A cells compile passed the layout-key check**: every register the layout gives a width is
a variable of its function. -/
theorem lowerFunctions_layoutKeys {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    ∀ f fd, (f, fd) ∈ F.funs.toList → ∀ x w, (x, w) ∈ (arrL.vars.getD f .leaf).toList →
      x < fd.vars := by
  apply layoutKeysRefusal_sound
  unfold lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : layoutKeysRefusal F arrL with
  | none => rfl
  | some why =>
    exfalso
    simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals simp_all

/-- **A cells compile passed the register-bound check**: a register that `regShapes arrL` bounds
below `2^64` is so bounded by the certificate. -/
theorem lowerFunctions_regBound {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    ∀ f fd, (f, fd) ∈ F.funs.toList → ∀ y σ, (y, σ) ∈ (regShapes arrL f fd).toList →
      σ.le (.natLt (2 ^ 64)) = true → ((arrL.cert.fn f).var y).le (.natLt (2 ^ 64)) = true := by
  apply regBoundRefusal_sound
  unfold lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : regBoundRefusal F arrL with
  | none => rfl
  | some why =>
    exfalso
    simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals simp_all

/-- **A cells compile has every slow entry its lowering consults** outside the library, under the
tables it lowers with. -/
theorem lowerFunctions_entryAt {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    ∀ f fd, consumed.fun? f = some fd →
      (lowerTables F l arrL W consumed slow).slow.library f = false → ∀ b ∈ fd.blocks,
      ∀ i ∈ b.body, EntryOk (lowerTables F l arrL W consumed slow) f i := by
  apply missingEntryRefusal_sound (F := F)
  unfold lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hr : missingEntryRefusal F (lowerTables F l arrL W consumed slow) consumed with
  | none => rfl
  | some why =>
    exfalso
    simp only [lowerTables] at hr
    simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals simp_all

/-- **The slow-entry sites of a cells compile**, outside the library, under the tables it lowers
with. -/
theorem lowerFunctions_entrySites {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) (f : Fir.FunId)
    (fd : Cfg.Fun) (hP : consumed.fun? f = some fd)
    (hlib : (lowerTables F l arrL W consumed slow).slow.library f = false) :
    let R := lowerTables F l arrL W consumed slow
    (∀ b ∈ fd.blocks, ∀ x op as, Cfg.Instr.bind x (.fir (.prim op as)) ∈ b.body →
      Rt.NatCells.isNatPrim op = true →
      (∀ a a', as = [a, a'] → (Rt.Lower.compareOf op).isSome = true →
        R.rawCompare f a a' = false) →
      R.rawNat64 f x op as = false → Rt.NatCells.litFold op as = none →
      (R.slow.entry op).isSome = true) ∧
    (∀ b ∈ fd.blocks, ∀ x y c i, Cfg.Instr.bind x (.proj y c i) ∈ b.body →
      R.base.known.natSucc = some c → R.varWidth f y = none → R.immVar f y = false →
      (R.slow.entry .natPred).isSome = true) ∧
    (∀ b ∈ fd.blocks, ∀ init c a a',
      Rt.Lower.fusable R.base (Rt.Lower.useCounts fd) b = some (init, c, a, a') →
      Rt.NatCells.fusedTested f R c a a' = true →
      (R.slow.entry (Rt.NatCells.compareOp c)).isSome = true) :=
  entrySites_of_entryOk (lowerFunctions_entryAt h f fd hP hlib)

end IxCC.Cfg.Rc.NatCells
