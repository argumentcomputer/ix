import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables
import IxCC.Cfg.Rc.Proof.Array.CellsConsumed
import IxCC.Cfg.Rc.Proof.Language

/-! # The per-function facts of an admitted cells compile (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`CellsAdmission.funFacts`: an admitted cells compile (`CellsAdmission`) has the per-function
facts `CellsFunFacts` the step lemmas read, field by field:

* `defs`, `funOk`, `boxOk`, `boxTerm`: the checks `NatCells.lowerFunctions` runs on the consumed
  program (`programDefsNodup`, `checkWordDefs`, `wordBoxingRefusal`);
* `supply`: the consumed function keeps the variable supply of the function `generate` lowered
  from the source, which counts the source's variables and the reset slots of its body;
* `immT`, `paramWidths`, `retWidth`: lookups in `NatCells.cellTables`, whose immediate registers
  are read off `NatMap.ofList` of the consumed program's functions (a map `insert` built);
* `keepsVar`, `keepsRet`: the filter of `NatCells.cellsLayout`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Src (NatMap)

/-! ## Maps built by `insert` -/

/-- A map built from a list by `insert` is a trie `insert` built. -/
theorem natMap_inv_ofList {α : Type} (xs : List (Nat × α)) : Src.NatMap.Inv (NatMap.ofList xs) := by
  unfold NatMap.ofList
  suffices h : ∀ (ys : List (Nat × α)) (m : NatMap α), Src.NatMap.Inv m →
      Src.NatMap.Inv (ys.foldl (fun m (k, x) => m.insert k x) m) from
    h xs .leaf Src.NatMap.inv_leaf
  intro ys
  induction ys with
  | nil => exact fun _ h => h
  | cons p ys ih =>
    intro m h
    obtain ⟨k, x⟩ := p
    exact ih _ (Src.NatMap.inv_insert h k x)

/-! ## The consumed program -/

theorem cellsConsumeAll_length {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse natCells = .ok pairs) :
    pairs.length = P.base.size := by
  simpa [ArrayNative.consumeAll] using (Rt.Proof.except_mapM h).1

theorem cellsConsumeAll_pair {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse natCells = .ok pairs) {f : Nat}
    (hf : f < P.base.size) :
    ∃ original actual,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) L f original uniqSets allowReuse natCells =
        .ok actual ∧
      pairs[f]? = some (f, actual) := by
  obtain ⟨pair, hp, hi⟩ := (Rt.Proof.except_mapM h).2 (j := f) (x := f) (by simp [hf])
  cases hfd : P.base.fun? f with
  | none => rw [hfd] at hp; cases hp
  | some orig =>
    simp only [hfd] at hp
    have hl_eq : (ArrayNative.consumeFunction P
        { sourceCount := P.base.size, ctors := P.base.ctors.filter (fun c => c.arity > 0) } L f
          orig uniqSets allowReuse natCells) =
        ArrayNative.consumeFunction P (layoutOf P) L f orig uniqSets allowReuse natCells := rfl
    rw [hl_eq] at hp
    cases hl : ArrayNative.consumeFunction P (layoutOf P) L f orig uniqSets allowReuse natCells with
    | error _ => rw [hl] at hp; cases hp
    | ok act =>
      rw [hl] at hp
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp
      subst pair
      exact ⟨orig, act, rfl, hl, hi⟩

theorem cellsConsumeAll_keys {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse natCells = .ok pairs) :
    pairs.map Prod.fst = List.range P.base.size := by
  have hlen := cellsConsumeAll_length h
  apply List.ext_getElem?
  intro i
  by_cases hi : i < P.base.size
  · obtain ⟨_, _, _, _, hget⟩ := cellsConsumeAll_pair h hi
    simp [List.getElem?_map, hget, hi]
  · have hp : pairs[i]? = none := List.getElem?_eq_none (by omega)
    simp [List.getElem?_map, hp, hi]

/-- Every source function below `P.base.size` has its consumed function. -/
theorem cellsConsumeAll_entry {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse natCells = .ok pairs) {f : Nat}
    (hf : f < P.base.size) :
    ∃ original actual,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) L f original uniqSets allowReuse natCells =
        .ok actual ∧
      (consumed P pairs).fun? f = some actual := by
  obtain ⟨orig, act, hs, hc, hp⟩ := cellsConsumeAll_pair h hf
  exact ⟨orig, act, hs, hc,
    Src.NatMap.get?_ofList (by rw [cellsConsumeAll_keys h]; exact List.nodup_range)
      (List.mem_of_getElem? hp)⟩

/-- Consuming a function keeps its variable supply and its parameters. -/
theorem consumeFunction_vars_params {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat}
    {original actual : Cfg.Fun} {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeFunction P l L f original uniqSets allowReuse natCells = .ok actual) :
    actual.vars = original.vars ∧ actual.params = original.params := by
  unfold ArrayNative.consumeFunction at h
  cases hb : original.blocks.mapM (fun b => do
      let body ← b.body.mapM (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells)
      pure { b with body }) with
  | error e => rw [hb] at h; cases h
  | ok blocks =>
    rw [hb] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst actual
    obtain ⟨hlen, each⟩ := Rt.Proof.except_mapM hb
    refine ⟨rfl, ?_⟩
    simp only [Cfg.Fun.params]
    cases ho : original.blocks with
    | nil =>
      rw [ho] at hlen
      have hnil : blocks = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      rw [hnil]
    | cons b0 rest =>
      obtain ⟨y, hy, hi⟩ := each (j := 0) (x := b0) (by simp [ho])
      cases hm : b0.body.mapM
          (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells) with
      | error e => simp [hm, bind, Except.bind] at hy
      | ok body =>
        simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hy
        subst y
        rw [List.head?_eq_getElem?, hi]
        rfl

/-- `NatCells.lowerFunctions` refuses a consumed program with a register defined twice. -/
theorem lowerFunctions_defsNodup {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : NatCells.lowerFunctions F l arrL W consumed slow n = .ok fs) :
    WordDefs.programDefsNodup consumed = true := by
  unfold NatCells.lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hc : WordDefs.programDefsNodup consumed
  · exfalso
    simp only [hc, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals simp_all
  · rfl

/-! ## Lookups in the cell tables -/

theorem cellTables_immVar {l : Native.Layout} {L : Raw.ArrLayout} {consumed : Cfg.Program}
    {slow : Rt.NatCells.NatSlow} {bounded bounded63 : NatMap Src.NatSet} {f : Nat} {fd : Cfg.Fun}
    (hinv : Src.NatMap.Inv consumed.funs) (hf : consumed.fun? f = some fd) (y : Nat) :
    (NatCells.cellTables l L consumed slow bounded bounded63).immVar f y =
      (Rt.NatCells.immVarsOf
        ((NatCells.cellTables l L consumed slow bounded bounded63).varWidth f) fd
        (NatCells.cellTables l L consumed slow bounded bounded63).wrapSizeId).contains y := by
  have hl := ofList_map_toList_get? hinv (G := fun (f, fd) =>
      (f, Rt.NatCells.immVarsOf ((ArrayNative.rawTables l L consumed).varWidth f) fd
        (some (ArrayNative.arrOpWrapperId l 2))))
    (fun _ => rfl) hf
  simp only [NatCells.cellTables, Src.NatMap.getD]
  rw [hl]
  rfl

theorem cellTables_paramWidths_lt {l : Native.Layout} {L : Raw.ArrLayout}
    {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow}
    {bounded bounded63 : NatMap Src.NatSet}
    {g : Nat} {fd : Cfg.Fun} (hg : g < l.sourceCount) (hfd : consumed.fun? g = some fd) :
    (NatCells.cellTables l L consumed slow bounded bounded63).paramWidths g 0 =
      fd.params.map (L.varWidth g) := by
  simp only [NatCells.cellTables, ArrayNative.rawTables, hg, ↓reduceIte, hfd]
  cases hb : fd.blocks with
  | nil => simp [Cfg.Fun.params, hb]
  | cons b bs => simp [Cfg.Fun.params, hb]

theorem cellTables_retWidth_lt {l : Native.Layout} {L : Raw.ArrLayout}
    {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow}
    {bounded bounded63 : NatMap Src.NatSet}
    {g : Nat} (hg : g < l.sourceCount) :
    (NatCells.cellTables l L consumed slow bounded bounded63).retWidth g = L.retWidth g := by
  simp only [NatCells.cellTables, ArrayNative.rawTables, hg, ↓reduceIte]

/-! ## The facts -/

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : Rt.Rc.Array.ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func}

/-- The consumed function of a source function is `generate`'s lowering of it, consumed: its
parameters are the source's and its supply counts the source's variables. -/
theorem CellsAdmission.consumed_source
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {f : Nat} {sfd : Fir.Fun} (hsfd : F.fun? f = some sfd) :
    ∃ fd body, (consumed P pairs).fun? f = some fd ∧ bodies.get? f = some body ∧
      f < P.base.size ∧ fd.params = sfd.params.map (·.1) ∧
      fd.vars = sfd.vars + Own.Plain.slotBound body + actionCount body := by
  have hgen := checkScopedProgramN_generate adm.scopedProgram
  have hlt : f < F.size := checkScopedProgramN_dense adm.scopedProgram hsfd
  have hsize : P.base.size = F.size := generate_size hgen
  have hltP : f < P.base.size := by rw [hsize]; exact hlt
  obtain ⟨orig, fd, horig, hcons, hfd⟩ := cellsConsumeAll_entry adm.consuming hltP
  obtain ⟨fd', _, hfd', _, source, body, hs, hbody, hlow, _, _⟩ := generate_entry hgen hlt
  have es : sfd = source := Option.some.inj (hsfd.symm.trans hs)
  subst es
  have eo : orig = fd' := Option.some.inj (horig.symm.trans hfd')
  subst eo
  obtain ⟨hv, hp⟩ := consumeFunction_vars_params hcons
  refine ⟨fd, body, hfd, hbody, hltP, ?_, ?_⟩
  · rw [hp, hlow]
    exact lowerFunction_params F.size f sfd body F.ctors
  · rw [hv, hlow]
    rfl

/-- **The per-function facts of an admitted cells compile.** -/
theorem CellsAdmission.funFacts
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    CellsFunFacts F bodies P pairs slow where
  defs := fun _ _ hf hfd =>
    WordDefs.defsNodup_instrDefs
      (WordDefs.programDefsNodup_fun (lowerFunctions_defsNodup adm.lowering) hf hfd)
  supply := by
    intro f sfd fd hsfd hfd
    obtain ⟨fd', body, hfd', hbody, -, -, hvars⟩ := adm.consumed_source hsfd
    rw [hfd] at hfd'
    cases hfd'
    rw [funcFirst_eq hbody]
    unfold Rt.Proof.supOf
    omega
  immT := by
    intro f fd hfd y
    rw [cellsTablesOf_eq]
    exact cellTables_immVar (natMap_inv_ofList pairs) hfd y
  funOk := fun f fd hf hfd =>
    (NatCells.WordLits.checkWordDefs_sound adm.wordDefs.1).funs f fd hf hfd
  paramWidths := by
    intro g sfd hsfd
    obtain ⟨fd, -, hfd, -, hlt, hparams, -⟩ := adm.consumed_source hsfd
    rw [cellsTablesOf_eq, cellTables_paramWidths_lt (l := layoutOf P) hlt hfd, hparams]
  retWidth := by
    intro g hg
    rw [cellsTablesOf_eq]
    exact cellTables_retWidth_lt (l := layoutOf P) hg
  keepsVar := cells_keepsVar
  keepsRet := by
    intro f w hw
    simp only [cellsL] at hw
    exact cellsLayout_retWidth hw
  boxOk := fun f fd sfd hf hfd hsfd b hb i hi =>
    (NatCells.wordBoxingRefusal_sound adm.wordDefs.2 f hf fd sfd hfd hsfd b hb).1 i hi
  boxTerm := fun f fd sfd hf hfd hsfd b hb =>
    (NatCells.wordBoxingRefusal_sound adm.wordDefs.2 f hf fd sfd hfd hsfd b hb).2

end

end IxCC.Cfg.Rc.Proof.Array.Cells
