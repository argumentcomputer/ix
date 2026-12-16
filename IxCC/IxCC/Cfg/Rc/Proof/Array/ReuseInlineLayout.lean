import IxCC.Cfg.Rc.Proof.Array.Inline
import IxCC.Cfg.Rc.Proof.InlineReuseSites

/-! # Block Layout, Chunk Cursor, & Size Monotonicity for `ArrayInline.inlineReuseProgram`

Provides:
* `ArrReuseRuntimeFuncs`: runtime lookup contract for `arrReuseProcs` (`arrIsUniqueProc`,
  `arrResetWrapper`, `arrResetUWrapper`, `arrReuseWrapper`, `arrReuseUWrapper`), `l.incProc`,
  `l.decProc` (`Gen.decArr`), and `l.allocProc`.
* `ReuseChunkAt` / `ReuseChunkPos`: exact suffix-cursor invariant between `F` and
  `ArrayInline.inlineReuseFunc l F`, mirroring `Inline.ChunkPos`.
* `classifyReuse_eq_*` & `classifyReusePair_eq_*` inversion lemmas.
* `inlineReuseFunc_size_ge` & `fuelFor_inlineCore_le_inline`: proving `inlineReuseProgram`
  monotonically increases `Lir.Program.size`, so `Lir.fuelFor (inlineCoreProgram l raw) k ≤
  Lir.fuelFor (inlineProgram l raw) k`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.ArrayInline

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative
open IxCC.Cfg.Rc.Inline (cellAddr ctxAddr mkFieldStores mkShellStores mkDeadLoads mkDeadDecs
  deadFields argsContainVReg relabelEdge relabelTerm freshBase AgreeBelow
  stmt_le_maxVReg term_le_maxVReg call_args_lt_freshBase
  argMax argsMax stmtMax termMax edgeMax le_argMax le_argsMax le_stmtMax le_termMax le_edgeMax
  vreg_le_argMax mem_le_argsMax mem_le_maxList)

/-! ## Runtime contract for `inlineReuseProgram` -/

structure ArrReuseRuntimeFuncs (l : Layout) (p : Lir.Program) : Prop where
  incProc : p.funcs[l.incProc]? = some Rt.Rc.Procs.inc
  decProc : p.funcs[l.decProc]? = some Rt.Rc.Gen.decArr
  allocProc : ∀ i c, l.ctors[i]? = some c →
    p.funcs[l.allocProc i]? = some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag))
  isUniqueProc : p.funcs[arrIsUniqueProc l]? = some Rt.Rc.Gen.isUnique
  resetWrap : ∀ i c cls, l.ctors[i]? = some c →
    (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? = some cls →
    p.funcs[arrResetWrapper l i]? =
      some (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc
        (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls)
  resetUWrap : ∀ i c cls, l.ctors[i]? = some c →
    (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? = some cls →
    p.funcs[arrResetUWrapper l i]? =
      some (mkResetUWrapper l.decProc (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls)
  reuseWrap : ∀ i c cls, l.ctors[i]? = some c →
    (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? = some cls →
    p.funcs[arrReuseWrapper l i]? =
      some (mkReuseWrapper (l.allocProc i) (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls)
  reuseUWrap : ∀ i c cls, l.ctors[i]? = some c →
    (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? = some cls →
    p.funcs[arrReuseUWrapper l i]? =
      some (mkReuseUWrapper (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls)
  sourceBound : l.sourceCount ≤ p.funcs.size

theorem ArrReuseRuntimeFuncs.of_inlineCore {l : Layout} {p : Lir.Program}
    (hr : ArrReuseRuntimeFuncs l p) :
    ArrReuseRuntimeFuncs l (inlineCoreProgram l p) where
  incProc := by
    rw [inlineCoreProgram_get_ge l p (by simp [Layout.incProc]; omega)]; exact hr.incProc
  decProc := by
    rw [inlineCoreProgram_get_ge l p (by simp [Layout.decProc, Layout.incProc]; omega)]; exact hr.decProc
  allocProc := fun i c hc => by
    rw [inlineCoreProgram_get_ge l p (by simp [Layout.allocProc, Layout.incProc]; omega)]
    exact hr.allocProc i c hc
  isUniqueProc := by
    rw [inlineCoreProgram_get_ge l p (by simp [arrIsUniqueProc, arrReuseBase, arrBase, Layout.init, Layout.incProc]; omega)]
    exact hr.isUniqueProc
  resetWrap := fun i c cls hc hcls => by
    rw [inlineCoreProgram_get_ge l p (by simp [arrResetWrapper, arrReuseBase, arrBase, Layout.init, Layout.incProc]; omega)]
    exact hr.resetWrap i c cls hc hcls
  resetUWrap := fun i c cls hc hcls => by
    rw [inlineCoreProgram_get_ge l p (by simp [arrResetUWrapper, arrReuseBase, arrBase, Layout.init, Layout.incProc]; omega)]
    exact hr.resetUWrap i c cls hc hcls
  reuseWrap := fun i c cls hc hcls => by
    rw [inlineCoreProgram_get_ge l p (by simp [arrReuseWrapper, arrReuseBase, arrBase, Layout.init, Layout.incProc]; omega)]
    exact hr.reuseWrap i c cls hc hcls
  reuseUWrap := fun i c cls hc hcls => by
    rw [inlineCoreProgram_get_ge l p (by simp [arrReuseUWrapper, arrReuseBase, arrBase, Layout.init, Layout.incProc]; omega)]
    exact hr.reuseUWrap i c cls hc hcls
  sourceBound := by rw [inlineCoreProgram_funcs_size]; exact hr.sourceBound

theorem inlineReuseProgram_decProc (l : Layout) (p : Lir.Program) (hr : ArrReuseRuntimeFuncs l p) :
    (inlineReuseProgram l p).funcs[l.decProc]? = some Rt.Rc.Gen.decArr := by
  rw [inlineReuseProgram_get_ge l p (by simp [Layout.decProc, Layout.incProc]; omega)]; exact hr.decProc

theorem inlineReuseProgram_resetWrap (l : Layout) (p : Lir.Program) (hr : ArrReuseRuntimeFuncs l p)
    {i : Nat} {c : Lam.CtorInfo} {cls : Nat}
    (hc : l.ctors[i]? = some c) (hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? = some cls) :
    (inlineReuseProgram l p).funcs[arrResetWrapper l i]? =
      some (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc
        (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls) := by
  rw [inlineReuseProgram_get_ge l p
    (by simp [arrResetWrapper, arrReuseBase, arrBase, Layout.init, Layout.incProc]; omega)]
  exact hr.resetWrap i c cls hc hcls

/-! ## Classifier inversion lemmas -/

theorem classifyReusePair_none_of_classify_none {l : Layout} {s1 s2 : Lir.Stmt}
    (h : classifyReuse l s1 = none) : classifyReusePair l s1 s2 = none := by
  simp [classifyReusePair, h]

theorem classifyReuse_eq_reset {l : Layout} {s : Lir.Stmt} {dst x : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask : UInt64}
    (h : classifyReuse l s = some (.reset dst x idx lay cls mask)) :
    ∃ c, l.ctors[idx]? = some c ∧ lay = Rt.Rc.CellLayout.ofFields c.arity c.tag ∧
      lay.cls? = some cls ∧ lay.ok = true ∧ dst ≠ x ∧
      s = .call [dst] (arrResetWrapper l idx) [.v x, .imm mask] := by
  cases s with
  | assign _ _ => simp [classifyReuse] at h
  | limb _ _ _ => simp [classifyReuse] at h
  | store _ _ _ => simp [classifyReuse] at h
  | call rs f as =>
    cases rs with
    | nil => simp [classifyReuse] at h
    | cons d rest =>
      cases rest with
      | cons _ _ => simp [classifyReuse] at h
      | nil =>
        unfold classifyReuse at h
        dsimp only at h
        split at h
        · rename_i hrange
          have hge : arrResetWrapper l 0 ≤ f := (Bool.and_eq_true .. |>.mp hrange).1 |> of_decide_eq_true
          have hlt : f < arrResetWrapper l l.ctors.length := (Bool.and_eq_true .. |>.mp hrange).2 |> of_decide_eq_true
          cases hc : l.ctors[f - arrResetWrapper l 0]? with
          | none => simp [hc] at h
          | some c =>
            simp only [hc] at h
            cases as with
            | nil => cases h
            | cons a1 as1 =>
              cases a1 with
              | imm _ => cases h
              | v x' =>
                cases as1 with
                | nil => cases h
                | cons a2 as2 =>
                  cases a2 with
                  | v _ => cases h
                  | imm m' =>
                    cases as2 with
                    | cons _ _ => cases h
                    | nil =>
                      dsimp only at h
                      cases hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? with
                      | none => simp [hcls] at h
                      | some cls' =>
                        simp only [hcls] at h
                        split at h
                        · rename_i hcond
                          cases h
                          have hcond' := Bool.and_eq_true .. |>.mp hcond
                          have hf : f = arrResetWrapper l (f - arrResetWrapper l 0) := by
                            simp only [arrResetWrapper, Lir.FunId] at hge hlt ⊢; omega
                          exact ⟨c, hc, rfl, hcls, hcond'.1, bne_iff_ne.mp hcond'.2, by rw [← hf]⟩
                        · cases h
        · split at h
          · split at h <;> (try split at h) <;> (try split at h) <;> cases h
          · split at h
            · split at h <;> (try split at h) <;> (try split at h) <;> cases h
            · split at h
              · split at h <;> (try split at h) <;> (try split at h) <;> cases h
              · cases h

theorem classifyReuse_eq_resetU {l : Layout} {s : Lir.Stmt} {dst x : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask : UInt64}
    (h : classifyReuse l s = some (.resetU dst x idx lay cls mask)) :
    ∃ c, l.ctors[idx]? = some c ∧ lay = Rt.Rc.CellLayout.ofFields c.arity c.tag ∧
      lay.cls? = some cls ∧ lay.ok = true ∧ dst ≠ x ∧
      s = .call [dst] (arrResetUWrapper l idx) [.v x, .imm mask] := by
  cases s with
  | assign _ _ => simp [classifyReuse] at h
  | limb _ _ _ => simp [classifyReuse] at h
  | store _ _ _ => simp [classifyReuse] at h
  | call rs f as =>
    cases rs with
    | nil => simp [classifyReuse] at h
    | cons d rest =>
      cases rest with
      | cons _ _ => simp [classifyReuse] at h
      | nil =>
        unfold classifyReuse at h
        dsimp only at h
        split at h
        · split at h <;> (try split at h) <;> (try split at h) <;> cases h
        · split at h
          · rename_i hrange
            have hge : arrResetUWrapper l 0 ≤ f := (Bool.and_eq_true .. |>.mp hrange).1 |> of_decide_eq_true
            have hlt : f < arrResetUWrapper l l.ctors.length := (Bool.and_eq_true .. |>.mp hrange).2 |> of_decide_eq_true
            cases hc : l.ctors[f - arrResetUWrapper l 0]? with
            | none => simp [hc] at h
            | some c =>
              simp only [hc] at h
              cases as with
              | nil => cases h
              | cons a1 as1 =>
                cases a1 with
                | imm _ => cases h
                | v x' =>
                  cases as1 with
                  | nil => cases h
                  | cons a2 as2 =>
                    cases a2 with
                    | v _ => cases h
                    | imm m' =>
                      cases as2 with
                      | cons _ _ => cases h
                      | nil =>
                        dsimp only at h
                        cases hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? with
                        | none => simp [hcls] at h
                        | some cls' =>
                          simp only [hcls] at h
                          split at h
                          · rename_i hcond
                            cases h
                            have hcond' := Bool.and_eq_true .. |>.mp hcond
                            have hf : f = arrResetUWrapper l (f - arrResetUWrapper l 0) := by
                              simp only [arrResetUWrapper, Lir.FunId] at hge hlt ⊢; omega
                            exact ⟨c, hc, rfl, hcls, hcond'.1, bne_iff_ne.mp hcond'.2, by rw [← hf]⟩
                          · cases h
          · split at h
            · split at h <;> (try split at h) <;> (try split at h) <;> cases h
            · split at h
              · split at h <;> (try split at h) <;> (try split at h) <;> cases h
              · cases h

theorem classifyReuse_eq_reuse {l : Layout} {s : Lir.Stmt} {dst slot : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    (h : classifyReuse l s = some (.reuse dst slot idx lay cls args)) :
    ∃ c, l.ctors[idx]? = some c ∧ lay = Rt.Rc.CellLayout.ofFields c.arity c.tag ∧
      lay.cls? = some cls ∧ args.length = c.arity ∧ lay.ok = true ∧
      dst ≠ slot ∧ argsContainVReg dst args = false ∧
      s = .call [dst] (arrReuseWrapper l idx) (.v slot :: args) := by
  cases s with
  | assign _ _ => simp [classifyReuse] at h
  | limb _ _ _ => simp [classifyReuse] at h
  | store _ _ _ => simp [classifyReuse] at h
  | call rs f as =>
    cases rs with
    | nil => simp [classifyReuse] at h
    | cons d rest =>
      cases rest with
      | cons _ _ => simp [classifyReuse] at h
      | nil =>
        unfold classifyReuse at h
        dsimp only at h
        split at h
        · split at h <;> (try split at h) <;> (try split at h) <;> cases h
        · split at h
          · split at h <;> (try split at h) <;> (try split at h) <;> cases h
          · split at h
            · rename_i hrange
              have hge : arrReuseWrapper l 0 ≤ f := (Bool.and_eq_true .. |>.mp hrange).1 |> of_decide_eq_true
              have hlt : f < arrReuseWrapper l l.ctors.length := (Bool.and_eq_true .. |>.mp hrange).2 |> of_decide_eq_true
              cases hc : l.ctors[f - arrReuseWrapper l 0]? with
              | none => simp [hc] at h
              | some c =>
                simp only [hc] at h
                cases as with
                | nil => cases h
                | cons a1 as1 =>
                  cases a1 with
                  | imm _ => cases h
                  | v sl' =>
                    dsimp only at h
                    cases hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? with
                    | none => simp [hcls] at h
                    | some cls' =>
                      simp only [hcls] at h
                      split at h
                      · rename_i hcond
                        cases h
                        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
                        have hf : f = arrReuseWrapper l (f - arrReuseWrapper l 0) := by
                          simp only [arrReuseWrapper, Lir.FunId] at hge hlt ⊢; omega
                        exact ⟨c, hc, rfl, hcls, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2, by rw [← hf]⟩
                      · cases h
            · split at h
              · split at h <;> (try split at h) <;> (try split at h) <;> cases h
              · cases h

theorem classifyReuse_eq_reuseU {l : Layout} {s : Lir.Stmt} {dst slot : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    (h : classifyReuse l s = some (.reuseU dst slot idx lay cls args)) :
    ∃ c, l.ctors[idx]? = some c ∧ lay = Rt.Rc.CellLayout.ofFields c.arity c.tag ∧
      lay.cls? = some cls ∧ args.length = c.arity ∧ lay.ok = true ∧
      dst ≠ slot ∧ argsContainVReg dst args = false ∧
      s = .call [dst] (arrReuseUWrapper l idx) (.v slot :: args) := by
  cases s with
  | assign _ _ => simp [classifyReuse] at h
  | limb _ _ _ => simp [classifyReuse] at h
  | store _ _ _ => simp [classifyReuse] at h
  | call rs f as =>
    cases rs with
    | nil => simp [classifyReuse] at h
    | cons d rest =>
      cases rest with
      | cons _ _ => simp [classifyReuse] at h
      | nil =>
        unfold classifyReuse at h
        dsimp only at h
        split at h
        · split at h <;> (try split at h) <;> (try split at h) <;> cases h
        · split at h
          · split at h <;> (try split at h) <;> (try split at h) <;> cases h
          · split at h
            · split at h <;> (try split at h) <;> (try split at h) <;> cases h
            · split at h
              · rename_i hrange
                have hge : arrReuseUWrapper l 0 ≤ f := (Bool.and_eq_true .. |>.mp hrange).1 |> of_decide_eq_true
                have hlt : f < arrReuseUWrapper l l.ctors.length := (Bool.and_eq_true .. |>.mp hrange).2 |> of_decide_eq_true
                cases hc : l.ctors[f - arrReuseUWrapper l 0]? with
                | none => simp [hc] at h
                | some c =>
                  simp only [hc] at h
                  cases as with
                  | nil => cases h
                  | cons a1 as1 =>
                    cases a1 with
                    | imm _ => cases h
                    | v sl' =>
                      dsimp only at h
                      cases hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? with
                      | none => simp [hcls] at h
                      | some cls' =>
                        simp only [hcls] at h
                        split at h
                        · rename_i hcond
                          cases h
                          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
                          have hf : f = arrReuseUWrapper l (f - arrReuseUWrapper l 0) := by
                            simp only [arrReuseUWrapper, Lir.FunId] at hge hlt ⊢; omega
                          exact ⟨c, hc, rfl, hcls, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2, by rw [← hf]⟩
                        · cases h
              · cases h

theorem classifyReusePair_eq_fusedResetReuse {l : Layout} {s1 s2 : Lir.Stmt}
    {slot x dst : Lir.VReg} {idx1 : Nat} {lay1 : Rt.Rc.CellLayout} {mask : UInt64}
    {idx2 : Nat} {lay2 : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    (h : classifyReusePair l s1 s2 =
      some (.fusedResetReuse slot x dst idx1 lay1 mask idx2 lay2 cls args)) :
    classifyReuse l s1 = some (.reset slot x idx1 lay1 cls mask) ∧
    classifyReuse l s2 = some (.reuse dst slot idx2 lay2 cls args) ∧
    lay1.nobj ≤ lay2.nobj ∧ deadFields lay1.nobj mask = [] ∧
    dst ≠ x ∧ slot ≠ x ∧ dst ≠ slot ∧
    argsContainVReg dst args = false ∧ argsContainVReg slot args = false := by
  unfold classifyReusePair at h
  cases h1 : classifyReuse l s1 <;> cases h2 : classifyReuse l s2 <;> simp [h1, h2] at h
  rename_i a b
  cases a <;> cases b <;> simp at h
  · obtain ⟨hc, hres⟩ := h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hres
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hle⟩, hdead⟩, hdx⟩, hsx⟩, hds⟩, hnd⟩, hns⟩ := hc
    exact ⟨rfl, rfl, hle, hdead, hdx, hsx, hds, hnd, hns⟩
  · obtain ⟨_, hres⟩ := h
    split at hres <;> cases hres

theorem classifyReusePair_eq_fusedResetUReuseU {l : Layout} {s1 s2 : Lir.Stmt}
    {slot x dst : Lir.VReg} {lay2 : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    (h : classifyReusePair l s1 s2 = some (.fusedResetUReuseU slot x dst lay2 cls args)) :
    ∃ idx1 lay1 mask idx2,
      classifyReuse l s1 = some (.resetU slot x idx1 lay1 cls mask) ∧
      classifyReuse l s2 = some (.reuseU dst slot idx2 lay2 cls args) ∧
      lay1.nobj ≤ lay2.nobj ∧ deadFields lay1.nobj mask = [] ∧
      dst ≠ x ∧ slot ≠ x ∧ dst ≠ slot ∧
      argsContainVReg dst args = false ∧ argsContainVReg slot args = false := by
  unfold classifyReusePair at h
  cases h1 : classifyReuse l s1 <;> cases h2 : classifyReuse l s2 <;> simp [h1, h2] at h
  rename_i a b
  cases a <;> cases b <;> simp at h
  obtain ⟨hc, hres⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hle⟩, hdx⟩, hsx⟩, hds⟩, hnd⟩, hns⟩ := hc
  cases hd : deadFields _ _ with
  | nil =>
    rw [hd] at hres; dsimp only at hres; cases hres
    exact ⟨_, _, _, _, rfl, rfl, hle, hd, hdx, hsx, hds, hnd, hns⟩
  | cons d ds =>
    cases ds <;> (rw [hd] at hres; dsimp only at hres; cases hres)

theorem classifyReusePair_eq_fusedResetUReuseU1 {l : Layout} {s1 s2 : Lir.Stmt}
    {slot x dst : Lir.VReg} {lay1 : Rt.Rc.CellLayout} {mask : UInt64} {deadIdx : Nat}
    {lay2 : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    (h : classifyReusePair l s1 s2 =
      some (.fusedResetUReuseU1 slot x dst lay1 mask deadIdx lay2 cls args)) :
    ∃ idx1 idx2,
      classifyReuse l s1 = some (.resetU slot x idx1 lay1 cls mask) ∧
      classifyReuse l s2 = some (.reuseU dst slot idx2 lay2 cls args) ∧
      lay1.nobj ≤ lay2.nobj ∧ deadFields lay1.nobj mask = [deadIdx] ∧
      dst ≠ x ∧ slot ≠ x ∧ dst ≠ slot ∧
      argsContainVReg dst args = false ∧ argsContainVReg slot args = false := by
  unfold classifyReusePair at h
  cases h1 : classifyReuse l s1 <;> cases h2 : classifyReuse l s2 <;> simp [h1, h2] at h
  rename_i a b
  cases a <;> cases b <;> simp at h
  obtain ⟨hc, hres⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hle⟩, hdx⟩, hsx⟩, hds⟩, hnd⟩, hns⟩ := hc
  split at hres
  · cases hres
  · rename_i hd
    cases hres
    exact ⟨_, _, rfl, rfl, hle, hd, hdx, hsx, hds, hnd, hns⟩
  · cases hres

/-! ## Expansion length, labels, and `ReuseChunkPos` -/

theorem reuseStmtsExtra_nil (l : Layout) : reuseStmtsExtra l [] = 0 := rfl

theorem reuseStmtsExtra_singleton (l : Layout) (s : Lir.Stmt) :
    reuseStmtsExtra l [s] = reuseStmtExtra l s := rfl

theorem reuseStmtsExtra_cons_pair (l : Layout) (s1 s2 : Lir.Stmt) (rest : List Lir.Stmt)
    {fp : ArrReusePair} (h : classifyReusePair l s1 s2 = some fp) :
    reuseStmtsExtra l (s1 :: s2 :: rest) = reusePairExtra fp + reuseStmtsExtra l rest := by
  simp [reuseStmtsExtra, h]

theorem reuseStmtsExtra_cons_none (l : Layout) (s1 s2 : Lir.Stmt) (rest : List Lir.Stmt)
    (h : classifyReusePair l s1 s2 = none) :
    reuseStmtsExtra l (s1 :: s2 :: rest) = reuseStmtExtra l s1 + reuseStmtsExtra l (s2 :: rest) := by
  simp [reuseStmtsExtra, h]

theorem reuseStmtsExtra_cons_of_classify_none (l : Layout) (s : Lir.Stmt) (rest : List Lir.Stmt)
    (h : classifyReuse l s = none) :
    reuseStmtsExtra l (s :: rest) = reuseStmtsExtra l rest := by
  cases rest with
  | nil => simp [reuseStmtsExtra, reuseStmtExtra, h]
  | cons s2 rest2 =>
    rw [reuseStmtsExtra_cons_none l s s2 rest2 (classifyReusePair_none_of_classify_none h)]
    simp [reuseStmtExtra, h]

theorem stepReuseSingle_len_tmp (l : Layout) (cold : Bool) (s : Lir.Stmt) (cur nextTmp : Nat)
    (params : List Lir.VReg) (acc : List Lir.Stmt) :
    let r := stepReuseSingle l cold s cur nextTmp params acc
    r.1.length = reuseStmtExtra l s ∧ r.2.1 = cur + reuseStmtExtra l s ∧ nextTmp ≤ r.2.2.1 := by
  dsimp only [stepReuseSingle, reuseStmtExtra]
  cases hc : classifyReuse l s with
  | none => exact ⟨rfl, (Nat.add_zero cur).symm, Nat.le_refl _⟩
  | some site =>
    cases site <;> dsimp only [reuseSiteExtra, Lir.Label, Lir.VReg] <;>
      exact ⟨rfl, by omega, by omega⟩

theorem stepReusePair_len_tmp (l : Layout) (cold : Bool) (fp : ArrReusePair) (cur nextTmp : Nat)
    (params : List Lir.VReg) (acc : List Lir.Stmt) :
    let r := stepReusePair l cold fp cur nextTmp params acc
    r.1.length = reusePairExtra fp ∧ r.2.1 = cur + reusePairExtra fp ∧ nextTmp ≤ r.2.2.1 := by
  cases fp <;> dsimp only [stepReusePair, reusePairExtra, Lir.Label, Lir.VReg] <;>
    exact ⟨rfl, by omega, by omega⟩

theorem expandReuseStmts_nil (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool)
    (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    expandReuseStmts l rel term cold [] cur nextTmp params acc =
      ([{ params, body := acc.reverse.toArray, term := relabelTerm rel term, cold }], nextTmp) := by
  rw [expandReuseStmts]

theorem expandReuseStmts_cons_single (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term)
    (cold : Bool) (s : Lir.Stmt) (rest : List Lir.Stmt) (cur nextTmp : Nat)
    (params : List Lir.VReg) (acc : List Lir.Stmt)
    (hnp : ∀ s2 rest2, rest = s2 :: rest2 → classifyReusePair l s s2 = none) :
    expandReuseStmts l rel term cold (s :: rest) cur nextTmp params acc =
      let r := stepReuseSingle l cold s cur nextTmp params acc
      let t := expandReuseStmts l rel term cold rest r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (r.1 ++ t.1, t.2) := by
  cases rest with
  | nil => rw [expandReuseStmts]
  | cons s2 rest2 =>
    rw [expandReuseStmts]; simp [hnp s2 rest2 rfl]

theorem expandReuseStmts_cons_pair (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term)
    (cold : Bool) (s1 s2 : Lir.Stmt) (rest2 : List Lir.Stmt) (cur nextTmp : Nat)
    (params : List Lir.VReg) (acc : List Lir.Stmt) {fp : ArrReusePair}
    (hp : classifyReusePair l s1 s2 = some fp) :
    expandReuseStmts l rel term cold (s1 :: s2 :: rest2) cur nextTmp params acc =
      let r := stepReusePair l cold fp cur nextTmp params acc
      let t := expandReuseStmts l rel term cold rest2 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (r.1 ++ t.1, t.2) := by
  rw [expandReuseStmts]; simp [hp]

theorem expandReuseStmts_length (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool)
    (ss : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    (expandReuseStmts l rel term cold ss cur nextTmp params acc).1.length = 1 + reuseStmtsExtra l ss ∧
    nextTmp ≤ (expandReuseStmts l rel term cold ss cur nextTmp params acc).2 := by
  match ss with
  | [] =>
    rw [expandReuseStmts_nil]; exact ⟨rfl, Nat.le_refl _⟩
  | [s] =>
    rw [expandReuseStmts_cons_single l rel term cold s [] cur nextTmp params acc (fun _ _ h => by cases h)]
    have hs := stepReuseSingle_len_tmp l cold s cur nextTmp params acc
    dsimp only at hs ⊢
    have ih := expandReuseStmts_length l rel term cold []
      (stepReuseSingle l cold s cur nextTmp params acc).2.1
      (stepReuseSingle l cold s cur nextTmp params acc).2.2.1
      (stepReuseSingle l cold s cur nextTmp params acc).2.2.2.1
      (stepReuseSingle l cold s cur nextTmp params acc).2.2.2.2
    refine ⟨?_, Nat.le_trans hs.2.2 ih.2⟩
    simp only [List.length_append, hs.1, ih.1, reuseStmtsExtra_nil, reuseStmtsExtra_singleton]
    omega
  | s1 :: s2 :: rest2 =>
    cases hp : classifyReusePair l s1 s2 with
    | some fp =>
      rw [expandReuseStmts_cons_pair l rel term cold s1 s2 rest2 cur nextTmp params acc hp]
      have hsp := stepReusePair_len_tmp l cold fp cur nextTmp params acc
      dsimp only at hsp ⊢
      have ih := expandReuseStmts_length l rel term cold rest2
        (stepReusePair l cold fp cur nextTmp params acc).2.1
        (stepReusePair l cold fp cur nextTmp params acc).2.2.1
        (stepReusePair l cold fp cur nextTmp params acc).2.2.2.1
        (stepReusePair l cold fp cur nextTmp params acc).2.2.2.2
      refine ⟨?_, Nat.le_trans hsp.2.2 ih.2⟩
      simp only [List.length_append, hsp.1, ih.1, reuseStmtsExtra_cons_pair l s1 s2 rest2 hp]
      omega
    | none =>
      rw [expandReuseStmts_cons_single l rel term cold s1 (s2 :: rest2) cur nextTmp params acc
        (fun s2' rest2' h => by cases h; exact hp)]
      have hs := stepReuseSingle_len_tmp l cold s1 cur nextTmp params acc
      dsimp only at hs ⊢
      have ih := expandReuseStmts_length l rel term cold (s2 :: rest2)
        (stepReuseSingle l cold s1 cur nextTmp params acc).2.1
        (stepReuseSingle l cold s1 cur nextTmp params acc).2.2.1
        (stepReuseSingle l cold s1 cur nextTmp params acc).2.2.2.1
        (stepReuseSingle l cold s1 cur nextTmp params acc).2.2.2.2
      refine ⟨?_, Nat.le_trans hs.2.2 ih.2⟩
      simp only [List.length_append, hs.1, ih.1, reuseStmtsExtra_cons_none l s1 s2 rest2 hp]
      omega
termination_by ss.length

theorem newReuseLabel_succ (l : Layout) (F : Lir.Func) {i : Nat} {B : Lir.Block} (hi : F.blocks[i]? = some B) :
    newReuseLabel l F (i + 1) = newReuseLabel l F i + 1 + reuseBlockExtra l B := by
  have hget : F.blocks.toList[i]? = some B := by simpa using hi
  unfold newReuseLabel
  rw [List.take_add_one, List.sum_append]
  have hmap : (F.blocks.toList.map (reuseBlockExtra l))[i]? = some (reuseBlockExtra l B) := by
    rw [List.getElem?_map, hget]; rfl
  rw [hmap]
  simp only [Option.toList_some, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

theorem newReuseLabel_mono (l : Layout) (F : Lir.Func) {i j : Nat} (h : i ≤ j) :
    newReuseLabel l F i + (j - i) ≤ newReuseLabel l F j := by
  unfold newReuseLabel
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  rw [List.take_add, List.sum_append]
  omega

theorem newReuseLabel_end_le_iff (l : Layout) (F : Lir.Func) {b t : Nat} {B : Lir.Block}
    (hb : F.blocks[b]? = some B) :
    newReuseLabel l F t ≤ newReuseLabel l F b + reuseBlockExtra l B ↔ t ≤ b := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have h1 := newReuseLabel_mono l F (Nat.succ_le_of_lt hlt)
    rw [newReuseLabel_succ l F hb] at h1
    omega
  · intro h
    have := newReuseLabel_mono l F h
    omega

theorem expandReuseBlocks_length (l : Layout) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp : Nat),
      (expandReuseBlocks l rel bs cur nextTmp).length = bs.length + (bs.map (reuseBlockExtra l)).sum
  | [], _, _ => rfl
  | b :: bs, cur, nextTmp => by
    unfold expandReuseBlocks
    have h1 := (expandReuseStmts_length l rel b.term b.cold b.body.toList cur nextTmp b.params []).1
    have h2 := expandReuseBlocks_length l rel bs (cur + 1 + reuseBlockExtra l b)
      (expandReuseBlock l rel cur nextTmp b).2
    simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons, h2]
    change (expandReuseStmts l rel b.term b.cold b.body.toList cur nextTmp b.params []).1.length + _ = _
    rw [h1]; simp only [reuseBlockExtra]; omega

theorem expandReuseBlocks_at (l : Layout) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp i : Nat) (B : Lir.Block),
      bs[i]? = some B →
      ∃ tmp0, nextTmp ≤ tmp0 ∧
        ∀ (k : Nat) (blk : Lir.Block),
          (expandReuseBlock l rel (cur + i + ((bs.map (reuseBlockExtra l)).take i).sum) tmp0 B).1[k]? = some blk →
          (expandReuseBlocks l rel bs cur nextTmp)[i + ((bs.map (reuseBlockExtra l)).take i).sum + k]? = some blk
  | [], _, _, _, _, h => by simp at h
  | b :: bs, cur, nextTmp, 0, B, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨nextTmp, Nat.le_refl _, fun k blk hk => ?_⟩
    simp only [List.take_zero, List.sum_nil, Nat.add_zero, Nat.zero_add] at hk ⊢
    unfold expandReuseBlocks
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
    exact hk
  | b :: bs, cur, nextTmp, i + 1, B, h => by
    simp only [List.getElem?_cons_succ] at h
    have hlen := expandReuseStmts_length l rel b.term b.cold b.body.toList cur nextTmp b.params []
    obtain ⟨tmp0, htmp, hrec⟩ :=
      expandReuseBlocks_at l rel bs (cur + 1 + reuseBlockExtra l b)
        (expandReuseBlock l rel cur nextTmp b).2 i B h
    refine ⟨tmp0, Nat.le_trans hlen.2 htmp, fun k blk hk => ?_⟩
    have hcur : cur + (i + 1) + (((b :: bs).map (reuseBlockExtra l)).take (i + 1)).sum =
        (cur + 1 + reuseBlockExtra l b) + i + ((bs.map (reuseBlockExtra l)).take i).sum := by
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons]; omega
    rw [hcur] at hk
    have hr := hrec k blk hk
    unfold expandReuseBlocks
    have hblen : (expandReuseBlock l rel cur nextTmp b).1.length = 1 + reuseBlockExtra l b := hlen.1
    have hidx : (i + 1) + (((b :: bs).map (reuseBlockExtra l)).take (i + 1)).sum + k =
        (expandReuseBlock l rel cur nextTmp b).1.length +
          (i + ((bs.map (reuseBlockExtra l)).take i).sum + k) := by
      rw [hblen]; simp only [List.map_cons, List.take_succ_cons, List.sum_cons]; omega
    rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hr

theorem newReuseLabel_oob (l : Layout) (F : Lir.Func) {t : Nat} (ht : F.blocks.size ≤ t) :
    (inlineReuseFunc l F).blocks[newReuseLabel l F t]? = none := by
  apply Array.getElem?_eq_none
  have hlen : (inlineReuseFunc l F).blocks.size =
      F.blocks.size + (F.blocks.toList.map (reuseBlockExtra l)).sum := by
    simp [inlineReuseFunc_eq_spec, expandReuseBlocks_length]
  rw [hlen]
  have htake : (F.blocks.toList.map (reuseBlockExtra l)).take t = F.blocks.toList.map (reuseBlockExtra l) :=
    List.take_of_length_le (by simp [ht])
  unfold newReuseLabel
  rw [htake]; omega

structure ReuseChunkAt (l : Layout) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat)
    (tmp : Nat) (params : List Lir.VReg) (acc rest : List Lir.Stmt) : Prop where
  bLookup : F.blocks[b]? = some B
  tmpGe : freshBase F ≤ tmp
  split : B.body.toList = (B.body.toList.take rawPos) ++ rest
  posLe : rawPos ≤ B.body.size
  blocksMatch : ∀ k blk,
    (expandReuseStmts l (newReuseLabel l F) B.term B.cold rest inLbl tmp params acc).1[k]? = some blk →
    (inlineReuseFunc l F).blocks[inLbl + k]? = some blk
  inPosEq : inPos = acc.length
  endLbl : inLbl + reuseStmtsExtra l rest = newReuseLabel l F b + reuseBlockExtra l B

def ReuseChunkPos (l : Layout) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat) : Prop :=
  ∃ tmp params acc rest, ReuseChunkAt l F b B rawPos inLbl inPos tmp params acc rest

namespace ReuseChunkPos

theorem entry (l : Layout) (F : Lir.Func) {b : Lir.Label} {B : Lir.Block}
    (hb : F.blocks[b]? = some B) : ReuseChunkPos l F b B 0 (newReuseLabel l F b) 0 := by
  have hbList : F.blocks.toList[b]? = some B := by simpa using hb
  obtain ⟨tmp0, htmp, hblk⟩ :=
    expandReuseBlocks_at l (newReuseLabel l F) F.blocks.toList 0 (freshBase F) b B hbList
  refine ⟨tmp0, B.params, [], B.body.toList, {
    bLookup := hb
    tmpGe := htmp
    split := by simp
    posLe := Nat.zero_le _
    blocksMatch := fun k blk hk => by
      have h1 := hblk k blk (by simpa [expandReuseBlock, newReuseLabel] using hk)
      simpa [inlineReuseFunc_eq_spec, newReuseLabel] using h1
    inPosEq := rfl
    endLbl := by simp [reuseBlockExtra] }⟩

theorem head_head {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos tmp : Nat} {params : List Lir.VReg} {acc rest : List Lir.Stmt}
    (hc : ReuseChunkAt l F b B rawPos inLbl inPos tmp params acc rest)
    (hlt : rawPos < B.body.size) :
    ∃ rest', rest = B.body[rawPos] :: rest' := by
  have h1 : (B.body.toList)[rawPos]? = some B.body[rawPos] := by simp [hlt]
  rw [hc.split, List.getElem?_append_right (by simp; omega)] at h1
  have hlen : (B.body.toList.take rawPos).length = rawPos := by simp; omega
  rw [hlen, Nat.sub_self] at h1
  cases rest with
  | nil => simp at h1
  | cons s rest' => simp at h1; exact ⟨rest', by rw [h1]⟩

theorem tail_eq_nil {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos tmp : Nat} {params : List Lir.VReg} {acc rest : List Lir.Stmt}
    (hc : ReuseChunkAt l F b B rawPos inLbl inPos tmp params acc rest)
    (heq : rawPos = B.body.size) : rest = [] := by
  have h := congrArg List.length hc.split
  simp only [Array.length_toList, List.length_append, List.length_take, heq, Nat.min_self] at h
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem at_end {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat}
    (hcp : ReuseChunkPos l F b B rawPos inLbl inPos) (heq : rawPos = B.body.size) :
    ∃ inBlk, (inlineReuseFunc l F).blocks[inLbl]? = some inBlk ∧
      inPos = inBlk.body.size ∧
      inBlk.term = relabelTerm (newReuseLabel l F) B.term ∧
      inLbl = newReuseLabel l F b + reuseBlockExtra l B := by
  obtain ⟨tmp, params, acc, rest, hc⟩ := hcp
  have hnil := tail_eq_nil hc heq
  subst hnil
  let endBlk : Lir.Block :=
    { params, body := acc.reverse.toArray,
      term := relabelTerm (newReuseLabel l F) B.term, cold := B.cold }
  have hblk := hc.blocksMatch 0 endBlk (by rw [expandReuseStmts_nil]; rfl)
  refine ⟨endBlk, by simpa using hblk, ?_, rfl, ?_⟩
  · simp [hc.inPosEq, endBlk]
  · simpa [reuseStmtsExtra_nil] using hc.endLbl

private theorem first_block_head (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term)
    (cold : Bool) (ss : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg)
    (acc : List Lir.Stmt) :
    ∃ blk restBlks,
      (expandReuseStmts l rel term cold ss cur nextTmp params acc).1 = blk :: restBlks ∧
      blk.params = params ∧
      ∃ suf, blk.body.toList = acc.reverse ++ suf := by
  match ss with
  | [] =>
    rw [expandReuseStmts_nil]
    exact ⟨_, [], rfl, rfl, [], by simp⟩
  | s :: rest =>
    cases rest with
    | nil =>
      rw [expandReuseStmts_cons_single l rel term cold s [] cur nextTmp params acc (fun _ _ h => by cases h)]
      unfold stepReuseSingle
      cases hc : classifyReuse l s with
      | none =>
        obtain ⟨blk, restBlks, heq, hpar, suf, hsuf⟩ :=
          first_block_head l rel term cold [] cur nextTmp params (s :: acc)
        exact ⟨blk, restBlks, by simpa using heq, hpar, s :: suf, by simpa [List.append_assoc] using hsuf⟩
      | some site =>
        cases site with
        | reset _ _ _ _ _ _ => exact ⟨_, _, rfl, rfl, [], by simp⟩
        | resetU dst x _ lay cls mask =>
          let bodyStmts := mkDeadLoads x nextTmp (deadFields lay.nobj mask) ++
            mkShellStores x (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1) lay.nobj ++
            mkDeadDecs l.decProc nextTmp (deadFields lay.nobj mask) ++
            [Lir.Stmt.assign dst (.arg (.v x))]
          obtain ⟨blk, restBlks, heq, hpar, suf, hsuf⟩ :=
            first_block_head l rel term cold [] cur (nextTmp + (deadFields lay.nobj mask).length) params
              (bodyStmts.reverse ++ acc)
          refine ⟨blk, restBlks, by simpa [bodyStmts] using heq, hpar, bodyStmts ++ suf, ?_⟩
          rw [hsuf, List.reverse_append, List.reverse_reverse, List.append_assoc]
        | reuse _ _ _ _ _ _ => exact ⟨_, _, rfl, rfl, [], by simp⟩
        | reuseU dst slot _ lay cls args =>
          let bodyStmts := Lir.Stmt.store .w64 (cellAddr slot 0) (.imm (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1)) ::
            mkFieldStores slot 0 args ++ [Lir.Stmt.assign dst (.arg (.v slot))]
          obtain ⟨blk, restBlks, heq, hpar, suf, hsuf⟩ :=
            first_block_head l rel term cold [] cur nextTmp params (bodyStmts.reverse ++ acc)
          refine ⟨blk, restBlks, by simpa [bodyStmts] using heq, hpar, bodyStmts ++ suf, ?_⟩
          rw [hsuf, List.reverse_append, List.reverse_reverse, List.append_assoc]
    | cons s2 rest2 =>
      cases hp : classifyReusePair l s s2 with
      | some fp =>
        rw [expandReuseStmts_cons_pair l rel term cold s s2 rest2 cur nextTmp params acc hp]
        cases fp with
        | fusedResetReuse _ _ _ _ _ _ _ _ _ _ => exact ⟨_, _, rfl, rfl, [], by simp⟩
        | fusedResetUReuseU slot x dst lay2 cls args =>
          let fused := Lir.Stmt.store .w64 (cellAddr x 0) (.imm (Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1)) ::
            mkFieldStores x 0 args ++ [Lir.Stmt.assign slot (.arg (.v x)), Lir.Stmt.assign dst (.arg (.v x))]
          obtain ⟨blk, restBlks, heq, hpar, suf, hsuf⟩ :=
            first_block_head l rel term cold rest2 cur nextTmp params (fused.reverse ++ acc)
          refine ⟨blk, restBlks, by simpa [stepReusePair, fused] using heq, hpar, fused ++ suf, ?_⟩
          rw [hsuf, List.reverse_append, List.reverse_reverse, List.append_assoc]
        | fusedResetUReuseU1 slot x dst _ _ deadIdx _ _ _ =>
          refine ⟨_, _, rfl, rfl,
            [Lir.Stmt.assign nextTmp (.load .w64 .zero (cellAddr x (Int.ofNat (8 * (deadIdx + 1)))))], by simp⟩
      | none =>
        rw [expandReuseStmts_cons_single l rel term cold s (s2 :: rest2) cur nextTmp params acc
          (fun _ _ h => by cases h; exact hp)]
        unfold stepReuseSingle
        cases hc : classifyReuse l s with
        | none =>
          obtain ⟨blk, restBlks, heq, hpar, suf, hsuf⟩ :=
            first_block_head l rel term cold (s2 :: rest2) cur nextTmp params (s :: acc)
          exact ⟨blk, restBlks, by simpa using heq, hpar, s :: suf, by simpa [List.append_assoc] using hsuf⟩
        | some site =>
          cases site with
          | reset _ _ _ _ _ _ => exact ⟨_, _, rfl, rfl, [], by simp⟩
          | resetU dst x _ lay cls mask =>
            let bodyStmts := mkDeadLoads x nextTmp (deadFields lay.nobj mask) ++
              mkShellStores x (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1) lay.nobj ++
              mkDeadDecs l.decProc nextTmp (deadFields lay.nobj mask) ++
              [Lir.Stmt.assign dst (.arg (.v x))]
            obtain ⟨blk, restBlks, heq, hpar, suf, hsuf⟩ :=
              first_block_head l rel term cold (s2 :: rest2) cur (nextTmp + (deadFields lay.nobj mask).length) params
                (bodyStmts.reverse ++ acc)
            refine ⟨blk, restBlks, by simpa [bodyStmts] using heq, hpar, bodyStmts ++ suf, ?_⟩
            rw [hsuf, List.reverse_append, List.reverse_reverse, List.append_assoc]
          | reuse _ _ _ _ _ _ => exact ⟨_, _, rfl, rfl, [], by simp⟩
          | reuseU dst slot _ lay cls args =>
            let bodyStmts := Lir.Stmt.store .w64 (cellAddr slot 0) (.imm (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1)) ::
              mkFieldStores slot 0 args ++ [Lir.Stmt.assign dst (.arg (.v slot))]
            obtain ⟨blk, restBlks, heq, hpar, suf, hsuf⟩ :=
              first_block_head l rel term cold (s2 :: rest2) cur nextTmp params (bodyStmts.reverse ++ acc)
            refine ⟨blk, restBlks, by simpa [bodyStmts] using heq, hpar, bodyStmts ++ suf, ?_⟩
            rw [hsuf, List.reverse_append, List.reverse_reverse, List.append_assoc]
termination_by ss.length

theorem entry_params {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    (hb : F.blocks[b]? = some B) :
    ∃ inBlk, (inlineReuseFunc l F).blocks[newReuseLabel l F b]? = some inBlk ∧
      inBlk.params = B.params := by
  have hbList : F.blocks.toList[b]? = some B := by simpa using hb
  obtain ⟨tmp0, _, hblk0⟩ :=
    expandReuseBlocks_at l (newReuseLabel l F) F.blocks.toList 0 (freshBase F) b B hbList
  obtain ⟨blk0, _, heq0, hpar0, _⟩ :=
    first_block_head l (newReuseLabel l F) B.term B.cold B.body.toList (newReuseLabel l F b) tmp0 B.params []
  refine ⟨blk0, ?_, hpar0⟩
  have h1 := hblk0 0 blk0 (by
    have hcur : 0 + b + ((F.blocks.toList.map (reuseBlockExtra l)).take b).sum = newReuseLabel l F b := by
      simp [newReuseLabel]
    rw [hcur, expandReuseBlock, heq0]; rfl)
  simpa [inlineReuseFunc_eq_spec, newReuseLabel] using h1

theorem step_unclassified {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat}
    (hcp : ReuseChunkPos l F b B rawPos inLbl inPos) (hlt : rawPos < B.body.size)
    (hnone : classifyReuse l B.body[rawPos] = none) :
    ∃ inBlk, (inlineReuseFunc l F).blocks[inLbl]? = some inBlk ∧
      inBlk.body[inPos]? = some B.body[rawPos] ∧
      ReuseChunkPos l F b B (rawPos + 1) inLbl (inPos + 1) := by
  obtain ⟨tmp, params, acc, rest, hc⟩ := hcp
  obtain ⟨rest', rfl⟩ := head_head hc hlt
  have hnp : ∀ s2 rest2, rest' = s2 :: rest2 → classifyReusePair l B.body[rawPos] s2 = none :=
    fun _ _ _ => classifyReusePair_none_of_classify_none hnone
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold (B.body[rawPos] :: rest')
      inLbl tmp params acc =
      expandReuseStmts l (newReuseLabel l F) B.term B.cold rest' inLbl tmp params (B.body[rawPos] :: acc) := by
    rw [expandReuseStmts_cons_single l _ _ _ _ _ _ _ _ _ hnp]
    simp [stepReuseSingle, hnone]
  obtain ⟨blk, restBlks, heq, _, suf, hsuf⟩ :=
    first_block_head l (newReuseLabel l F) B.term B.cold rest' inLbl tmp params (B.body[rawPos] :: acc)
  have hblk : (inlineReuseFunc l F).blocks[inLbl]? = some blk := by
    simpa using hc.blocksMatch 0 blk (by rw [hexp, heq]; rfl)
  have hstmt : blk.body[inPos]? = some B.body[rawPos] := by
    rw [← Array.getElem?_toList, hsuf]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [hc.inPosEq, List.getElem?_append_right (by simp), List.length_reverse, Nat.sub_self]
    rfl
  refine ⟨blk, hblk, hstmt, tmp, params, B.body[rawPos] :: acc, rest', {
    bLookup := hc.bLookup
    tmpGe := hc.tmpGe
    split := by
      have htake : B.body.toList.take (rawPos + 1) = B.body.toList.take rawPos ++ [B.body[rawPos]] := by
        rw [List.take_add_one]; simp [hlt]
      rw [htake, List.append_assoc, List.cons_append, List.nil_append]; exact hc.split
    posLe := Nat.succ_le_of_lt hlt
    blocksMatch := fun k blk' hk' => hc.blocksMatch k blk' (by rw [hexp]; exact hk')
    inPosEq := by simp [hc.inPosEq]
    endLbl := by
      have he := reuseStmtsExtra_cons_of_classify_none l B.body[rawPos] rest' hnone
      rw [← he]; exact hc.endLbl }⟩

/-! ## `inlineReuseProgram` preserves/increases `Lir.Program.size` (`fuelFor` monotonicity) -/

private def blocksSize (bs : List Lir.Block) : Nat :=
  bs.foldl (fun n b => n + b.size) 0

private theorem blocksSize_eq_sum (bs : List Lir.Block) :
    blocksSize bs = (bs.map Lir.Block.size).sum := by
  unfold blocksSize
  have h : ∀ (init : Nat), bs.foldl (fun n b => n + b.size) init = init + (bs.map Lir.Block.size).sum := by
    induction bs with
    | nil => intro init; simp
    | cons b bs ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  simpa using h 0

private theorem blocksSize_append (a b : List Lir.Block) :
    blocksSize (a ++ b) = blocksSize a + blocksSize b := by
  simp [blocksSize_eq_sum, List.map_append, List.sum_append]

private theorem expandReuseStmts_size_ge (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term)
    (cold : Bool) (ss : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg)
    (acc : List Lir.Stmt) :
    acc.length + ss.length + 1 ≤
      blocksSize (expandReuseStmts l rel term cold ss cur nextTmp params acc).1 := by
  match ss with
  | [] =>
    rw [expandReuseStmts_nil, blocksSize_eq_sum]
    simp [Lir.Block.size]
  | [s] =>
    rw [expandReuseStmts_cons_single l rel term cold s [] cur nextTmp params acc (fun _ _ h => by cases h)]
    rw [blocksSize_append]
    unfold stepReuseSingle
    cases hc : classifyReuse l s with
    | none =>
      have ih := expandReuseStmts_size_ge l rel term cold [] cur nextTmp params (s :: acc)
      simp only [blocksSize_eq_sum, List.map_nil, List.sum_nil, List.length_cons, List.length_nil] at ih ⊢
      omega
    | some site =>
      cases site with
      | reset dst x idx lay cls mask =>
        have ih := expandReuseStmts_size_ge l rel term cold [] (cur + 4)
          (nextTmp + 2 + (deadFields lay.nobj mask).length) [dst] []
        simp only [blocksSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Lir.Block.size, List.size_toArray, List.length_reverse, List.length_nil, List.length_cons] at ih ⊢
        omega
      | resetU dst x _ lay cls mask =>
        have ih := expandReuseStmts_size_ge l rel term cold [] cur
          (nextTmp + (deadFields lay.nobj mask).length) params
          ((mkDeadLoads x nextTmp (deadFields lay.nobj mask) ++
            mkShellStores x (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1) lay.nobj ++
            mkDeadDecs l.decProc nextTmp (deadFields lay.nobj mask) ++
            [Lir.Stmt.assign dst (.arg (.v x))]).reverse ++ acc)
        simp only [blocksSize_eq_sum, List.map_nil, List.sum_nil, List.length_append,
          List.length_reverse, List.length_cons, List.length_nil] at ih ⊢
        omega
      | reuse dst slot _ lay cls args =>
        have ih := expandReuseStmts_size_ge l rel term cold [] (cur + 7) (nextTmp + 5) [dst]
          ((Lir.Stmt.store .w64 (cellAddr dst) (.imm (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1)) ::
            mkFieldStores dst 0 args).reverse)
        simp only [blocksSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Lir.Block.size, List.size_toArray, List.length_reverse, List.length_cons, List.length_nil] at ih ⊢
        omega
      | reuseU dst slot _ lay cls args =>
        have ih := expandReuseStmts_size_ge l rel term cold [] cur nextTmp params
          ((Lir.Stmt.store .w64 (cellAddr slot 0) (.imm (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1)) ::
            mkFieldStores slot 0 args ++ [Lir.Stmt.assign dst (.arg (.v slot))]).reverse ++ acc)
        simp only [blocksSize_eq_sum, List.map_nil, List.sum_nil, List.length_append,
          List.length_reverse, List.length_cons, List.length_nil] at ih ⊢
        omega
  | s1 :: s2 :: rest2 =>
    cases hp : classifyReusePair l s1 s2 with
    | some fp =>
      rw [expandReuseStmts_cons_pair l rel term cold s1 s2 rest2 cur nextTmp params acc hp,
        blocksSize_append]
      cases fp with
      | fusedResetReuse slot x dst idx1 lay1 mask idx2 lay2 cls args =>
        have ih := expandReuseStmts_size_ge l rel term cold rest2 (cur + 9) (nextTmp + 7) [slot, dst]
          ((Lir.Stmt.store .w64 (cellAddr dst) (.imm (Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1)) ::
            mkFieldStores dst 0 args).reverse)
        simp only [stepReusePair, blocksSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Lir.Block.size, List.size_toArray, List.length_reverse, List.length_cons] at ih ⊢
        omega
      | fusedResetUReuseU slot x dst lay2 cls args =>
        have ih := expandReuseStmts_size_ge l rel term cold rest2 cur nextTmp params
          ((Lir.Stmt.store .w64 (cellAddr x 0) (.imm (Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1)) ::
            mkFieldStores x 0 args ++ [Lir.Stmt.assign slot (.arg (.v x)), Lir.Stmt.assign dst (.arg (.v x))]).reverse ++ acc)
        simp only [stepReusePair, blocksSize_eq_sum, List.map_nil, List.sum_nil, List.length_append,
          List.length_reverse, List.length_cons, List.length_nil] at ih ⊢
        omega
      | fusedResetUReuseU1 slot x dst lay1 mask deadIdx lay2 cls args =>
        have ih := expandReuseStmts_size_ge l rel term cold rest2 (cur + 2) (nextTmp + 1) []
          ((Lir.Stmt.store .w64 (cellAddr x 0) (.imm (Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1)) ::
            mkFieldStores x 0 args ++ [Lir.Stmt.assign slot (.arg (.v x)), Lir.Stmt.assign dst (.arg (.v x))]).reverse)
        simp only [stepReusePair, blocksSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Lir.Block.size, List.size_toArray, List.length_reverse, List.length_append,
          List.length_cons, List.length_nil] at ih ⊢
        omega
    | none =>
      rw [expandReuseStmts_cons_single l rel term cold s1 (s2 :: rest2) cur nextTmp params acc
        (fun _ _ h => by cases h; exact hp), blocksSize_append]
      unfold stepReuseSingle
      cases hc : classifyReuse l s1 with
      | none =>
        have ih := expandReuseStmts_size_ge l rel term cold (s2 :: rest2) cur nextTmp params (s1 :: acc)
        simp only [blocksSize_eq_sum, List.map_nil, List.sum_nil, List.length_cons] at ih ⊢
        omega
      | some site =>
        cases site with
        | reset dst x idx lay cls mask =>
          have ih := expandReuseStmts_size_ge l rel term cold (s2 :: rest2) (cur + 4)
            (nextTmp + 2 + (deadFields lay.nobj mask).length) [dst] []
          simp only [blocksSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Lir.Block.size, List.size_toArray, List.length_reverse, List.length_nil, List.length_cons] at ih ⊢
          omega
        | resetU dst x _ lay cls mask =>
          have ih := expandReuseStmts_size_ge l rel term cold (s2 :: rest2) cur
            (nextTmp + (deadFields lay.nobj mask).length) params
            ((mkDeadLoads x nextTmp (deadFields lay.nobj mask) ++
              mkShellStores x (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1) lay.nobj ++
              mkDeadDecs l.decProc nextTmp (deadFields lay.nobj mask) ++
              [Lir.Stmt.assign dst (.arg (.v x))]).reverse ++ acc)
          simp only [blocksSize_eq_sum, List.map_nil, List.sum_nil, List.length_append,
            List.length_reverse, List.length_cons, List.length_nil] at ih ⊢
          omega
        | reuse dst slot _ lay cls args =>
          have ih := expandReuseStmts_size_ge l rel term cold (s2 :: rest2) (cur + 7) (nextTmp + 5) [dst]
            ((Lir.Stmt.store .w64 (cellAddr dst) (.imm (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1)) ::
              mkFieldStores dst 0 args).reverse)
          simp only [blocksSize_eq_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Lir.Block.size, List.size_toArray, List.length_reverse, List.length_cons] at ih ⊢
          omega
        | reuseU dst slot _ lay cls args =>
          have ih := expandReuseStmts_size_ge l rel term cold (s2 :: rest2) cur nextTmp params
            ((Lir.Stmt.store .w64 (cellAddr slot 0) (.imm (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1)) ::
              mkFieldStores slot 0 args ++ [Lir.Stmt.assign dst (.arg (.v slot))]).reverse ++ acc)
          simp only [blocksSize_eq_sum, List.map_nil, List.sum_nil, List.length_append,
            List.length_reverse, List.length_cons, List.length_nil] at ih ⊢
          omega
termination_by ss.length

private theorem expandReuseBlocks_size_ge (l : Layout) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp : Nat),
      blocksSize bs ≤ blocksSize (expandReuseBlocks l rel bs cur nextTmp)
  | [], _, _ => Nat.le_refl _
  | b :: bs, cur, nextTmp => by
    unfold expandReuseBlocks
    rw [blocksSize_append]
    have h1 : b.size ≤ blocksSize (expandReuseBlock l rel cur nextTmp b).1 := by
      have h := expandReuseStmts_size_ge l rel b.term b.cold b.body.toList cur nextTmp b.params []
      simpa [Lir.Block.size, expandReuseBlock] using h
    have h2 := expandReuseBlocks_size_ge l rel bs (cur + 1 + reuseBlockExtra l b)
      (expandReuseBlock l rel cur nextTmp b).2
    simp only [blocksSize_eq_sum, List.map_cons, List.sum_cons] at h1 h2 ⊢
    omega

theorem inlineReuseFunc_size_ge (l : Layout) (F : Lir.Func) :
    F.size ≤ (inlineReuseFunc l F).size := by
  have h := expandReuseBlocks_size_ge l (newReuseLabel l F) F.blocks.toList 0 (freshBase F)
  simpa [Lir.Func.size, inlineReuseFunc_eq_spec, blocksSize, Array.foldl_toList] using h

theorem inlineReuseProgram_size_ge (l : Layout) (p : Lir.Program) :
    p.size ≤ (inlineReuseProgram l p).size := by
  unfold Lir.Program.size inlineReuseProgram
  have hfold : ∀ (xs ys : List Lir.Func),
      (hlen : xs.length = ys.length) →
      (∀ i (hi : i < xs.length), xs[i].size ≤ (ys[i]'(by omega)).size) →
      ∀ init, xs.foldl (fun n f => n + f.size) init ≤ ys.foldl (fun n f => n + f.size) init := by
    intro xs
    induction xs with
    | nil =>
      intro ys hlen _ init
      cases ys with
      | nil => exact Nat.le_refl _
      | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro ys hlen hle init
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.foldl_cons]
        have h0 : x.size ≤ y.size := hle 0 (by simp)
        have hstep : init + x.size ≤ init + y.size := Nat.add_le_add_left h0 init
        have hrec := ih ys (by simpa using hlen) (fun i hi => hle (i + 1) (by simpa using Nat.succ_lt_succ hi))
          (init + y.size)
        have hmono : ∀ (zs : List Lir.Func) {a b : Nat}, a ≤ b →
            zs.foldl (fun n f => n + f.size) a ≤ zs.foldl (fun n f => n + f.size) b := by
          intro zs
          induction zs with
          | nil => intro _ _ h; exact h
          | cons z zs ihz => intro a b h; exact ihz (Nat.add_le_add_right h z.size)
        exact Nat.le_trans (hmono xs hstep) hrec
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  refine hfold _ _ (by simp) ?_ 0
  intro i hi
  have hi' : i < p.funcs.size := by simpa using hi
  simp only [Array.getElem_toList, Array.getElem_mapIdx]
  split
  · exact inlineReuseFunc_size_ge l p.funcs[i]
  · exact Nat.le_refl _

theorem fuelFor_inlineCore_le_inline (l : Layout) (raw : Lir.Program) (k : Nat) :
    Lir.fuelFor (inlineCoreProgram l raw) k ≤ Lir.fuelFor (inlineProgram l raw) k := by
  unfold Lir.fuelFor inlineProgram
  have h := inlineReuseProgram_size_ge l (inlineCoreProgram l raw)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)

end ReuseChunkPos

end IxCC.Cfg.Rc.ArrayInline
