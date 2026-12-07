import IxCC.Cfg.Rc.StaticFree
import IxCC.Cfg.Rc.Proof.Prune

/-! # Semantic preservation of `Cfg.Rc.StaticFree` (inlining & dead-proc pruning)

Proves:
1. `StaticFree.inlineProgram_sim` / `inlineProgram_sim_clock`: inlining count-free `freeLeafProc`,
   `freeDeepWrapper`, and `resetDWrapper` sites in source functions (`f < l.sourceCount`) preserves
   exact `Lir.eval` execution with zero heap invariant.
2. `StaticFree.fuelFor_le_inlineProgram`: `StaticFree.inlineProgram` is size-non-decreasing.
3. `StaticFree.pruneDeadStaticFree_eval_eq`: replacing uncalled procedures in
   `[l.staticFreeBase, l.staticFreeBase + 3 + l.ctors.length)` with 1-block `.trap` stubs preserves
   exact 0-charge `Lir.eval` equality.
4. `StaticFree.fuelFor_le_mul_pruneDeadBoth`: combined disjoint size bound (`≤ 1280×`) across
   `Prune.pruneDeadRuntime` (indices `≤ l.isUniqueProc`) and `StaticFree.pruneDeadStaticFree`
   (indices `≥ l.staticFreeBase`). -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.StaticFree

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Inline (freshBase cellAddr deadFields mkShellStores mkDeadLoads mkDeadDecs
  relabelEdge relabelTerm AgreeBelow maxVReg blockMax stmtMax termMax argsMax
  DecLoopShape mkResetUWrapper_decLoopShape deadFrom deadFrom_zero deadFrom_eq_nil deadFrom_step
  loadFieldsMem loadFieldsMem_length loadFieldsMem_sublist writeShellMem
  exec_mkDeadLoads exec_loadOld exec_mkShellStores mkDeadLoads_length mkShellStores_length
  mkDeadDecs_length deadFields_lt reaches_of_star_reuse)

/-! ## Runtime precondition & basic lookup lemmas -/

structure StaticFreeRuntime (l : Layout) (p : Lir.Program) : Prop where
  freeDeepProc : p.funcs[l.freeDeepProc]? = some Rt.Rc.Gen.freeDeep
  freeDeepWrap : p.funcs[l.freeDeepWrapper]? = some (freeDeepWrapperFunc l.freeDeepProc)
  freeLeafProc : p.funcs[l.freeLeafProc]? = some Rt.Rc.Gen.freeLeaf
  resetDWrap : ∀ i c cls, l.ctors[i]? = some c →
    (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? = some cls →
    p.funcs[l.resetDWrapper i]? =
      some (mkResetUWrapper l.freeDeepProc (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls)

private theorem freeDeep_params : Rt.Rc.Gen.freeDeep.params = [0] := rfl
private theorem freeDeep_blk0 : Rt.Rc.Gen.freeDeep.blocks[0]? =
    some ({ term := .jump ⟨1, [.v 0, .imm 0]⟩ } : Lir.Block) := rfl
private theorem freeDeep_blk1 : Rt.Rc.Gen.freeDeep.blocks[1]? =
    some ({ params := [1, 2], term := .br .tnz .w64 (.v 1) (.imm 1) ⟨3, [.v 2]⟩ ⟨2, []⟩ } : Lir.Block) := rfl
private theorem freeDeep_blk3 : Rt.Rc.Gen.freeDeep.blocks[3]? =
    some ({ params := [8], term := .br .eq .w64 (.v 8) (.imm 0) ⟨7, []⟩ ⟨4, []⟩ } : Lir.Block) := rfl
private theorem freeDeep_blk7 : Rt.Rc.Gen.freeDeep.blocks[7]? =
    some ({ term := .ret [] } : Lir.Block) := rfl
private theorem freeLeaf_params : Rt.Rc.Gen.freeLeaf.params = [0] := rfl
private theorem freeLeaf_blk0 : Rt.Rc.Gen.freeLeaf.blocks[0]? =
    some ({ term := .br .tnz .w64 (.v 0) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ } : Lir.Block) := rfl
private theorem freeLeaf_blk1 : Rt.Rc.Gen.freeLeaf.blocks[1]? =
    some ({
      body := #[
        Lir.Stmt.assign 1 (.load .w8 .zero (Rt.Rc.Procs.cellAddr 0 1)),
        Lir.Stmt.assign 2 (.load .w64 .zero { base := some .ctx, index := some (1, .eight) }),
        Lir.Stmt.store .w64 (Rt.Rc.Procs.cellAddr 0) (.v 2),
        Lir.Stmt.store .w64 { base := some .ctx, index := some (1, .eight) } (.v 0)]
      term := .ret [.imm 1] } : Lir.Block) := rfl
private theorem freeLeaf_blk2 : Rt.Rc.Gen.freeLeaf.blocks[2]? =
    some ({ term := .ret [.imm 1] } : Lir.Block) := rfl

theorem inlineProgram_main (l : Layout) (p : Lir.Program) : (inlineProgram l p).main = p.main := rfl

theorem inlineProgram_funcs_size (l : Layout) (p : Lir.Program) :
    (inlineProgram l p).funcs.size = p.funcs.size := by
  simp [inlineProgram]

theorem inlineProgram_get_lt (l : Layout) (p : Lir.Program) {f : Nat} (hlt : f < l.sourceCount) :
    (inlineProgram l p).funcs[f]? = (p.funcs[f]?).map (inlineFunc l) := by
  simp only [inlineProgram, Array.getElem?_mapIdx]
  cases p.funcs[f]? with
  | none => simp
  | some F => simp [hlt]

theorem inlineProgram_get_ge (l : Layout) (p : Lir.Program) {f : Nat} (hge : l.sourceCount ≤ f) :
    (inlineProgram l p).funcs[f]? = p.funcs[f]? := by
  simp only [inlineProgram, Array.getElem?_mapIdx]
  cases p.funcs[f]? with
  | none => simp
  | some F => simp [Nat.not_lt.mpr hge]

theorem inlineProgram_push (l : Layout) (p : Lir.Program) (fn : Lir.Func)
    (hsrc : l.sourceCount ≤ p.funcs.size) :
    inlineProgram l { p with funcs := p.funcs.push fn } =
      { inlineProgram l p with funcs := (inlineProgram l p).funcs.push fn } := by
  simp [inlineProgram, Array.mapIdx_push, Nat.not_lt.mpr hsrc]

theorem inlineFunc_params (l : Layout) (F : Lir.Func) : (inlineFunc l F).params = F.params := rfl
theorem inlineFunc_results (l : Layout) (F : Lir.Func) : (inlineFunc l F).results = F.results := rfl
theorem inlineFunc_conv (l : Layout) (F : Lir.Func) : (inlineFunc l F).conv = F.conv := rfl

/-! ## Classification inversion lemmas -/

theorem classify_eq_freeLeaf {l : Layout} {s : Lir.Stmt} {dst x : Lir.VReg}
    (h : classify l s = some (.freeLeaf dst x)) :
    s = .call [dst] l.freeLeafProc [.v x] := by
  unfold classify at h
  cases s with
  | assign _ _ | limb _ _ _ | store _ _ _ => cases h
  | call rs f as =>
    cases rs with
    | nil => cases h
    | cons d rs' =>
      cases rs' with
      | cons _ _ => cases h
      | nil =>
        by_cases h1 : (f == l.freeLeafProc) = true
        · simp only [h1, ↓reduceIte] at h
          cases as with
          | nil => cases h
          | cons a1 as1 =>
            cases a1 with
            | imm _ => cases h
            | v x' =>
              cases as1 with
              | cons _ _ => cases h
              | nil =>
                simp only [Option.some.injEq, SfSite.freeLeaf.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                rw [beq_iff_eq.mp h1]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h2 : (f == l.freeDeepWrapper) = true
          · simp only [h2, ↓reduceIte] at h
            cases as with
            | nil => cases h
            | cons a1 as1 =>
              cases a1 <;> (try cases as1) <;> cases h
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases hc : l.ctors[f - l.resetDWrapper 0]? with
              | none => simp [hc] at h
              | some c =>
                cases as with
                | nil => simp [hc] at h
                | cons a1 as1 =>
                  cases a1 with
                  | imm _ => simp [hc] at h
                  | v _ =>
                    cases as1 with
                    | nil => simp [hc] at h
                    | cons a2 as2 =>
                      cases a2 with
                      | v _ => simp [hc] at h
                      | imm _ =>
                        cases as2 with
                        | cons _ _ => simp [hc] at h
                        | nil =>
                          simp only [hc] at h
                          cases hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? with
                          | none => simp [hcls] at h
                          | some cls => simp only [hcls] at h; split at h <;> cases h
            · cases h

theorem classify_eq_freeDeep {l : Layout} {s : Lir.Stmt} {dst x : Lir.VReg}
    (h : classify l s = some (.freeDeep dst x)) :
    s = .call [dst] l.freeDeepWrapper [.v x] := by
  unfold classify at h
  cases s with
  | assign _ _ | limb _ _ _ | store _ _ _ => cases h
  | call rs f as =>
    cases rs with
    | nil => cases h
    | cons d rs' =>
      cases rs' with
      | cons _ _ => cases h
      | nil =>
        by_cases h1 : (f == l.freeLeafProc) = true
        · simp only [h1, ↓reduceIte] at h
          cases as with
          | nil => cases h
          | cons a1 as1 => cases a1 <;> (try cases as1) <;> cases h
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h2 : (f == l.freeDeepWrapper) = true
          · simp only [h2, ↓reduceIte] at h
            cases as with
            | nil => cases h
            | cons a1 as1 =>
              cases a1 with
              | imm _ => cases h
              | v x' =>
                cases as1 with
                | cons _ _ => cases h
                | nil =>
                  simp only [Option.some.injEq, SfSite.freeDeep.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  rw [beq_iff_eq.mp h2]
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases hc : l.ctors[f - l.resetDWrapper 0]? with
              | none => simp [hc] at h
              | some c =>
                cases as with
                | nil => simp [hc] at h
                | cons a1 as1 =>
                  cases a1 with
                  | imm _ => simp [hc] at h
                  | v _ =>
                    cases as1 with
                    | nil => simp [hc] at h
                    | cons a2 as2 =>
                      cases a2 with
                      | v _ => simp [hc] at h
                      | imm _ =>
                        cases as2 with
                        | cons _ _ => simp [hc] at h
                        | nil =>
                          simp only [hc] at h
                          cases hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? with
                          | none => simp [hcls] at h
                          | some cls => simp only [hcls] at h; split at h <;> cases h
            · cases h

theorem classify_eq_resetD {l : Layout} {s : Lir.Stmt} {dst x : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask : UInt64}
    (h : classify l s = some (.resetD dst x idx lay cls mask)) :
    ∃ c, l.ctors[idx]? = some c ∧
      s = .call [dst] (l.resetDWrapper idx) [.v x, .imm mask] ∧
      lay = Rt.Rc.CellLayout.ofFields c.arity c.tag ∧
      lay.cls? = some cls ∧ lay.ok = true ∧ dst ≠ x := by
  unfold classify at h
  cases s with
  | assign _ _ | limb _ _ _ | store _ _ _ => cases h
  | call rs f as =>
    cases rs with
    | nil => cases h
    | cons d rs' =>
      cases rs' with
      | cons _ _ => cases h
      | nil =>
        by_cases h1 : (f == l.freeLeafProc) = true
        · simp only [h1, ↓reduceIte] at h
          cases as with
          | nil => cases h
          | cons a1 as1 => cases a1 <;> (try cases as1) <;> cases h
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h2 : (f == l.freeDeepWrapper) = true
          · simp only [h2, ↓reduceIte] at h
            cases as with
            | nil => cases h
            | cons a1 as1 => cases a1 <;> (try cases as1) <;> cases h
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h3 : (l.resetDWrapper 0 ≤ f && f < l.resetDWrapper l.ctors.length) = true
            · simp only [h3, ↓reduceIte] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
              cases hc : l.ctors[f - l.resetDWrapper 0]? with
              | none => simp [hc] at h
              | some c =>
                cases as with
                | nil => simp [hc] at h
                | cons a1 as1 =>
                  cases a1 with
                  | imm _ => simp [hc] at h
                  | v x' =>
                    cases as1 with
                    | nil => simp [hc] at h
                    | cons a2 as2 =>
                      cases a2 with
                      | v _ => simp [hc] at h
                      | imm m' =>
                        cases as2 with
                        | cons _ _ => simp [hc] at h
                        | nil =>
                          simp only [hc] at h
                          cases hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? with
                          | none => simp [hcls] at h
                          | some cls' =>
                            simp only [hcls] at h
                            split at h
                            · rename_i hcond
                              simp only [Option.some.injEq, SfSite.resetD.injEq] at h
                              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
                              simp only [Bool.and_eq_true, bne_iff_ne] at hcond
                              have hfEq : (f : Nat) = l.resetDWrapper (f - l.resetDWrapper 0) := by
                                dsimp only [Lir.FunId, Layout.resetDWrapper] at h3 ⊢; omega
                              exact ⟨c, hc, by rw [← hfEq], rfl, hcls, hcond.1, hcond.2⟩
                            · cases h
            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-! ## Layout, length, size-monotonicity, and `SfChunkPos` lemmas -/

theorem stepSingle_len_tmp (l : Layout) (cold : Bool) (s : Lir.Stmt) (cur nextTmp : Nat)
    (params : List Lir.VReg) (acc : List Lir.Stmt) :
    let r := stepSingle l cold s cur nextTmp params acc
    r.1.length = stmtExtra l s ∧ r.2.1 = cur + stmtExtra l s ∧ nextTmp ≤ r.2.2.1 := by
  dsimp only
  unfold stepSingle stmtExtra
  cases classify l s with
  | none => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | some site =>
    cases site with
    | freeLeaf _ _ => exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
    | freeDeep _ _ => exact ⟨rfl, rfl, Nat.le_refl _⟩
    | resetD _ _ _ _ _ _ => exact ⟨rfl, rfl, Nat.le_add_right _ _⟩

theorem expandStmts_length (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool) :
    ∀ (ss : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt),
      (expandStmts l rel term cold ss cur nextTmp params acc).1.length = 1 + stmtsExtra l ss ∧
      nextTmp ≤ (expandStmts l rel term cold ss cur nextTmp params acc).2
  | [], _, _, _, _ => ⟨rfl, Nat.le_refl _⟩
  | s :: rest, cur, nextTmp, params, acc => by
    unfold expandStmts stmtsExtra
    have h1 := stepSingle_len_tmp l cold s cur nextTmp params acc
    dsimp only at h1
    let r := stepSingle l cold s cur nextTmp params acc
    have h2 := expandStmts_length l rel term cold rest r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
    refine ⟨?_, Nat.le_trans h1.2.2 h2.2⟩
    simp only [List.length_append]
    have hl1 : r.1.length = stmtExtra l s := h1.1
    have hl2 : (expandStmts l rel term cold rest r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2).1.length =
        1 + stmtsExtra l rest := h2.1
    change r.1.length + (expandStmts l rel term cold rest r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2).1.length = _
    omega

theorem expandBlocks_length (l : Layout) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp : Nat),
      (expandBlocks l rel bs cur nextTmp).length = bs.length + (bs.map (blockExtra l)).sum
  | [], _, _ => rfl
  | b :: bs, cur, nextTmp => by
    unfold expandBlocks
    have h1 := (expandStmts_length l rel b.term b.cold b.body.toList cur nextTmp b.params []).1
    have h2 := expandBlocks_length l rel bs (cur + 1 + blockExtra l b) (expandBlock l rel cur nextTmp b).2
    simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    have h1' : (expandBlock l rel cur nextTmp b).1.length = 1 + blockExtra l b := h1
    omega

theorem newLabel_succ (l : Layout) (F : Lir.Func) {i : Nat} {B : Lir.Block}
    (hi : F.blocks[i]? = some B) :
    newLabel l F (i + 1) = newLabel l F i + 1 + blockExtra l B := by
  unfold newLabel
  have hget : (F.blocks.toList.map (blockExtra l))[i]? = some (blockExtra l B) := by
    rw [List.getElem?_map, Array.getElem?_toList, hi]; rfl
  rw [List.take_add_one, hget]
  simp only [Option.toList_some, List.sum_append, List.sum_singleton]
  omega

theorem newLabel_mono (l : Layout) (F : Lir.Func) {i j : Nat} (h : i ≤ j) :
    newLabel l F i ≤ newLabel l F j := by
  unfold newLabel
  have hsum : ((F.blocks.toList.map (blockExtra l)).take i).sum ≤
      ((F.blocks.toList.map (blockExtra l)).take j).sum := by
    have hsplit : (F.blocks.toList.map (blockExtra l)).take j =
        (F.blocks.toList.map (blockExtra l)).take i ++
        ((F.blocks.toList.map (blockExtra l)).take j).drop i := by
      have h1 := (List.take_append_drop i ((F.blocks.toList.map (blockExtra l)).take j)).symm
      rw [List.take_take, Nat.min_eq_left h] at h1
      exact h1
    rw [hsplit, List.sum_append]
    omega
  omega

theorem newLabel_le_iff (l : Layout) (F : Lir.Func) {i j : Nat} :
    newLabel l F i ≤ newLabel l F j ↔ i ≤ j := by
  constructor
  · intro hle
    rcases Nat.lt_or_ge j i with hgt | h
    · have h1 := newLabel_mono l F (Nat.le_of_lt hgt)
      unfold newLabel at hle h1
      have hsum : ((F.blocks.toList.map (blockExtra l)).take j).sum ≤
          ((F.blocks.toList.map (blockExtra l)).take i).sum := by
        have hsplit : (F.blocks.toList.map (blockExtra l)).take i =
            (F.blocks.toList.map (blockExtra l)).take j ++
            ((F.blocks.toList.map (blockExtra l)).take i).drop j := by
          have h2 := (List.take_append_drop j ((F.blocks.toList.map (blockExtra l)).take i)).symm
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hgt)] at h2
          exact h2
        rw [hsplit, List.sum_append]; omega
      omega
    · exact h
  · exact newLabel_mono l F

theorem newLabel_end_le_iff (l : Layout) (F : Lir.Func) {b t : Nat} {B : Lir.Block}
    (hb : F.blocks[b]? = some B) :
    newLabel l F t ≤ newLabel l F b + blockExtra l B ↔ t ≤ b := by
  constructor
  · intro hle
    rcases Nat.lt_or_ge b t with hgt | h
    · have h1 := newLabel_mono l F hgt
      rw [newLabel_succ l F hb] at h1
      omega
    · exact h
  · intro htb
    have h1 := newLabel_mono l F htb
    omega

theorem newLabel_oob (l : Layout) (F : Lir.Func) {t : Nat} (ht : F.blocks.size ≤ t) :
    (inlineFunc l F).blocks[newLabel l F t]? = none := by
  apply Array.getElem?_eq_none
  have hlen : (inlineFunc l F).blocks.size =
      F.blocks.size + (F.blocks.toList.map (blockExtra l)).sum := by
    simp [inlineFunc, expandBlocks_length]
  rw [hlen]
  have htake : (F.blocks.toList.map (blockExtra l)).take t = F.blocks.toList.map (blockExtra l) :=
    List.take_of_length_le (by simp [ht])
  unfold newLabel
  rw [htake]; omega

theorem expandBlocks_at (l : Layout) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp i : Nat) (B : Lir.Block),
      bs[i]? = some B →
      ∃ tmp0, nextTmp ≤ tmp0 ∧
        ∀ (k : Nat) (blk : Lir.Block),
          (expandBlock l rel (cur + i + ((bs.map (blockExtra l)).take i).sum) tmp0 B).1[k]? = some blk →
          (expandBlocks l rel bs cur nextTmp)[i + ((bs.map (blockExtra l)).take i).sum + k]? = some blk
  | [], _, _, _, _, h => by simp at h
  | b :: bs, cur, nextTmp, 0, B, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨nextTmp, Nat.le_refl _, fun k blk hk => ?_⟩
    simp only [List.take_zero, List.sum_nil, Nat.add_zero, Nat.zero_add] at hk ⊢
    unfold expandBlocks
    have hlt := (List.getElem?_eq_some_iff.mp hk).1
    rw [List.getElem?_append_left hlt]
    exact hk
  | b :: bs, cur, nextTmp, i + 1, B, h => by
    simp only [List.getElem?_cons_succ] at h
    have hlen := expandStmts_length l rel b.term b.cold b.body.toList cur nextTmp b.params []
    obtain ⟨tmp0, htmp, hrec⟩ :=
      expandBlocks_at l rel bs (cur + 1 + blockExtra l b) (expandBlock l rel cur nextTmp b).2 i B h
    refine ⟨tmp0, Nat.le_trans hlen.2 htmp, fun k blk hk => ?_⟩
    have hcur : cur + (i + 1) + (((b :: bs).map (blockExtra l)).take (i + 1)).sum =
        (cur + 1 + blockExtra l b) + i + ((bs.map (blockExtra l)).take i).sum := by
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons]; omega
    rw [hcur] at hk
    have hr := hrec k blk hk
    unfold expandBlocks
    have hblen : (expandBlock l rel cur nextTmp b).1.length = 1 + blockExtra l b := hlen.1
    have hidx : (i + 1) + (((b :: bs).map (blockExtra l)).take (i + 1)).sum + k =
        (expandBlock l rel cur nextTmp b).1.length + (i + ((bs.map (blockExtra l)).take i).sum + k) := by
      rw [hblen]; simp only [List.map_cons, List.take_succ_cons, List.sum_cons]; omega
    rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hr

/-! ### Size monotonicity (`fuelFor_le_inlineProgram`) -/

private theorem expandStmts_size_ge (l : Layout) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) :
    ∀ (ss : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt),
      acc.length + ss.length + 1 ≤
        ((expandStmts l rel term cold ss cur nextTmp params acc).1.map Lir.Block.size).sum
  | [], _, _, _, acc => by
    simp [expandStmts, Lir.Block.size]
  | s :: rest, cur, nextTmp, params, acc => by
    unfold expandStmts stepSingle
    cases classify l s with
    | none =>
      have ih := expandStmts_size_ge l rel term cold rest cur nextTmp params (s :: acc)
      simp only [List.nil_append, List.length_cons] at ih ⊢
      omega
    | some site =>
      cases site with
      | freeLeaf dst x =>
        have ih := expandStmts_size_ge l rel term cold rest (cur + 2) (nextTmp + 2) []
          [Lir.Stmt.assign dst (.arg (.imm 1))]
        dsimp only at ih ⊢
        simp only [List.cons_append, List.nil_append, List.map_cons, List.sum_cons,
          Lir.Block.size, List.size_toArray, List.length_reverse, List.length_cons,
          List.length_nil] at ih ⊢
        omega
      | freeDeep dst x =>
        have ih := expandStmts_size_ge l rel term cold rest (cur + 2) nextTmp []
          [Lir.Stmt.assign dst (.arg (.imm 1))]
        dsimp only at ih ⊢
        simp only [List.cons_append, List.nil_append, List.map_cons, List.sum_cons,
          Lir.Block.size, List.size_toArray, List.length_reverse, List.length_cons,
          List.length_nil] at ih ⊢
        omega
      | resetD dst x _ lay cls mask =>
        let dead := deadFields lay.nobj mask
        let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
        let stmts : List Lir.Stmt :=
          mkDeadLoads x nextTmp dead ++ mkShellStores x hdr lay.nobj ++
            mkDeadDecs l.freeDeepProc nextTmp dead ++ [Lir.Stmt.assign dst (.arg (.v x))]
        have ih := expandStmts_size_ge l rel term cold rest cur (nextTmp + dead.length) params
          (stmts.reverse ++ acc)
        have hlen : 1 ≤ stmts.length := by simp [stmts]; omega
        dsimp only [stmts, dead, hdr] at ih hlen ⊢
        simp only [List.nil_append, List.length_append, List.length_reverse, List.length_cons] at ih hlen ⊢
        omega

private theorem expandBlocks_size_ge (l : Layout) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp : Nat),
      (bs.map Lir.Block.size).sum ≤ ((expandBlocks l rel bs cur nextTmp).map Lir.Block.size).sum
  | [], _, _ => Nat.le_refl _
  | b :: bs, cur, nextTmp => by
    unfold expandBlocks
    have h1 := expandStmts_size_ge l rel b.term b.cold b.body.toList cur nextTmp b.params []
    have h2 := expandBlocks_size_ge l rel bs (cur + 1 + blockExtra l b) (expandBlock l rel cur nextTmp b).2
    simp only [expandBlock, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      Lir.Block.size, List.length_nil, Nat.zero_add, Array.length_toList] at h1 h2 ⊢
    omega

theorem func_size_le_inlineFunc (l : Layout) (F : Lir.Func) : F.size ≤ (inlineFunc l F).size := by
  rw [Inline.func_size_eq_sum, Inline.func_size_eq_sum]
  simpa [inlineFunc] using expandBlocks_size_ge l (newLabel l F) F.blocks.toList 0 (freshBase F)

private theorem list_sum_map_le {α : Type} (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    ∀ (xs : List α), (xs.map f).sum ≤ (xs.map g).sum
  | [] => Nat.le_refl _
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons]
    have hx := h x; have ih := list_sum_map_le f g h xs; omega

theorem program_size_le_inlineProgram (l : Layout) (p : Lir.Program) :
    p.size ≤ (inlineProgram l p).size := by
  rw [Inline.program_size_eq_sum, Inline.program_size_eq_sum]
  have hlen : p.funcs.toList.length = (inlineProgram l p).funcs.toList.length := by
    simp [inlineProgram]
  have hpt : ∀ (xs ys : List Lir.Func), xs.length = ys.length →
      (∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i].size ≤ ys[i].size) →
      (xs.map Lir.Func.size).sum ≤ (ys.map Lir.Func.size).sum := by
    intro xs; induction xs with
    | nil => intro ys hy _; cases ys with | nil => exact Nat.le_refl _ | cons _ _ => simp at hy
    | cons x xs ih =>
      intro ys hy hle
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        simp only [List.map_cons, List.sum_cons]
        have h0 : x.size ≤ y.size := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        have hr := ih ys (Nat.succ.inj hy) fun i hx hy' =>
          hle (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy')
        omega
  apply hpt _ _ hlen
  intro i hx hy
  simp only [Array.getElem_toList, inlineProgram, Array.getElem_mapIdx]
  split
  · exact func_size_le_inlineFunc l _
  · exact Nat.le_refl _

theorem fuelFor_le_inlineProgram (l : Layout) (p : Lir.Program) (k : Nat) :
    Lir.fuelFor p k ≤ Lir.fuelFor (inlineProgram l p) k := by
  unfold Lir.fuelFor
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (program_size_le_inlineProgram l p) 1)

/-! ### `SfChunkAt` / `SfChunkPos` cursor invariant -/

structure SfChunkAt (l : Layout) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat)
    (tmp : Nat) (params : List Lir.VReg) (acc rest : List Lir.Stmt) : Prop where
  bLookup : F.blocks[b]? = some B
  tmpGe : freshBase F ≤ tmp
  split : B.body.toList = (B.body.toList.take rawPos) ++ rest
  posLe : rawPos ≤ B.body.size
  blocksMatch : ∀ k blk,
    (expandStmts l (newLabel l F) B.term B.cold rest inLbl tmp params acc).1[k]? = some blk →
    (inlineFunc l F).blocks[inLbl + k]? = some blk
  inPosEq : inPos = acc.length
  endLbl : inLbl + stmtsExtra l rest = newLabel l F b + blockExtra l B

def SfChunkPos (l : Layout) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat) : Prop :=
  ∃ tmp params acc rest, SfChunkAt l F b B rawPos inLbl inPos tmp params acc rest

namespace SfChunkPos

theorem firstBlock_of_expandStmts (l : Layout) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) :
    ∀ (ss : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt),
    ∃ blk post,
      (expandStmts l rel term cold ss cur nextTmp params acc).1[0]? = some blk ∧
      blk.params = params ∧
      blk.body.toList = acc.reverse ++ post ∧
      (∀ s rest', ss = s :: rest' → classify l s = none → post.head? = some s) ∧
      (ss = [] → post = [] ∧ blk.term = relabelTerm rel term)
  | [], _, _, _, _ =>
    ⟨_, [], rfl, rfl, (by simp), (fun _ _ h _ => by cases h), (fun _ => ⟨rfl, rfl⟩)⟩
  | s :: rest, cur, nextTmp, params, acc => by
    unfold expandStmts stepSingle
    cases hc : classify l s with
    | none =>
      dsimp only [List.nil_append]
      obtain ⟨blk, post, h0, hpar, hbody, _, _⟩ :=
        firstBlock_of_expandStmts l rel term cold rest cur nextTmp params (s :: acc)
      refine ⟨blk, s :: post, h0, hpar, ?_, ?_, fun h => by cases h⟩
      · simpa [List.reverse_cons, List.append_assoc] using hbody
      · intro s' r' heq _; cases heq; rfl
    | some site =>
      cases site with
      | freeLeaf dst x =>
        dsimp only [List.cons_append]
        exact ⟨_, [], rfl, rfl, (by simp),
          (fun _ _ h hnc => by cases h; rw [hc] at hnc; cases hnc), (fun h => by cases h)⟩
      | freeDeep dst x =>
        dsimp only [List.cons_append]
        exact ⟨_, [], rfl, rfl, (by simp),
          (fun _ _ h hnc => by cases h; rw [hc] at hnc; cases hnc), (fun h => by cases h)⟩
      | resetD dst x _ lay cls mask =>
        dsimp only [List.nil_append]
        let dead := deadFields lay.nobj mask
        let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
        let bodyStmts : List Lir.Stmt :=
          mkDeadLoads x nextTmp dead ++ mkShellStores x hdr lay.nobj ++
            mkDeadDecs l.freeDeepProc nextTmp dead ++ [Lir.Stmt.assign dst (.arg (.v x))]
        obtain ⟨blk, post, h0, hpar, hbody, _, _⟩ :=
          firstBlock_of_expandStmts l rel term cold rest cur (nextTmp + dead.length) params
            (bodyStmts.reverse ++ acc)
        refine ⟨blk, bodyStmts ++ post, h0, hpar, ?_, ?_, fun h => by cases h⟩
        · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hbody
        · intro _ _ h hnc; cases h; rw [hc] at hnc; cases hnc

theorem entry (l : Layout) (F : Lir.Func) {b : Lir.Label} {B : Lir.Block}
    (hb : F.blocks[b]? = some B) : SfChunkPos l F b B 0 (newLabel l F b) 0 := by
  have hbList : F.blocks.toList[b]? = some B := by simpa using hb
  obtain ⟨tmp0, htmp, hblk⟩ :=
    expandBlocks_at l (newLabel l F) F.blocks.toList 0 (freshBase F) b B hbList
  refine ⟨tmp0, B.params, [], B.body.toList, {
    bLookup := hb
    tmpGe := htmp
    split := by simp
    posLe := Nat.zero_le _
    blocksMatch := fun k blk hk => by
      have h0 := hblk k blk (by simpa [newLabel, expandBlock] using hk)
      simpa [inlineFunc, newLabel] using h0
    inPosEq := rfl
    endLbl := rfl }⟩

theorem entry_params (l : Layout) (F : Lir.Func) {b : Lir.Label} {B : Lir.Block}
    (hb : F.blocks[b]? = some B) :
    ∃ B', (inlineFunc l F).blocks[newLabel l F b]? = some B' ∧ B'.params = B.params := by
  have hbList : F.blocks.toList[b]? = some B := by simpa using hb
  obtain ⟨tmp0, _, hblk0⟩ :=
    expandBlocks_at l (newLabel l F) F.blocks.toList 0 (freshBase F) b B hbList
  obtain ⟨blk0, _, h0, hp0, _, _, _⟩ :=
    firstBlock_of_expandStmts l (newLabel l F) B.term B.cold B.body.toList (newLabel l F b) tmp0 B.params []
  have h2 : (inlineFunc l F).blocks[newLabel l F b]? = some blk0 := by
    have := hblk0 0 blk0 (by simpa [newLabel, expandBlock] using h0)
    simpa [inlineFunc, newLabel] using this
  exact ⟨blk0, h2, hp0⟩

theorem rest_cons {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos tmp : Nat} {params : List Lir.VReg} {acc rest : List Lir.Stmt}
    (cp : SfChunkAt l F b B rawPos inLbl inPos tmp params acc rest)
    (hlt : rawPos < B.body.size) :
    ∃ rest', rest = B.body[rawPos] :: rest' := by
  have hlen : (B.body.toList.take rawPos).length = rawPos := by
    rw [List.length_take]; simp; omega
  cases hrest : rest with
  | nil =>
    have := congrArg List.length cp.split
    rw [hrest, List.append_nil, hlen] at this
    simp only [Array.length_toList] at this; omega
  | cons s rest' =>
    have hget : B.body.toList[rawPos]? = some s := by
      rw [cp.split, hrest, List.getElem?_append_right (by omega), hlen]; simp
    simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    exact ⟨rest', by rw [hget]⟩

theorem rest_nil {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos tmp : Nat} {params : List Lir.VReg} {acc rest : List Lir.Stmt}
    (cp : SfChunkAt l F b B rawPos inLbl inPos tmp params acc rest)
    (heq : rawPos = B.body.size) : rest = [] := by
  have := congrArg List.length cp.split
  rw [List.length_append, List.length_take] at this
  simp only [Array.length_toList] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem step_normal {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos tmp : Nat} {params : List Lir.VReg} {acc rest : List Lir.Stmt}
    (cp : SfChunkAt l F b B rawPos inLbl inPos tmp params acc rest)
    {s : Lir.Stmt} {rest' : List Lir.Stmt} (hrest : rest = s :: rest')
    (hnc : classify l s = none) (hlt : rawPos < B.body.size) (hget : B.body[rawPos] = s) :
    (∃ blk, (inlineFunc l F).blocks[inLbl]? = some blk ∧
      inPos < blk.body.size ∧ blk.body[inPos]? = some s) ∧
    SfChunkPos l F b B (rawPos + 1) inLbl (inPos + 1) := by
  obtain ⟨blk, post, h0, _, hbody, hhead, _⟩ :=
    firstBlock_of_expandStmts l (newLabel l F) B.term B.cold rest inLbl tmp params acc
  have hblk : (inlineFunc l F).blocks[inLbl]? = some blk := by
    simpa using cp.blocksMatch 0 blk h0
  have hpost := hhead s rest' hrest hnc
  cases post with
  | nil => simp at hpost
  | cons s' post' =>
    simp only [List.head?_cons, Option.some.injEq] at hpost
    subst s'
    have hsz : inPos < blk.body.size := by
      have := congrArg List.length hbody
      simp only [Array.length_toList, List.length_append, List.length_reverse, List.length_cons] at this
      rw [cp.inPosEq]; omega
    have hstmt : blk.body[inPos]? = some s := by
      rw [← Array.getElem?_toList, hbody, cp.inPosEq,
        List.getElem?_append_right (by simp), List.length_reverse]; simp
    refine ⟨⟨blk, hblk, hsz, hstmt⟩, tmp, params, s :: acc, rest', {
      bLookup := cp.bLookup
      tmpGe := cp.tmpGe
      split := by
        have htake : B.body.toList.take (rawPos + 1) = B.body.toList.take rawPos ++ [s] := by
          rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hlt, hget]; simp
        rw [htake, List.append_assoc]; simpa [hrest] using cp.split
      posLe := by omega
      blocksMatch := fun k blk' hk => by
        apply cp.blocksMatch k blk'
        rw [hrest]; simpa [expandStmts, stepSingle, hnc] using hk
      inPosEq := by simp [cp.inPosEq]
      endLbl := by
        have := cp.endLbl
        rw [hrest] at this
        simpa [stmtsExtra, stmtExtra, hnc] using this }⟩

theorem at_term {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (cp0 : SfChunkPos l F b B rawPos inLbl inPos)
    (heq : rawPos = B.body.size) :
    ∃ blk, (inlineFunc l F).blocks[inLbl]? = some blk ∧
      inPos = blk.body.size ∧
      blk.term = relabelTerm (newLabel l F) B.term ∧
      inLbl = newLabel l F b + blockExtra l B := by
  obtain ⟨tmp, params, acc, rest, cp⟩ := cp0
  have hnil := rest_nil cp heq
  obtain ⟨blk, post, h0, _, hbody, _, hend⟩ :=
    firstBlock_of_expandStmts l (newLabel l F) B.term B.cold rest inLbl tmp params acc
  obtain ⟨rfl, hterm⟩ := hend hnil
  have hblk : (inlineFunc l F).blocks[inLbl]? = some blk := by
    simpa using cp.blocksMatch 0 blk h0
  have hsz : inPos = blk.body.size := by
    have := congrArg List.length hbody
    simp only [Array.length_toList, List.append_nil, List.length_reverse] at this
    rw [cp.inPosEq, this]
  have hlbl : inLbl = newLabel l F b + blockExtra l B := by
    have := cp.endLbl; rw [hnil] at this; simpa [stmtsExtra] using this
  exact ⟨blk, hblk, hsz, hterm, hlbl⟩

end SfChunkPos

/-! ## Simulation relation for `StaticFree.inlineProgram` -/

inductive SfFrameRel (l : Layout) (raw : Lir.Program) : Lir.Frame → Lir.Frame → Prop
  | runtime {fr : Lir.Frame} (hge : l.sourceCount ≤ fr.fn) :
      SfFrameRel l raw fr fr
  | emptySource {F : Lir.Func} {fr : Lir.Frame}
      (hlt : fr.fn < l.sourceCount)
      (hF : raw.funcs[fr.fn]? = some F)
      (hnone : F.blocks[fr.label]? = none) :
      SfFrameRel l raw fr fr
  | source {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame}
      (hlt : fr₁.fn < l.sourceCount)
      (hfn : fr₂.fn = fr₁.fn)
      (hF : raw.funcs[fr₁.fn]? = some F)
      (hcp : SfChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
      (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env)
      (hdsts : fr₂.dsts = fr₁.dsts) :
      SfFrameRel l raw fr₁ fr₂

inductive SfStackRel (l : Layout) (raw : Lir.Program) : List Lir.Frame → List Lir.Frame → Prop
  | nil : SfStackRel l raw [] []
  | cons {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
      (hfr : SfFrameRel l raw fr₁ fr₂)
      (hrest : SfStackRel l raw rest₁ rest₂) :
      SfStackRel l raw (fr₁ :: rest₁) (fr₂ :: rest₂)
  | consFreeDeep {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst x : Lir.VReg} {inLbl : Lir.Label}
      (hwrap : wrapFr.fn = l.freeDeepWrapper ∧ wrapFr.label = 0 ∧ wrapFr.pos = 1 ∧ wrapFr.dsts = [])
      (hlt : caller₁.fn < l.sourceCount)
      (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst])
      (hdsts₂ : caller₂.dsts = [])
      (hpos₂ : caller₂.label = inLbl + 1 ∧ caller₂.pos = 1)
      (hcallBlk : ∃ cb, (inlineFunc l F).blocks[inLbl + 1]? = some cb ∧
        cb.body = #[.call [] l.freeDeepProc [.v x]] ∧ cb.term = .jump ⟨inLbl + 2, []⟩)
      (hjoinBlk : ∃ jb, (inlineFunc l F).blocks[inLbl + 2]? = some jb ∧
        jb.params = [] ∧ 0 < jb.body.size ∧ jb.body[0]? = some (.assign dst (.arg (.imm 1))))
      (hcpNext : SfChunkPos l F caller₁.label B caller₁.pos (inLbl + 2) 1)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : SfStackRel l raw rest₁ rest₂) :
      SfStackRel l raw (wrapFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
  | consResetD {F W : Lir.Func} {B inBlk : Lir.Block} {wFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst x deadBase : Lir.VReg}
      {n base oldBase k i decBasePos : Nat} {xVal mask : Lir.Word} {inLbl : Lir.Label}
      (hW : raw.funcs[wFr.fn]? = some W)
      (hshape : DecLoopShape l.freeDeepProc n base oldBase W)
      (hwPos : wFr.label = base + 2 * k ∧ wFr.pos = 0 ∧ wFr.dsts = [])
      (hkLe : k ≤ n)
      (hw0 : wFr.env[0]? = some xVal)
      (hw1 : wFr.env[1]? = some mask)
      (hwvals : ∀ j < n, ∃ v, wFr.env[oldBase + j]? = some v)
      (hlt : caller₁.fn < l.sourceCount)
      (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst])
      (hdsts₂ : caller₂.dsts = [])
      (hinPos : caller₂.label = inLbl ∧ caller₂.pos = decBasePos + i)
      (hinBlk : (inlineFunc l F).blocks[inLbl]? = some inBlk)
      (hdrop : (deadFields n mask).drop i = deadFrom n mask k)
      (hiLe : i ≤ (deadFields n mask).length)
      (hdecs : ∀ idx < (deadFields n mask).length,
        inBlk.body[decBasePos + idx]? = some (.call [] l.freeDeepProc [.v (deadBase + idx)]))
      (hvals : ∀ idx, (hi : idx < (deadFields n mask).length) →
        caller₂.env[deadBase + idx]? = wFr.env[oldBase + (deadFields n mask)[idx]]?)
      (hx : caller₂.env[x]? = some xVal)
      (hfinPos : decBasePos + (deadFields n mask).length < inBlk.body.size)
      (hfinStmt : inBlk.body[decBasePos + (deadFields n mask).length]? = some (.assign dst (.arg (.v x))))
      (hcpNext : SfChunkPos l F caller₁.label B caller₁.pos inLbl (decBasePos + (deadFields n mask).length + 1))
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : SfStackRel l raw rest₁ rest₂) :
      SfStackRel l raw (wFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
  | consResetDCall {F W : Lir.Func} {B inBlk : Lir.Block} {wFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst x deadBase : Lir.VReg}
      {n base oldBase j i decBasePos : Nat} {xVal mask : Lir.Word} {inLbl : Lir.Label}
      (hW : raw.funcs[wFr.fn]? = some W)
      (hshape : DecLoopShape l.freeDeepProc n base oldBase W)
      (hwPos : wFr.label = base + 2 * j + 1 ∧ wFr.pos = 1 ∧ wFr.dsts = [])
      (hjLt : j < n)
      (hw0 : wFr.env[0]? = some xVal)
      (hw1 : wFr.env[1]? = some mask)
      (hwvals : ∀ q < n, ∃ v, wFr.env[oldBase + q]? = some v)
      (hlt : caller₁.fn < l.sourceCount)
      (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst])
      (hdsts₂ : caller₂.dsts = [])
      (hinPos : caller₂.label = inLbl ∧ caller₂.pos = decBasePos + i)
      (hinBlk : (inlineFunc l F).blocks[inLbl]? = some inBlk)
      (hdrop : (deadFields n mask).drop i = deadFrom n mask (j + 1))
      (hiLe : i ≤ (deadFields n mask).length)
      (hdecs : ∀ idx < (deadFields n mask).length,
        inBlk.body[decBasePos + idx]? = some (.call [] l.freeDeepProc [.v (deadBase + idx)]))
      (hvals : ∀ idx, (hi : idx < (deadFields n mask).length) →
        caller₂.env[deadBase + idx]? = wFr.env[oldBase + (deadFields n mask)[idx]]?)
      (hx : caller₂.env[x]? = some xVal)
      (hfinPos : decBasePos + (deadFields n mask).length < inBlk.body.size)
      (hfinStmt : inBlk.body[decBasePos + (deadFields n mask).length]? = some (.assign dst (.arg (.v x))))
      (hcpNext : SfChunkPos l F caller₁.label B caller₁.pos inLbl (decBasePos + (deadFields n mask).length + 1))
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : SfStackRel l raw rest₁ rest₂) :
      SfStackRel l raw (wFr :: caller₁ :: rest₁) (caller₂ :: rest₂)

def SfStateRel (l : Layout) (raw : Lir.Program) (s₁ s₂ : Lir.State) : Prop :=
  s₁.mem = s₂.mem ∧ s₁.ctx = s₂.ctx ∧ SfStackRel l raw s₁.stack s₂.stack ∧
  (∀ fr rest, s₁.stack = fr :: rest → fr.dsts = [])

private inductive SfMatchedStep (l : Layout) (raw : Lir.Program) (s₁ s₂ : Lir.State) : Prop
  | rawStuck (h : Lir.step raw s₁ = .stuck) : SfMatchedStep l raw s₁ s₂
  | rawStuckWithin {c₁ : Nat} (hc : c₁ ≤ 12) (h : Sem.Reaches (Lir.semStep raw) s₁ c₁ .stuck) :
      SfMatchedStep l raw s₁ s₂
  | sameFinal {r : Sem.Result (List Lir.Word × X86.Memory)}
      (hf₁ : Sem.Final (Lir.semStep raw s₁) r)
      (hf₂ : Sem.Final (Lir.semStep (inlineProgram l raw) s₂) r) :
      SfMatchedStep l raw s₁ s₂
  | sync {s₁' s₂' s₁'' s₂'' : Lir.State} {b₁ b₂ : Bool} {c₁ c₂ : Nat}
      (hs₁ : Lir.semStep raw s₁ = .next s₁' b₁)
      (hstar₁ : Sem.Star (Lir.semStep raw) s₁' c₁ s₁'')
      (hs₂ : Lir.semStep (inlineProgram l raw) s₂ = .next s₂' b₂)
      (hstar₂ : Sem.Star (Lir.semStep (inlineProgram l raw)) s₂' c₂ s₂'')
      (hchg : (if b₁ then 1 else 0) + c₁ ≤ (if b₂ then 1 else 0) + c₂ + 12)
      (hrel' : SfStateRel l raw s₁'' s₂'') :
      SfMatchedStep l raw s₁ s₂

/-! ## Helper lemmas for entering functions, returning, and `resetD` loop -/

private theorem enter_rel (l : Layout) (raw : Lir.Program) {g : Lir.FunId} {vs : List Lir.Word} :
    (∀ fr₁, Lir.enter raw g vs = some fr₁ →
      ∃ fr₂, Lir.enter (inlineProgram l raw) g vs = some fr₂ ∧
        SfFrameRel l raw fr₁ fr₂ ∧ fr₁.dsts = []) ∧
    (Lir.enter raw g vs = none ↔ Lir.enter (inlineProgram l raw) g vs = none) := by
  by_cases hlt : g < l.sourceCount
  · have hget := inlineProgram_get_lt l raw hlt
    cases hF : raw.funcs[g]? with
    | none =>
      have hF' : (inlineProgram l raw).funcs[g]? = none := by rw [hget, hF]; rfl
      exact ⟨fun _ h => by simp [Lir.enter, hF] at h, by simp [Lir.enter, hF, hF']⟩
    | some F =>
      have hF' : (inlineProgram l raw).funcs[g]? = some (inlineFunc l F) := by rw [hget, hF]; rfl
      cases hbp : Lir.bindParams {} F.params vs with
      | none =>
        exact ⟨fun _ h => by simp [Lir.enter, hF, hbp] at h,
          by simp [Lir.enter, hF, hF', inlineFunc_params, hbp]⟩
      | some ρ =>
        have h1 : Lir.enter raw g vs = some { fn := g, label := 0, pos := 0, env := ρ } := by
          simp [Lir.enter, hF, hbp]
        have h2 : Lir.enter (inlineProgram l raw) g vs =
            some { fn := g, label := 0, pos := 0, env := ρ } := by
          simp [Lir.enter, hF', inlineFunc_params, hbp]
        refine ⟨fun fr₁ hfr => ?_, by simp [h1, h2]⟩
        rw [h1, Option.some.injEq] at hfr; subst hfr
        refine ⟨_, h2, ?_, rfl⟩
        cases hB0 : F.blocks[0]? with
        | none => exact .emptySource hlt hF hB0
        | some B0 =>
          have hcp0 : SfChunkPos l F 0 B0 0 0 0 := by
            have := SfChunkPos.entry l F hB0; simpa [newLabel] using this
          exact .source hlt rfl hF hcp0 AgreeBelow.refl rfl
  · have hge := Nat.not_lt.mp hlt
    have hget := inlineProgram_get_ge l raw hge
    have heq : Lir.enter (inlineProgram l raw) g vs = Lir.enter raw g vs := by
      simp [Lir.enter, hget]
    refine ⟨fun fr₁ hfr => ⟨fr₁, heq.trans hfr, ?_, ?_⟩, by rw [heq]⟩
    · have hfn : fr₁.fn = g := by
        unfold Lir.enter at hfr
        cases hF : raw.funcs[g]? with
        | none => simp [hF] at hfr
        | some F =>
          simp only [hF] at hfr
          cases hbp : Lir.bindParams {} F.params vs with
          | none => simp [hbp] at hfr
          | some ρ => simp only [hbp, bind, Option.bind, Option.some.injEq] at hfr; cases hfr; rfl
      exact .runtime (by rw [hfn]; exact hge)
    · unfold Lir.enter at hfr
      cases hF : raw.funcs[g]? with
      | none => simp [hF] at hfr
      | some F =>
        simp only [hF] at hfr
        cases hbp : Lir.bindParams {} F.params vs with
        | none => simp [hbp] at hfr
        | some ρ => simp only [hbp, bind, Option.bind, Option.some.injEq] at hfr; cases hfr; rfl

private theorem takeEdge_source {l : Layout} {raw : Lir.Program} {F : Lir.Func} {B : Lir.Block}
    {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {ρ₁ ρ₂ : Lir.Env} {e : Lir.Edge}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn)
    (hF : raw.funcs[fr₁.fn]? = some F) (hB : F.blocks[fr₁.label]? = some B)
    (hLblEnd : fr₂.label = newLabel l F fr₁.label + blockExtra l B)
    (hagree : AgreeBelow (freshBase F) ρ₁ ρ₂)
    (hdst₁ : fr₁.dsts = []) (hdst₂ : fr₂.dsts = [])
    (heMax : Inline.edgeMax e 0 < freshBase F)
    (hrest : SfStackRel l raw rest₁ rest₂)
    (hs₁ : Lir.step raw { mem, ctx, stack := fr₁ :: rest₁ } =
      Lir.takeEdge F { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ ρ₁ e)
    (hs₂ : Lir.step (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
      Lir.takeEdge (inlineFunc l F) { mem, ctx, stack := fr₂ :: rest₂ } fr₂ rest₂ ρ₂
        (relabelEdge (newLabel l F) e)) :
    SfMatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  have hargsEq := hagree.evalArgs_eq heMax
  cases hargs : Lir.evalArgs ρ₁ e.args with
  | none =>
    exact .rawStuck (by rw [hs₁]; simp [Lir.takeEdge, hargs])
  | some vals =>
    cases hT : F.blocks[e.target]? with
    | none =>
      exact .rawStuck (by rw [hs₁]; simp [Lir.takeEdge, hargs, hT])
    | some T =>
      obtain ⟨T', hT', hTpar⟩ := SfChunkPos.entry_params l F hT
      cases hbp : Lir.bindParams ρ₁ T.params vals with
      | none =>
        exact .rawStuck (by rw [hs₁]; simp [Lir.takeEdge, hargs, hT, hbp])
      | some ρ₁' =>
        obtain ⟨ρ₂', hbp₂, hagree'⟩ := (AgreeBelow.bindParams_agree T.params vals hagree).1 ρ₁' hbp
        have hchg : decide (newLabel l F e.target ≤ fr₂.label) = decide (e.target ≤ fr₁.label) := by
          rw [hLblEnd]
          by_cases hle : e.target ≤ fr₁.label
          · simp [hle, (newLabel_end_le_iff l F hB).mpr hle]
          · simp [hle, mt (newLabel_end_le_iff l F hB).mp hle]
        have hstep₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
            .next { mem, ctx, stack := { fr₁ with label := e.target, pos := 0, env := ρ₁', dsts := [] } :: rest₁ }
              (decide (e.target ≤ fr₁.label)) := by
          apply Lir.semStep_next.mpr
          rw [hs₁]; simp [Lir.takeEdge, hargs, hT, hbp, hdst₁]
        have hstep₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := newLabel l F e.target, pos := 0, env := ρ₂', dsts := [] } :: rest₂ }
              (decide (e.target ≤ fr₁.label)) := by
          apply Lir.semStep_next.mpr
          rw [hs₂]; unfold Lir.takeEdge
          rw [show (relabelEdge (newLabel l F) e).args = e.args from rfl, ← hargsEq, hargs]
          dsimp only
          rw [show (relabelEdge (newLabel l F) e).target = newLabel l F e.target from rfl, hT']
          simp only [hTpar, hbp₂, hdst₂, hchg]
        refine .sync hstep₁ (.refl _) hstep₂ (.refl _) (by omega) ?_
        exact ⟨rfl, rfl, .cons (.source hlt hfn hF (SfChunkPos.entry l F hT) hagree' rfl) hrest,
          fun _ _ h => by cases h; rfl⟩

private theorem matched_of_ret {l : Layout} {raw : Lir.Program}
    (hr : StaticFreeRuntime l raw)
    {mem : X86.Memory} {ctx : Lir.Word} {fr₁ fr₂ : Lir.Frame}
    {rest₁ rest₂ : List Lir.Frame} {vals : List Lir.Word}
    (hs₁ : Lir.step raw { mem, ctx, stack := fr₁ :: rest₁ } =
      match rest₁ with
      | [] => .done vals mem
      | caller :: rest =>
        match Lir.bindParams caller.env caller.dsts vals with
        | some ρ => .next { mem, ctx, stack := { caller with env := ρ, dsts := [] } :: rest } false
        | none => .stuck)
    (hs₂ : Lir.step (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
      match rest₂ with
      | [] => .done vals mem
      | caller :: rest =>
        match Lir.bindParams caller.env caller.dsts vals with
        | some ρ => .next { mem, ctx, stack := { caller with env := ρ, dsts := [] } :: rest } false
        | none => .stuck)
    (hrest : SfStackRel l raw rest₁ rest₂) :
    SfMatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  cases hrest with
  | nil =>
    refine .sameFinal (r := .ok (vals, mem)) ?_ ?_
    · rw [Lir.semStep, hs₁]; exact .done
    · rw [Lir.semStep, hs₂]; exact .done
  | cons hfrCaller hrest' =>
    rename_i caller₁ caller₂ tail₁ tail₂
    cases hfrCaller with
    | runtime hge =>
      cases hbp : Lir.bindParams caller₁.env caller₁.dsts vals with
      | none => exact .rawStuck (by rw [hs₁]; simp [hbp])
      | some ρ =>
        have hst₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: caller₁ :: tail₁ } =
            .next { mem, ctx, stack := { caller₁ with env := ρ, dsts := [] } :: tail₁ } false := by
          apply Lir.semStep_next.mpr; rw [hs₁]; simp [hbp]
        have hst₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: caller₁ :: tail₂ } =
            .next { mem, ctx, stack := { caller₁ with env := ρ, dsts := [] } :: tail₂ } false := by
          apply Lir.semStep_next.mpr; rw [hs₂]; simp [hbp]
        exact .sync hst₁ (.refl _) hst₂ (.refl _) (by omega)
          ⟨rfl, rfl, .cons (.runtime hge) hrest', fun _ _ h => by cases h; rfl⟩
    | emptySource hlt hF hnone =>
      cases hbp : Lir.bindParams caller₁.env caller₁.dsts vals with
      | none => exact .rawStuck (by rw [hs₁]; simp [hbp])
      | some ρ =>
        have hst₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: caller₁ :: tail₁ } =
            .next { mem, ctx, stack := { caller₁ with env := ρ, dsts := [] } :: tail₁ } false := by
          apply Lir.semStep_next.mpr; rw [hs₁]; simp [hbp]
        have hst₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: caller₁ :: tail₂ } =
            .next { mem, ctx, stack := { caller₁ with env := ρ, dsts := [] } :: tail₂ } false := by
          apply Lir.semStep_next.mpr; rw [hs₂]; simp [hbp]
        exact .sync hst₁ (.refl _) hst₂ (.refl _) (by omega)
          ⟨rfl, rfl, .cons (.emptySource hlt hF hnone) hrest', fun _ _ h => by cases h; rfl⟩
    | source hlt hfn hF hcp hagree hdsts =>
      cases hbp : Lir.bindParams caller₁.env caller₁.dsts vals with
      | none => exact .rawStuck (by rw [hs₁]; simp [hbp])
      | some ρ₁ =>
        obtain ⟨ρ₂, hbp₂, hagree'⟩ := (AgreeBelow.bindParams_agree caller₁.dsts vals hagree).1 ρ₁ hbp
        have hst₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: caller₁ :: tail₁ } =
            .next { mem, ctx, stack := { caller₁ with env := ρ₁, dsts := [] } :: tail₁ } false := by
          apply Lir.semStep_next.mpr; rw [hs₁]; simp [hbp]
        have hst₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: caller₂ :: tail₂ } =
            .next { mem, ctx, stack := { caller₂ with env := ρ₂, dsts := [] } :: tail₂ } false := by
          apply Lir.semStep_next.mpr; rw [hs₂]; simp [hdsts, hbp₂]
        exact .sync hst₁ (.refl _) hst₂ (.refl _) (by omega)
          ⟨rfl, rfl, .cons (.source hlt hfn hF hcp hagree' rfl) hrest', fun _ _ h => by cases h; rfl⟩
  | consFreeDeep hwrap hlt hfn hF hdsts₁ hdsts₂ hpos₂ hcallBlk hjoinBlk hcpNext hagree hrest' =>
    rename_i F B wrapFr caller₁ caller₂ tail₁ tail₂ dst x inLbl
    cases vals with
    | cons _ _ =>
      exact .rawStuck (by rw [hs₁]; simp [hwrap.2.2.2, Lir.bindParams])
    | nil =>
      have hst₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: wrapFr :: caller₁ :: tail₁ } =
          .next { mem, ctx, stack := { wrapFr with dsts := [] } :: caller₁ :: tail₁ } false := by
        apply Lir.semStep_next.mpr; rw [hs₁]; simp [hwrap.2.2.2, Lir.bindParams]
      have hst₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: caller₂ :: tail₂ } =
          .next { mem, ctx, stack := { caller₂ with dsts := [] } :: tail₂ } false := by
        apply Lir.semStep_next.mpr; rw [hs₂]; simp [hdsts₂, Lir.bindParams]
      -- Now wrapFr returns [1] to caller₁; caller₂ jumps to joinLbl and assigns dst := 1!
      have hwrapRet : Lir.semStep raw { mem, ctx, stack := { wrapFr with dsts := [] } :: caller₁ :: tail₁ } =
          .next { mem, ctx, stack := { caller₁ with env := caller₁.env.insert dst 1, dsts := [] } :: tail₁ } false := by
        apply Lir.semStep_next.mpr
        have hwf : raw.funcs[wrapFr.fn]? = some (freeDeepWrapperFunc l.freeDeepProc) := by
          rw [hwrap.1]; exact hr.freeDeepWrap
        have hwb : (freeDeepWrapperFunc l.freeDeepProc).blocks[wrapFr.label]? =
            some { body := #[.call [] l.freeDeepProc [.v 0]], term := .ret [.imm 1] } := by
          rw [hwrap.2.1]; rfl
        rw [Lir.step_term (fr := { wrapFr with dsts := [] }) hwf hwb (by simp [hwrap.2.2.1])]
        simp [Lir.evalArgs, Lir.Arg.eval, hdsts₁, Lir.bindParams]
      have hF' : (inlineProgram l raw).funcs[caller₂.fn]? = some (inlineFunc l F) := by
        rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
      obtain ⟨cb, hcb, hcbBody, hcbTerm⟩ := hcallBlk
      obtain ⟨jb, hjb, hjbPar, hjbSz, hjb0⟩ := hjoinBlk
      have hcbLbl : (inlineFunc l F).blocks[caller₂.label]? = some cb := by rw [hpos₂.1]; exact hcb
      have hcbSz : caller₂.pos = cb.body.size := by rw [hpos₂.2, hcbBody]; rfl
      have hinlJmp : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := { caller₂ with dsts := [] } :: tail₂ } =
          .next { mem, ctx, stack := { caller₂ with label := inLbl + 2, pos := 0, dsts := [] } :: tail₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { caller₂ with dsts := [] }) hF' hcbLbl hcbSz]
        have hfwd : ¬ (inLbl + 2 ≤ caller₂.label) := by rw [hpos₂.1]; dsimp only [Lir.Label]; omega
        simp [hcbTerm, Lir.takeEdge, Lir.evalArgs, hjb, hjbPar, Lir.bindParams, hfwd]
      have hjb0' : jb.body[0] = .assign dst (.arg (.imm 1)) := by
        simp only [Array.getElem?_eq_getElem hjbSz, Option.some.injEq] at hjb0; exact hjb0
      have hinlAss : Lir.semStep (inlineProgram l raw)
          { mem, ctx, stack := { caller₂ with label := inLbl + 2, pos := 0, dsts := [] } :: tail₂ } =
          .next { mem, ctx, stack := { caller₂ with label := inLbl + 2, pos := 1, env := caller₂.env.insert dst 1, dsts := [] } :: tail₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (fr := { caller₂ with label := inLbl + 2, pos := 0, dsts := [] })
          hF' hjb hjbSz hjb0' rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
      refine .sync hst₁ (.free hwrapRet (.refl _)) hst₂ (.free hinlJmp (.free hinlAss (.refl _))) (by simp) ?_
      exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) rfl) hrest',
        fun _ _ h => by cases h; rfl⟩
  | consResetD hW hshape hwPos hkLe hw0 hw1 hwvals hlt hfn hF hdsts₁ hdsts₂ hinPos hinBlk
      hdrop hiLe hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest' =>
    rename_i F W B inBlk wFr caller₁ caller₂ tail₁ tail₂ dst x deadBase n base oldBase k i decBasePos xVal mask inLbl
    cases vals with
    | cons _ _ =>
      exact .rawStuck (by rw [hs₁]; simp [hwPos.2.2, Lir.bindParams])
    | nil =>
      have hst₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: wFr :: caller₁ :: tail₁ } =
          .next { mem, ctx, stack := { wFr with dsts := [] } :: caller₁ :: tail₁ } false := by
        apply Lir.semStep_next.mpr; rw [hs₁]; simp [hwPos.2.2, Lir.bindParams]
      have hst₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: caller₂ :: tail₂ } =
          .next { mem, ctx, stack := { caller₂ with dsts := [] } :: tail₂ } false := by
        apply Lir.semStep_next.mpr; rw [hs₂]; simp [hdsts₂, Lir.bindParams]
      refine .sync hst₁ (.refl _) hst₂ (.refl _) (by omega) ?_
      exact ⟨rfl, rfl, .consResetD hW hshape ⟨hwPos.1, hwPos.2.1, rfl⟩ hkLe hw0 hw1 hwvals
        hlt hfn hF hdsts₁ rfl hinPos hinBlk hdrop hiLe hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest',
        fun _ _ h => by cases h; rfl⟩
  | consResetDCall hW hshape hwPos hjLt hw0 hw1 hwvals hlt hfn hF hdsts₁ hdsts₂ hinPos hinBlk
      hdrop hiLe hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest' =>
    rename_i F W B inBlk wFr caller₁ caller₂ tail₁ tail₂ dst x deadBase n base oldBase j i decBasePos xVal mask inLbl
    cases vals with
    | cons _ _ =>
      exact .rawStuck (by rw [hs₁]; simp [hwPos.2.2, Lir.bindParams])
    | nil =>
      have hst₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: wFr :: caller₁ :: tail₁ } =
          .next { mem, ctx, stack := { wFr with dsts := [] } :: caller₁ :: tail₁ } false := by
        apply Lir.semStep_next.mpr; rw [hs₁]; simp [hwPos.2.2, Lir.bindParams]
      have hst₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: caller₂ :: tail₂ } =
          .next { mem, ctx, stack := { caller₂ with dsts := [] } :: tail₂ } false := by
        apply Lir.semStep_next.mpr; rw [hs₂]; simp [hdsts₂, Lir.bindParams]
      -- wFr jumps from (base + 2*j + 1, pos = 1) to (base + 2*(j+1), pos = 0)
      have hnextBlk : ∃ nb, W.blocks[base + 2 * (j + 1)]? = some nb ∧ nb.params = [] := by
        by_cases hjn : j + 1 < n
        · exact ⟨_, hshape.brBlk (j + 1) hjn, rfl⟩
        · have heq : j + 1 = n := by omega
          rw [heq]; exact ⟨_, hshape.retBlk, rfl⟩
      obtain ⟨nb, hnb, hnbp⟩ := hnextBlk
      have hwJmp : Lir.semStep raw { mem, ctx, stack := { wFr with dsts := [] } :: caller₁ :: tail₁ } =
          .next { mem, ctx, stack := { wFr with label := base + 2 * (j + 1), pos := 0, dsts := [] } :: caller₁ :: tail₁ } false := by
        apply Lir.semStep_next.mpr
        have hcb : W.blocks[wFr.label]? = some ({
            body := #[.call [] l.freeDeepProc [.v (oldBase + j)]]
            term := .jump ⟨base + 2 * j + 2, []⟩ } : Lir.Block) := by
          rw [hwPos.1]; exact hshape.callBlk j hjLt
        rw [Lir.step_term (fr := { wFr with dsts := [] }) hW hcb (by simp [hwPos.2.1])]
        have heq2 : base + 2 * j + 2 = base + 2 * (j + 1) := by omega
        have hfwd : ¬ (base + 2 * (j + 1) ≤ wFr.label) := by rw [hwPos.1]; omega
        simp [Lir.takeEdge, Lir.evalArgs, heq2, hnb, hnbp, Lir.bindParams, hfwd]
      refine .sync hst₁ (.free hwJmp (.refl _)) hst₂ (.refl _) (by simp) ?_
      exact ⟨rfl, rfl, .consResetD hW hshape ⟨rfl, rfl, rfl⟩ (by omega) hw0 hw1 hwvals
        hlt hfn hF hdsts₁ rfl hinPos hinBlk hdrop hiLe hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest',
        fun _ _ h => by cases h; rfl⟩

/-! ## `resetD` loop advancement (`raw_freeDeepLoop_step`) -/

private theorem raw_freeDeepLoop_step {l : Layout} {raw : Lir.Program}
    (hr : StaticFreeRuntime l raw)
    {wrapFn n base oldBase : Nat} {W : Lir.Func}
    (hW : raw.funcs[wrapFn]? = some W)
    (hshape : DecLoopShape l.freeDeepProc n base oldBase W)
    {wEnv : Lir.Env} {xVal mask ctx : Lir.Word} {mem : X86.Memory}
    {caller : Lir.Frame} {rest : List Lir.Frame} {dst : Lir.VReg}
    (hw0 : wEnv[0]? = some xVal) (hw1 : wEnv[1]? = some mask) (hdst : caller.dsts = [dst])
    (hvals : ∀ j < n, ∃ v, wEnv[oldBase + j]? = some v) :
    ∀ k, k ≤ n →
      match deadFrom n mask k with
      | [] =>
        Sem.Star (Lir.semStep raw)
          { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv } :: caller :: rest } 0
          { mem, ctx, stack := { caller with env := caller.env.insert dst xVal, dsts := [] } :: rest }
      | j :: rem =>
        ∃ _hj : j < n, ∃ val, wEnv[oldBase + j]? = some val ∧
          rem = deadFrom n mask (j + 1) ∧
          Sem.Star (Lir.semStep raw)
            { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv } :: caller :: rest } 1
            { mem, ctx, stack :=
              { fn := l.freeDeepProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 val } ::
              { fn := wrapFn, label := base + 2 * j + 1, pos := 1, env := wEnv, dsts := [] } :: caller :: rest } := by
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst k
    rw [deadFrom_eq_nil n mask (Nat.le_refl n)]
    have sRet : Lir.semStep raw
        { mem, ctx, stack := { fn := wrapFn, label := base + 2 * n, pos := 0, env := wEnv } :: caller :: rest } =
        .next { mem, ctx, stack := { caller with env := caller.env.insert dst xVal, dsts := [] } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := { fn := wrapFn, label := base + 2 * n, pos := 0, env := wEnv }) hW hshape.retBlk rfl]
      simp [Lir.evalArgs, Lir.Arg.eval, hw0, hdst, Lir.bindParams]
    exact .free sRet (.refl _)
  | succ d ih =>
    have hlt : k < n := by omega
    rw [deadFrom_step mask hlt]
    by_cases hbit : (mask &&& UInt64.ofNat (2 ^ (k + 1))) == 0
    · simp only [hbit, ↓reduceIte]
      have htnz : Lir.Cond.holds .tnz .w64 mask (UInt64.ofNat (2 ^ (k + 1))) = false := by
        simp [Lir.Cond.holds, X86.Width.truncate, beq_iff_eq.mp hbit]
      have sBr : Lir.semStep raw
          { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv } :: caller :: rest } =
          .next { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k + 1, pos := 0, env := wEnv } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv }) hW (hshape.brBlk k hlt) rfl]
        have hfwd : ¬ (base + 2 * k + 1 ≤ base + 2 * k) := by omega
        simp [Lir.Arg.eval, hw1, htnz, Lir.takeEdge, Lir.evalArgs, hshape.callBlk k hlt, Lir.bindParams, hfwd]
      obtain ⟨val, hval⟩ := hvals k hlt
      have sCall : Lir.semStep raw
          { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k + 1, pos := 0, env := wEnv } :: caller :: rest } =
          .next { mem, ctx, stack :=
            { fn := l.freeDeepProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 val } ::
            { fn := wrapFn, label := base + 2 * k + 1, pos := 1, env := wEnv, dsts := [] } :: caller :: rest } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call (fr := { fn := wrapFn, label := base + 2 * k + 1, pos := 0, env := wEnv })
          (vs := [val]) hW (hshape.callBlk k hlt) (by simp) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, hval])
          (by simp [Lir.enter, hr.freeDeepProc, freeDeep_params, Lir.bindParams])
      exact ⟨hlt, val, hval, by simp, .free sBr (.charge sCall (.refl _))⟩
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      have hne0 : (mask &&& UInt64.ofNat (2 ^ (k + 1))) ≠ 0 := fun heq => hbit (beq_iff_eq.mpr heq)
      have htnz : Lir.Cond.holds .tnz .w64 mask (UInt64.ofNat (2 ^ (k + 1))) = true := by
        have hw64 : ∀ w : Lir.Word, X86.Width.w64.truncate w = w := fun w => by
          apply UInt64.eq_of_toBitVec_eq
          change w.toBitVec &&& (0xffffffffffffffff : UInt64).toBitVec = w.toBitVec
          have hall : (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 := by decide
          rw [hall, BitVec.and_allOnes]
        simp [Lir.Cond.holds, hw64, hne0]
      have hnextBlk : ∃ nb, W.blocks[base + 2 * (k + 1)]? = some nb ∧ nb.params = [] := by
        by_cases hkn : k + 1 < n
        · exact ⟨_, hshape.brBlk (k + 1) hkn, rfl⟩
        · have heq : k + 1 = n := by omega
          rw [heq]; exact ⟨_, hshape.retBlk, rfl⟩
      obtain ⟨nb, hnb, hnbp⟩ := hnextBlk
      have sBr : Lir.semStep raw
          { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv } :: caller :: rest } =
          .next { mem, ctx, stack := { fn := wrapFn, label := base + 2 * (k + 1), pos := 0, env := wEnv } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv }) hW (hshape.brBlk k hlt) rfl]
        have heq2 : base + 2 * k + 2 = base + 2 * (k + 1) := by omega
        have hfwd : ¬ (base + 2 * (k + 1) ≤ base + 2 * k) := by omega
        simp [Lir.Arg.eval, hw1, htnz, Lir.takeEdge, Lir.evalArgs, heq2, hnb, hnbp, Lir.bindParams, hfwd]
      have hrec := ih (k + 1) (by omega) (by omega)
      cases hdf : deadFrom n mask (k + 1) with
      | nil => rw [hdf] at hrec; exact .free sBr hrec
      | cons j rem =>
        rw [hdf] at hrec
        obtain ⟨hj, val, hval, hrem, hst⟩ := hrec
        exact ⟨hj, val, hval, hrem, .free sBr hst⟩

/-! ## Raw `resetD` setup execution (loads + shell writes + jump to label 1) -/

private theorem raw_resetD_setup {l : Layout} {raw : Lir.Program}
    (hr : StaticFreeRuntime l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask xVal : Lir.Word}
    (hF : raw.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls)
    (hstmt : B.body[fr.pos] = .call [dst] (l.resetDWrapper idx) [.v x, .imm mask])
    (hx : fr.env[x]? = some xVal) :
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
    match loadFieldsMem mem xVal (List.range lay.nobj) with
    | none =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 1 .stuck
    | some allVals =>
      match writeShellMem mem xVal hdr lay.nobj with
      | none =>
        Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 1 .stuck
      | some mem₁ =>
        ∃ wEnv s₁,
          wEnv[0]? = some xVal ∧ wEnv[1]? = some mask ∧
          (∀ j < lay.nobj, wEnv[2 + j]? = allVals[j]?) ∧
          Lir.semStep raw { mem, ctx, stack := fr :: rest } = .next s₁ true ∧
          Sem.Star (Lir.semStep raw) s₁ 0
            { mem := mem₁, ctx, stack := { fn := l.resetDWrapper idx, label := 1, pos := 0, env := wEnv } :: caller' :: rest } := by
  intro hdr caller'
  have hwrapF : raw.funcs[l.resetDWrapper idx]? =
      some (mkResetUWrapper l.freeDeepProc lay cls) := by
    rw [hlay]; exact hr.resetDWrap idx c cls hc (by rwa [← hlay])
  let e0 : Lir.Env := (({} : Lir.Env).insert 0 xVal).insert 1 mask
  have he0_0 : e0[0]? = some xVal := by rw [Lir.env_insert_ne _ _ (by decide)]; simp
  have he0_1 : e0[1]? = some mask := by simp [e0]
  let wFr0 : Lir.Frame := { fn := l.resetDWrapper idx, label := 0, pos := 0, env := e0 }
  have sCallWrap : Lir.semStep raw { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call (vs := [xVal, mask]) hF hB hpos hstmt
      (by simp [Lir.evalArgs, Lir.Arg.eval, hx])
      (by simp [Lir.enter, hwrapF, mkResetUWrapper, Lir.bindParams, e0, wFr0])
  let loadStmts0 : List Lir.Stmt := (List.range lay.nobj).map fun j =>
    Lir.Stmt.assign (2 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })
  let blk0 : Lir.Block :=
    { body := (loadStmts0 ++ mkShellStores 0 hdr lay.nobj).toArray
      term := .jump ⟨1, []⟩ }
  have hblk0 : (mkResetUWrapper l.freeDeepProc lay cls).blocks[0]? = some blk0 := by
    simp [mkResetUWrapper, blk0, loadStmts0, mkShellStores, cellAddr, hdr]
  have hbody0 : blk0.body.toList =
      [] ++ ((List.range' 0 lay.nobj).map fun j =>
        Lir.Stmt.assign (2 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
        mkShellStores 0 hdr lay.nobj := by
    simp [blk0, loadStmts0, List.range_eq_range']
  have hlo := exec_loadOld (p := raw) (F := mkResetUWrapper l.freeDeepProc lay cls)
    (fn := l.resetDWrapper idx) (lbl := 0) (xVal := xVal) (ctx := ctx) (rest := caller' :: rest)
    (oldBase := 2) hwrapF hblk0 (by omega) (k := 0) (m := lay.nobj) he0_0 hbody0 (mem := mem)
  rw [← List.range_eq_range'] at hlo
  cases hlf : loadFieldsMem mem xVal (List.range lay.nobj) with
  | none =>
    rw [hlf] at hlo
    exact .charge sCallWrap (by simpa [wFr0] using hlo)
  | some allVals =>
    rw [hlf] at hlo
    obtain ⟨wEnv, hloStar, hagW, hvalsW⟩ := hlo
    have hw0 : wEnv[0]? = some xVal := by rw [hagW 0 (by omega)]; exact he0_0
    have hw1 : wEnv[1]? = some mask := by rw [hagW 1 (by omega)]; exact he0_1
    have hbody0' : blk0.body.toList = loadStmts0 ++ mkShellStores 0 hdr lay.nobj ++ [] := by
      simp [blk0]
    have hsh := exec_mkShellStores (p := raw) (F := mkResetUWrapper l.freeDeepProc lay cls)
      (fn := l.resetDWrapper idx) (lbl := 0) (x := 0) (xVal := xVal) (hdr := hdr) (ctx := ctx)
      (rest := caller' :: rest) hwrapF hblk0 hw0 hbody0' (mem := mem)
    have hpreLen : loadStmts0.length = lay.nobj := by simp [loadStmts0]
    cases hws : writeShellMem mem xVal hdr lay.nobj with
    | none =>
      rw [hws] at hsh
      exact .charge sCallWrap (reaches_of_star_reuse (by simpa [wFr0] using hloStar) (by simpa [hpreLen] using hsh))
    | some mem₁ =>
      rw [hws] at hsh
      have hshape := mkResetUWrapper_decLoopShape l.freeDeepProc lay cls
      have hblk1 : ∃ b1, (mkResetUWrapper l.freeDeepProc lay cls).blocks[1]? = some b1 ∧ b1.params = [] := by
        cases h0 : lay.nobj with
        | zero => exact ⟨_, by simpa [h0] using hshape.retBlk, rfl⟩
        | succ m => exact ⟨_, by simpa using hshape.brBlk 0 (by omega), rfl⟩
      obtain ⟨b1, hb1, hb1p⟩ := hblk1
      have sJmp1 : Lir.semStep raw
          { mem := mem₁, ctx, stack := { fn := l.resetDWrapper idx, label := 0, pos := lay.nobj + (1 + lay.nobj), env := wEnv, dsts := [] } :: caller' :: rest } =
          .next { mem := mem₁, ctx, stack := { fn := l.resetDWrapper idx, label := 1, pos := 0, env := wEnv, dsts := [] } :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := l.resetDWrapper idx, label := 0, pos := lay.nobj + (1 + lay.nobj), env := wEnv, dsts := [] })
          hwrapF hblk0 (by simp [blk0, loadStmts0, mkShellStores_length])]
        simp [blk0, Lir.takeEdge, Lir.evalArgs, hb1, hb1p, Lir.bindParams]
      have hloStar' : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: caller' :: rest } 0
          { mem, ctx, stack := { fn := l.resetDWrapper idx, label := 0, pos := lay.nobj, env := wEnv, dsts := [] } :: caller' :: rest } := by
        simpa [wFr0] using hloStar
      have hsh' : Sem.Star (Lir.semStep raw)
          { mem, ctx, stack := { fn := l.resetDWrapper idx, label := 0, pos := lay.nobj, env := wEnv, dsts := [] } :: caller' :: rest } 0
          { mem := mem₁, ctx, stack := { fn := l.resetDWrapper idx, label := 0, pos := lay.nobj + (1 + lay.nobj), env := wEnv, dsts := [] } :: caller' :: rest } := by
        simpa [hpreLen] using hsh
      refine ⟨wEnv, _, hw0, hw1, fun j hj => ?_, sCallWrap, ?_⟩
      · simpa using hvalsW j hj
      · exact hloStar'.trans (hsh'.trans (.free sJmp1 (.refl _)))

/-! ## Helper: single-step `freeLeaf`, `freeDeep`, and `resetD` site handlers -/

private theorem step_freeLeaf {l : Layout} {raw : Lir.Program}
    (hr : StaticFreeRuntime l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg}
    {tmp : Nat} {params : List Lir.VReg} {acc rest : List Lir.Stmt}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn)
    (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : SfChunkAt l F fr₁.label B fr₁.pos fr₂.label fr₂.pos tmp params acc rest)
    (hpos : fr₁.pos < B.body.size)
    {rest' : List Lir.Stmt} (hrest : rest = B.body[fr₁.pos] :: rest')
    (hcls : classify l B.body[fr₁.pos] = some (.freeLeaf dst x))
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env)
    (hdsts₂ : fr₂.dsts = [])
    (hrestStk : SfStackRel l raw rest₁ rest₂) :
    SfMatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  have hB := hcp.bLookup
  have hstmt : B.body[fr₁.pos] = .call [dst] l.freeLeafProc [.v x] := classify_eq_freeLeaf hcls
  have hargsLt := Inline.call_args_lt_freshBase hB (hstmt ▸ Array.getElem_mem_toList hpos)
  have hxLt : (x : Nat) < freshBase F :=
    Nat.lt_of_le_of_lt (Inline.mem_le_argsMax (by simp)) hargsLt
  have hxEq : fr₂.env[x]? = fr₁.env[x]? := (hagree x hxLt).symm
  have hF' : (inlineProgram l raw).funcs[fr₂.fn]? = some (inlineFunc l F) := by
    rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  let inLbl := fr₂.label
  let t0 := tmp
  let t1 := tmp + 1
  let b0 : Lir.Block :=
    { params, body := acc.reverse.toArray
      term := .br .tnz .w64 (.v x) (.imm 1) ⟨inLbl + 2, []⟩ ⟨inLbl + 1, []⟩
      cold := B.cold }
  let b1 : Lir.Block :=
    { body := #[
        Lir.Stmt.assign t0 (.load .w8 .zero (cellAddr x 1)),
        Lir.Stmt.assign t1 (.load .w64 .zero { base := some .ctx, index := some (t0, .eight) }),
        Lir.Stmt.store .w64 (cellAddr x 0) (.v t1),
        Lir.Stmt.store .w64 { base := some .ctx, index := some (t0, .eight) } (.v x)]
      term := .jump ⟨inLbl + 2, []⟩
      cold := B.cold }
  have hexp : expandStmts l (newLabel l F) B.term B.cold rest inLbl tmp params acc =
      let tail := expandStmts l (newLabel l F) B.term B.cold rest' (inLbl + 2) (tmp + 2) []
        [Lir.Stmt.assign dst (.arg (.imm 1))]
      (b0 :: b1 :: tail.1, tail.2) := by
    rw [hrest]; simp [expandStmts, stepSingle, hcls, b0, b1, t0, t1, inLbl]
  have hb0 : (inlineFunc l F).blocks[inLbl]? = some b0 := by
    simpa [inLbl] using hcp.blocksMatch 0 b0 (by rw [hexp]; rfl)
  have hb1 : (inlineFunc l F).blocks[inLbl + 1]? = some b1 := by
    exact hcp.blocksMatch 1 b1 (by rw [hexp]; rfl)
  obtain ⟨jb, postJ, hjb0, hjbPar, hjbBody, _, _⟩ :=
    SfChunkPos.firstBlock_of_expandStmts l (newLabel l F) B.term B.cold rest' (inLbl + 2) (tmp + 2) []
      [Lir.Stmt.assign dst (.arg (.imm 1))]
  have hjb : (inlineFunc l F).blocks[inLbl + 2]? = some jb := by
    exact hcp.blocksMatch 2 jb (by rw [hexp]; simpa using hjb0)
  have hjbSz : 0 < jb.body.size := by
    have := congrArg List.length hjbBody; simp at this; omega
  have hjbStmt0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
    have : jb.body.toList[0]? = some (.assign dst (.arg (.imm 1))) := by rw [hjbBody]; simp
    simpa [Array.getElem?_eq_getElem hjbSz] using this
  have hcpNext : SfChunkPos l F fr₁.label B (fr₁.pos + 1) (inLbl + 2) 1 := by
    refine ⟨tmp + 2, [], [Lir.Stmt.assign dst (.arg (.imm 1))], rest', {
      bLookup := hcp.bLookup
      tmpGe := by have := hcp.tmpGe; omega
      split := by
        have htake : B.body.toList.take (fr₁.pos + 1) = B.body.toList.take fr₁.pos ++ [B.body[fr₁.pos]] := by
          rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hpos]; simp
        rw [htake, List.append_assoc]; simpa [hrest] using hcp.split
      posLe := by omega
      blocksMatch := fun k blk hk => by
        have hidx : inLbl + 2 + k = inLbl + (2 + k) := by dsimp only [inLbl, Lir.Label]; omega
        rw [hidx]
        exact hcp.blocksMatch (2 + k) blk (by
          rw [hexp]; dsimp only
          have : (b0 :: b1 :: (expandStmts l (newLabel l F) B.term B.cold rest' (inLbl + 2) (tmp + 2) []
            [Lir.Stmt.assign dst (.arg (.imm 1))]).1)[2 + k]? =
            (expandStmts l (newLabel l F) B.term B.cold rest' (inLbl + 2) (tmp + 2) []
            [Lir.Stmt.assign dst (.arg (.imm 1))]).1[k]? := by
            simp [Nat.add_comm 2 k]
          rw [this]; exact hk)
      inPosEq := rfl
      endLbl := by
        have h1 := hcp.endLbl; rw [hrest] at h1
        simp only [stmtsExtra, stmtExtra, hcls, siteExtra] at h1
        dsimp only [inLbl, Lir.Label] at h1 ⊢; omega }⟩
  cases hx : fr₁.env[x]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hstmt, Lir.evalArgs, Lir.Arg.eval, hx])
  | some xVal =>
    have hx₂ : fr₂.env[x]? = some xVal := by rw [hxEq, hx]
    let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    let lfFr0 : Lir.Frame := { fn := l.freeLeafProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 xVal }
    have sCallRaw : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := lfFr0 :: caller₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call (vs := [xVal]) hF hB hpos hstmt
        (by simp [Lir.evalArgs, Lir.Arg.eval, hx])
        (by simp [Lir.enter, hr.freeLeafProc, freeLeaf_params, Lir.bindParams, lfFr0])
    have hb0Pos : fr₂.pos = b0.body.size := by simp [b0, hcp.inPosEq]
    by_cases htnz : Lir.Cond.holds .tnz .w64 xVal 1 = true
    · have sRawBr : Lir.semStep raw { mem, ctx, stack := lfFr0 :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { lfFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := lfFr0) hr.freeLeafProc freeLeaf_blk0 rfl]
        simp [Lir.Arg.eval, lfFr0, htnz, Lir.takeEdge, Lir.evalArgs, freeLeaf_blk2, Lir.bindParams]
      have sRawRet : Lir.semStep raw { mem, ctx, stack := { lfFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { lfFr0 with label := 2, pos := 0 }) hr.freeLeafProc freeLeaf_blk2 rfl]
        simp [Lir.evalArgs, Lir.Arg.eval, caller₁', Lir.bindParams]
      have sInlBr : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := inLbl + 2, pos := 0, dsts := [] } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := fr₂) hF' hb0 hb0Pos]
        have hfwd : ¬ (inLbl + 2 ≤ fr₂.label) := by dsimp only [inLbl, Lir.Label]; omega
        simp [b0, Lir.Arg.eval, hx₂, htnz, Lir.takeEdge, Lir.evalArgs, hjb, hjbPar, Lir.bindParams, hdsts₂, hfwd]
      have sInlAss : Lir.semStep (inlineProgram l raw)
          { mem, ctx, stack := { fr₂ with label := inLbl + 2, pos := 0, dsts := [] } :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := inLbl + 2, pos := 1, env := fr₂.env.insert dst 1, dsts := [] } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (fr := { fr₂ with label := inLbl + 2, pos := 0, dsts := [] })
          hF' hjb hjbSz hjbStmt0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
      refine .sync sCallRaw (.free sRawBr (.free sRawRet (.refl _))) sInlBr (.free sInlAss (.refl _)) (by simp) ?_
      exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) rfl) hrestStk,
        fun _ _ h => by cases h; rfl⟩
    · have htnzF : Lir.Cond.holds .tnz .w64 xVal 1 = false := Bool.eq_false_iff.mpr htnz
      have sRawBr : Lir.semStep raw { mem, ctx, stack := lfFr0 :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { lfFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := lfFr0) hr.freeLeafProc freeLeaf_blk0 rfl]
        simp [Lir.Arg.eval, lfFr0, htnzF, Lir.takeEdge, Lir.evalArgs, freeLeaf_blk1, Lir.bindParams]
      have haddr1 : Lir.Addr.eval lfFr0.env ctx (Rt.Rc.Procs.cellAddr 0 1) = some (xVal + Lir.dispWord 1) := by
        simp [Lir.Addr.eval, Rt.Rc.Procs.cellAddr, lfFr0]
      have haddr1₂ : Lir.Addr.eval fr₂.env ctx (cellAddr x 1) = some (xVal + Lir.dispWord 1) := by
        simp [Lir.Addr.eval, cellAddr, hx₂]
      cases hld1 : Lir.loadWord mem .w8 .zero (xVal + Lir.dispWord 1) with
      | none =>
        refine .rawStuckWithin (c₁ := 1) (by omega) (.charge sCallRaw (.free sRawBr (.final ?_)))
        rw [Lir.semStep]; unfold Lir.step
        simp [lfFr0, hr.freeLeafProc, freeLeaf_blk1, Lir.Stmt.exec, Lir.Rhs.eval, haddr1, hld1]; exact .stuck
      | some clsW =>
        let rEnv1 := lfFr0.env.insert 1 clsW
        have sRaw1 : Lir.semStep raw { mem, ctx, stack := { lfFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { lfFr0 with label := 1, pos := 1, env := rEnv1 } :: caller₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt (fr := { lfFr0 with label := 1, pos := 0 }) hr.freeLeafProc
            freeLeaf_blk1 (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr1, hld1, rEnv1])
        have haddrH₁ : Lir.Addr.eval rEnv1 ctx { base := some .ctx, index := some (1, .eight) } =
            some (ctx + clsW * X86.Scale.eight.word + Lir.dispWord 0) := by
          simp [Lir.Addr.eval, rEnv1]
        cases hld2 : Lir.loadWord mem .w64 .zero (ctx + clsW * X86.Scale.eight.word + Lir.dispWord 0) with
        | none =>
          refine .rawStuckWithin (c₁ := 1) (by omega) (.charge sCallRaw (.free sRawBr (.free sRaw1 (.final ?_))))
          rw [Lir.semStep]; unfold Lir.step
          simp [lfFr0, hr.freeLeafProc, freeLeaf_blk1, Lir.Stmt.exec, Lir.Rhs.eval, haddrH₁, hld2]; exact .stuck
        | some headW =>
          let rEnv2 := rEnv1.insert 2 headW
          have sRaw2 : Lir.semStep raw { mem, ctx, stack := { lfFr0 with label := 1, pos := 1, env := rEnv1 } :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { lfFr0 with label := 1, pos := 2, env := rEnv2 } :: caller₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt (fr := { lfFr0 with label := 1, pos := 1, env := rEnv1 }) hr.freeLeafProc
              freeLeaf_blk1 (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrH₁, hld2, rEnv2])
          have hrEnv2_0 : rEnv2[0]? = some xVal := by
            dsimp only [rEnv2, rEnv1, lfFr0]
            rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; simp
          have hrEnv2_1 : rEnv2[1]? = some clsW := by
            dsimp only [rEnv2, rEnv1]
            rw [Lir.env_insert_ne _ _ (by decide)]; simp
          have hrEnv2_2 : rEnv2[2]? = some headW := by simp [rEnv2]
          have haddr0₁ : Lir.Addr.eval rEnv2 ctx (Rt.Rc.Procs.cellAddr 0) = some (xVal + Lir.dispWord 0) := by
            simp [Lir.Addr.eval, Rt.Rc.Procs.cellAddr, hrEnv2_0]
          cases hst1 : mem.write? .w64 (xVal + Lir.dispWord 0) headW with
          | error _ =>
            refine .rawStuckWithin (c₁ := 1) (by omega)
              (.charge sCallRaw (.free sRawBr (.free sRaw1 (.free sRaw2 (.final ?_)))))
            rw [Lir.semStep]; unfold Lir.step
            simp [lfFr0, hr.freeLeafProc, freeLeaf_blk1, Lir.Stmt.exec, Lir.Arg.eval,
              haddr0₁, hrEnv2_2, hst1]; exact .stuck
          | ok mem1 =>
            have sRaw3 : Lir.semStep raw { mem, ctx, stack := { lfFr0 with label := 1, pos := 2, env := rEnv2 } :: caller₁' :: rest₁ } =
                .next { mem := mem1, ctx, stack := { lfFr0 with label := 1, pos := 3, env := rEnv2 } :: caller₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt (fr := { lfFr0 with label := 1, pos := 2, env := rEnv2 }) hr.freeLeafProc
                freeLeaf_blk1 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Arg.eval, haddr0₁, hrEnv2_2, hst1])
            have haddrH₁' : Lir.Addr.eval rEnv2 ctx { base := some .ctx, index := some (1, .eight) } =
                some (ctx + clsW * X86.Scale.eight.word + Lir.dispWord 0) := by
              simp [Lir.Addr.eval, hrEnv2_1]
            cases hst2 : mem1.write? .w64 (ctx + clsW * X86.Scale.eight.word + Lir.dispWord 0) xVal with
            | error _ =>
              refine .rawStuckWithin (c₁ := 1) (by omega)
                (.charge sCallRaw (.free sRawBr (.free sRaw1 (.free sRaw2 (.free sRaw3 (.final ?_))))))
              rw [Lir.semStep]; unfold Lir.step
              simp [lfFr0, hr.freeLeafProc, freeLeaf_blk1, Lir.Stmt.exec, Lir.Arg.eval,
                haddrH₁', hrEnv2_0, hst2]; exact .stuck
            | ok mem2 =>
              have sRaw4 : Lir.semStep raw { mem := mem1, ctx, stack := { lfFr0 with label := 1, pos := 3, env := rEnv2 } :: caller₁' :: rest₁ } =
                  .next { mem := mem2, ctx, stack := { lfFr0 with label := 1, pos := 4, env := rEnv2 } :: caller₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt (fr := { lfFr0 with label := 1, pos := 3, env := rEnv2 }) hr.freeLeafProc
                  freeLeaf_blk1 (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, Lir.Arg.eval, haddrH₁', hrEnv2_0, hst2])
              have sRawRet : Lir.semStep raw { mem := mem2, ctx, stack := { lfFr0 with label := 1, pos := 4, env := rEnv2 } :: caller₁' :: rest₁ } =
                  .next { mem := mem2, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_term (fr := { lfFr0 with label := 1, pos := 4, env := rEnv2 }) hr.freeLeafProc freeLeaf_blk1 rfl]
                simp [Lir.evalArgs, Lir.Arg.eval, caller₁', Lir.bindParams]
              have ht0Ge : freshBase F ≤ t0 := hcp.tmpGe
              have hxt0 : x ≠ t0 := by intro h; dsimp only [Lir.VReg, t0] at hxLt ht0Ge h; omega
              have hxt1 : x ≠ t1 := by intro h; dsimp only [Lir.VReg, t1] at hxLt ht0Ge h; omega
              have ht01 : t0 ≠ t1 := by dsimp [t0, t1]; omega
              let iEnv1 := fr₂.env.insert t0 clsW
              let iEnv2 := iEnv1.insert t1 headW
              have hiEnv1_t0 : iEnv1[t0]? = some clsW := by simp [iEnv1]
              have hiEnv2_x : iEnv2[x]? = some xVal := by
                dsimp only [iEnv2, iEnv1]
                rw [Lir.env_insert_ne _ _ hxt1.symm, Lir.env_insert_ne _ _ hxt0.symm, hx₂]
              have hiEnv2_t0 : iEnv2[t0]? = some clsW := by
                dsimp only [iEnv2]
                rw [Lir.env_insert_ne _ _ ht01.symm, hiEnv1_t0]
              have hiEnv2_t1 : iEnv2[t1]? = some headW := by simp [iEnv2]
              have sInlBr : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := inLbl + 1, pos := 0, dsts := [] } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_term (fr := fr₂) hF' hb0 hb0Pos]
                have hfwd : ¬ (inLbl + 1 ≤ fr₂.label) := by dsimp only [inLbl, Lir.Label]; omega
                simp [b0, b1, Lir.Arg.eval, hx₂, htnzF, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams, hdsts₂, hfwd]
              have sInl1 : Lir.semStep (inlineProgram l raw)
                  { mem, ctx, stack := { fr₂ with label := inLbl + 1, pos := 0, dsts := [] } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := inLbl + 1, pos := 1, env := iEnv1, dsts := [] } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt (fr := { fr₂ with label := inLbl + 1, pos := 0, dsts := [] })
                  hF' hb1 (by simp [b1]) rfl rfl
                  (by simp [b1, Lir.Stmt.exec, Lir.Rhs.eval, haddr1₂, hld1, iEnv1])
              have sInl2 : Lir.semStep (inlineProgram l raw)
                  { mem, ctx, stack := { fr₂ with label := inLbl + 1, pos := 1, env := iEnv1, dsts := [] } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := inLbl + 1, pos := 2, env := iEnv2, dsts := [] } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt (fr := { fr₂ with label := inLbl + 1, pos := 1, env := iEnv1, dsts := [] })
                  hF' hb1 (by simp [b1]) rfl rfl
                  (by simp [b1, Lir.Stmt.exec, Lir.Rhs.eval, Lir.Addr.eval, hiEnv1_t0, hld2, iEnv2])
              have sInl3 : Lir.semStep (inlineProgram l raw)
                  { mem, ctx, stack := { fr₂ with label := inLbl + 1, pos := 2, env := iEnv2, dsts := [] } :: rest₂ } =
                  .next { mem := mem1, ctx, stack := { fr₂ with label := inLbl + 1, pos := 3, env := iEnv2, dsts := [] } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt (fr := { fr₂ with label := inLbl + 1, pos := 2, env := iEnv2, dsts := [] })
                  hF' hb1 (by simp [b1]) rfl rfl
                  (by simp [b1, Lir.Stmt.exec, Lir.Arg.eval, Lir.Addr.eval, cellAddr, hiEnv2_x, hiEnv2_t1, hst1])
              have sInl4 : Lir.semStep (inlineProgram l raw)
                  { mem := mem1, ctx, stack := { fr₂ with label := inLbl + 1, pos := 3, env := iEnv2, dsts := [] } :: rest₂ } =
                  .next { mem := mem2, ctx, stack := { fr₂ with label := inLbl + 1, pos := 4, env := iEnv2, dsts := [] } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt (fr := { fr₂ with label := inLbl + 1, pos := 3, env := iEnv2, dsts := [] })
                  hF' hb1 (by simp [b1]) rfl rfl
                  (by simp [b1, Lir.Stmt.exec, Lir.Arg.eval, Lir.Addr.eval, hiEnv2_x, hiEnv2_t0, hst2])
              have sInlJmp : Lir.semStep (inlineProgram l raw)
                  { mem := mem2, ctx, stack := { fr₂ with label := inLbl + 1, pos := 4, env := iEnv2, dsts := [] } :: rest₂ } =
                  .next { mem := mem2, ctx, stack := { fr₂ with label := inLbl + 2, pos := 0, env := iEnv2, dsts := [] } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_term (fr := { fr₂ with label := inLbl + 1, pos := 4, env := iEnv2, dsts := [] }) hF' hb1 rfl]
                have hfwd : ¬ (inLbl + 2 ≤ inLbl + 1) := by dsimp only [inLbl, Lir.Label]; omega
                simp [b1, Lir.takeEdge, Lir.evalArgs, hjb, hjbPar, Lir.bindParams, hfwd]
              have sInlAss : Lir.semStep (inlineProgram l raw)
                  { mem := mem2, ctx, stack := { fr₂ with label := inLbl + 2, pos := 0, env := iEnv2, dsts := [] } :: rest₂ } =
                  .next { mem := mem2, ctx, stack := { fr₂ with label := inLbl + 2, pos := 1, env := iEnv2.insert dst 1, dsts := [] } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt (fr := { fr₂ with label := inLbl + 2, pos := 0, env := iEnv2, dsts := [] })
                  hF' hjb hjbSz hjbStmt0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
              have hagree' : AgreeBelow (freshBase F) (fr₁.env.insert dst 1) (iEnv2.insert dst 1) :=
                ((hagree.insert_ge ht0Ge clsW).insert_ge (by dsimp [t1]; omega) headW).insert_same dst 1
              refine .sync sCallRaw
                (.free sRawBr (.free sRaw1 (.free sRaw2 (.free sRaw3 (.free sRaw4 (.free sRawRet (.refl _)))))))
                sInlBr
                (.free sInl1 (.free sInl2 (.free sInl3 (.free sInl4 (.free sInlJmp (.free sInlAss (.refl _)))))))
                (by simp) ?_
              exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hagree' rfl) hrestStk,
                fun _ _ h => by cases h; rfl⟩

private theorem step_freeDeep {l : Layout} {raw : Lir.Program}
    (hr : StaticFreeRuntime l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg}
    {tmp : Nat} {params : List Lir.VReg} {acc rest : List Lir.Stmt}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn)
    (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : SfChunkAt l F fr₁.label B fr₁.pos fr₂.label fr₂.pos tmp params acc rest)
    (hpos : fr₁.pos < B.body.size)
    {rest' : List Lir.Stmt} (hrest : rest = B.body[fr₁.pos] :: rest')
    (hcls : classify l B.body[fr₁.pos] = some (.freeDeep dst x))
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env)
    (hdsts₂ : fr₂.dsts = [])
    (hrestStk : SfStackRel l raw rest₁ rest₂) :
    SfMatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  have hB := hcp.bLookup
  have hstmt : B.body[fr₁.pos] = .call [dst] l.freeDeepWrapper [.v x] := classify_eq_freeDeep hcls
  have hargsLt := Inline.call_args_lt_freshBase hB (hstmt ▸ Array.getElem_mem_toList hpos)
  have hxLt : (x : Nat) < freshBase F :=
    Nat.lt_of_le_of_lt (Inline.mem_le_argsMax (by simp)) hargsLt
  have hxEq : fr₂.env[x]? = fr₁.env[x]? := (hagree x hxLt).symm
  have hF' : (inlineProgram l raw).funcs[fr₂.fn]? = some (inlineFunc l F) := by
    rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  let inLbl := fr₂.label
  let b0 : Lir.Block :=
    { params, body := acc.reverse.toArray
      term := .br .tnz .w64 (.v x) (.imm 1) ⟨inLbl + 2, []⟩ ⟨inLbl + 1, []⟩
      cold := B.cold }
  let b1 : Lir.Block :=
    { body := #[Lir.Stmt.call [] l.freeDeepProc [.v x]]
      term := .jump ⟨inLbl + 2, []⟩
      cold := B.cold }
  have hexp : expandStmts l (newLabel l F) B.term B.cold rest inLbl tmp params acc =
      let tail := expandStmts l (newLabel l F) B.term B.cold rest' (inLbl + 2) tmp []
        [Lir.Stmt.assign dst (.arg (.imm 1))]
      (b0 :: b1 :: tail.1, tail.2) := by
    rw [hrest]; simp [expandStmts, stepSingle, hcls, b0, b1, inLbl]
  have hb0 : (inlineFunc l F).blocks[inLbl]? = some b0 := by
    simpa [inLbl] using hcp.blocksMatch 0 b0 (by rw [hexp]; rfl)
  have hb1 : (inlineFunc l F).blocks[inLbl + 1]? = some b1 := by
    exact hcp.blocksMatch 1 b1 (by rw [hexp]; rfl)
  obtain ⟨jb, postJ, hjb0, hjbPar, hjbBody, _, _⟩ :=
    SfChunkPos.firstBlock_of_expandStmts l (newLabel l F) B.term B.cold rest' (inLbl + 2) tmp []
      [Lir.Stmt.assign dst (.arg (.imm 1))]
  have hjb : (inlineFunc l F).blocks[inLbl + 2]? = some jb := by
    exact hcp.blocksMatch 2 jb (by rw [hexp]; simpa using hjb0)
  have hjbSz : 0 < jb.body.size := by
    have := congrArg List.length hjbBody; simp at this; omega
  have hjbStmt0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
    have : jb.body.toList[0]? = some (.assign dst (.arg (.imm 1))) := by rw [hjbBody]; simp
    simpa [Array.getElem?_eq_getElem hjbSz] using this
  have hcpNext : SfChunkPos l F fr₁.label B (fr₁.pos + 1) (inLbl + 2) 1 := by
    refine ⟨tmp, [], [Lir.Stmt.assign dst (.arg (.imm 1))], rest', {
      bLookup := hcp.bLookup
      tmpGe := hcp.tmpGe
      split := by
        have htake : B.body.toList.take (fr₁.pos + 1) = B.body.toList.take fr₁.pos ++ [B.body[fr₁.pos]] := by
          rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hpos]; simp
        rw [htake, List.append_assoc]; simpa [hrest] using hcp.split
      posLe := by omega
      blocksMatch := fun k blk hk => by
        have hidx : inLbl + 2 + k = inLbl + (2 + k) := by dsimp only [inLbl, Lir.Label]; omega
        rw [hidx]
        exact hcp.blocksMatch (2 + k) blk (by
          rw [hexp]; dsimp only
          have : (b0 :: b1 :: (expandStmts l (newLabel l F) B.term B.cold rest' (inLbl + 2) tmp []
            [Lir.Stmt.assign dst (.arg (.imm 1))]).1)[2 + k]? =
            (expandStmts l (newLabel l F) B.term B.cold rest' (inLbl + 2) tmp []
            [Lir.Stmt.assign dst (.arg (.imm 1))]).1[k]? := by
            simp [Nat.add_comm 2 k]
          rw [this]; exact hk)
      inPosEq := rfl
      endLbl := by
        have h1 := hcp.endLbl; rw [hrest] at h1
        simp only [stmtsExtra, stmtExtra, hcls, siteExtra] at h1
        dsimp only [inLbl, Lir.Label] at h1 ⊢; omega }⟩
  cases hx : fr₁.env[x]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hstmt, Lir.evalArgs, Lir.Arg.eval, hx])
  | some xVal =>
    have hx₂ : fr₂.env[x]? = some xVal := by rw [hxEq, hx]
    let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    let wFr0 : Lir.Frame := { fn := l.freeDeepWrapper, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 xVal }
    let fdFr0 : Lir.Frame := { fn := l.freeDeepProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 xVal }
    have hwb : (freeDeepWrapperFunc l.freeDeepProc).blocks[0]? =
        some { body := #[.call [] l.freeDeepProc [.v 0]], term := .ret [.imm 1] } := rfl
    have sCallWrap : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call (vs := [xVal]) hF hB hpos hstmt
        (by simp [Lir.evalArgs, Lir.Arg.eval, hx])
        (by simp [Lir.enter, hr.freeDeepWrap, freeDeepWrapperFunc, decrementWrapper, Lir.bindParams, wFr0])
    have sCallFdRaw : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } =
        .next { mem, ctx, stack := fdFr0 :: { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call (fr := wFr0) (vs := [xVal]) hr.freeDeepWrap hwb (by simp [wFr0]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, wFr0])
        (by simp [Lir.enter, hr.freeDeepProc, freeDeep_params, Lir.bindParams, fdFr0])
    have hb0Pos : fr₂.pos = b0.body.size := by simp [b0, hcp.inPosEq]
    by_cases htnz : Lir.Cond.holds .tnz .w64 xVal 1 = true
    · let fdEnv1 : Lir.Env := (fdFr0.env.insert 1 xVal).insert 2 0
      let fdEnv3 : Lir.Env := fdEnv1.insert 8 0
      have sFd0 : Lir.semStep raw
          { mem, ctx, stack := fdFr0 :: { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { fdFr0 with label := 1, pos := 0, env := fdEnv1 } :: { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := fdFr0) hr.freeDeepProc freeDeep_blk0 rfl]
        simp [Lir.takeEdge, Lir.evalArgs, Lir.Arg.eval, fdFr0, freeDeep_blk1, Lir.bindParams, fdEnv1]
      have hfdEnv1_1 : fdEnv1[1]? = some xVal := by
        dsimp only [fdEnv1]; rw [Lir.env_insert_ne _ _ (by decide)]; simp
      have hfdEnv1_2 : fdEnv1[2]? = some 0 := by simp [fdEnv1]
      have sFd1 : Lir.semStep raw
          { mem, ctx, stack := { fdFr0 with label := 1, pos := 0, env := fdEnv1 } :: { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { fdFr0 with label := 3, pos := 0, env := fdEnv3 } :: { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fdFr0 with label := 1, pos := 0, env := fdEnv1 }) hr.freeDeepProc freeDeep_blk1 rfl]
        simp [Lir.Arg.eval, hfdEnv1_1, htnz, Lir.takeEdge, Lir.evalArgs, hfdEnv1_2, freeDeep_blk3, Lir.bindParams, fdEnv3]
      have hfdEnv3_8 : fdEnv3[8]? = some 0 := by simp [fdEnv3]
      have heq0 : Lir.Cond.holds .eq .w64 0 0 = true := by decide
      have sFd3 : Lir.semStep raw
          { mem, ctx, stack := { fdFr0 with label := 3, pos := 0, env := fdEnv3 } :: { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { fdFr0 with label := 7, pos := 0, env := fdEnv3 } :: { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fdFr0 with label := 3, pos := 0, env := fdEnv3 }) hr.freeDeepProc freeDeep_blk3 rfl]
        simp [Lir.Arg.eval, hfdEnv3_8, heq0, Lir.takeEdge, Lir.evalArgs, freeDeep_blk7, Lir.bindParams]
      have sFdRet : Lir.semStep raw
          { mem, ctx, stack := { fdFr0 with label := 7, pos := 0, env := fdEnv3 } :: { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fdFr0 with label := 7, pos := 0, env := fdEnv3 }) hr.freeDeepProc freeDeep_blk7 rfl]
        simp [Lir.evalArgs, Lir.bindParams]
      have sWrapRet : Lir.semStep raw
          { mem, ctx, stack := { wFr0 with pos := 1, dsts := [] } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { wFr0 with pos := 1, dsts := [] }) hr.freeDeepWrap hwb rfl]
        simp [Lir.evalArgs, Lir.Arg.eval, caller₁', Lir.bindParams]
      have sInlBr : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := inLbl + 2, pos := 0, dsts := [] } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := fr₂) hF' hb0 hb0Pos]
        have hfwd : ¬ (inLbl + 2 ≤ fr₂.label) := by dsimp only [inLbl, Lir.Label]; omega
        simp [b0, Lir.Arg.eval, hx₂, htnz, Lir.takeEdge, Lir.evalArgs, hjb, hjbPar, Lir.bindParams, hdsts₂, hfwd]
      have sInlAss : Lir.semStep (inlineProgram l raw)
          { mem, ctx, stack := { fr₂ with label := inLbl + 2, pos := 0, dsts := [] } :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := inLbl + 2, pos := 1, env := fr₂.env.insert dst 1, dsts := [] } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (fr := { fr₂ with label := inLbl + 2, pos := 0, dsts := [] })
          hF' hjb hjbSz hjbStmt0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
      refine .sync sCallWrap (.charge sCallFdRaw (.free sFd0 (.free sFd1 (.free sFd3 (.free sFdRet (.free sWrapRet (.refl _)))))))
        sInlBr (.free sInlAss (.refl _)) (by simp) ?_
      exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) rfl) hrestStk,
        fun _ _ h => by cases h; rfl⟩
    · have htnzF : Lir.Cond.holds .tnz .w64 xVal 1 = false := Bool.eq_false_iff.mpr htnz
      have hFdGet : (inlineProgram l raw).funcs[l.freeDeepProc]? = some Rt.Rc.Gen.freeDeep := by
        rw [inlineProgram_get_ge l raw (by simp [Layout.freeDeepProc, Layout.staticFreeBase, Layout.init, Layout.incProc]; omega)]
        exact hr.freeDeepProc
      have sInlBr : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := inLbl + 1, pos := 0, dsts := [] } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := fr₂) hF' hb0 hb0Pos]
        have hfwd : ¬ (inLbl + 1 ≤ fr₂.label) := by dsimp only [inLbl, Lir.Label]; omega
        simp [b0, b1, Lir.Arg.eval, hx₂, htnzF, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams, hdsts₂, hfwd]
      have sInlCall : Lir.semStep (inlineProgram l raw)
          { mem, ctx, stack := { fr₂ with label := inLbl + 1, pos := 0, dsts := [] } :: rest₂ } =
          .next { mem, ctx, stack := fdFr0 :: { fr₂ with label := inLbl + 1, pos := 1, dsts := [] } :: rest₂ } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call (fr := { fr₂ with label := inLbl + 1, pos := 0, dsts := [] })
          (vs := [xVal]) hF' hb1 (by simp [b1]) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, hx₂])
          (by simp [Lir.enter, hFdGet, freeDeep_params, Lir.bindParams, fdFr0])
      have hfdGe : l.sourceCount ≤ l.freeDeepProc := by
        simp [Layout.freeDeepProc, Layout.staticFreeBase, Layout.init, Layout.incProc]; omega
      refine .sync sCallWrap (.charge sCallFdRaw (.refl _)) sInlBr (.charge sInlCall (.refl _)) (by simp) ?_
      refine ⟨rfl, rfl, .cons (.runtime hfdGe) (.consFreeDeep ⟨rfl, rfl, rfl, rfl⟩ hlt hfn hF rfl rfl
        ⟨rfl, rfl⟩ ⟨b1, hb1, rfl, rfl⟩ ⟨jb, hjb, hjbPar, hjbSz, by rw [Array.getElem?_eq_getElem hjbSz, hjbStmt0]⟩
        hcpNext hagree hrestStk), fun _ _ h => by cases h; rfl⟩

private theorem step_resetD {l : Layout} {raw : Lir.Program}
    (hr : StaticFreeRuntime l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask : UInt64}
    {tmp : Nat} {params : List Lir.VReg} {acc rest : List Lir.Stmt}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn)
    (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : SfChunkAt l F fr₁.label B fr₁.pos fr₂.label fr₂.pos tmp params acc rest)
    (hpos : fr₁.pos < B.body.size)
    {rest' : List Lir.Stmt} (hrest : rest = B.body[fr₁.pos] :: rest')
    (hcls : classify l B.body[fr₁.pos] = some (.resetD dst x idx lay cls mask))
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env)
    (hdsts₂ : fr₂.dsts = [])
    (hrestStk : SfStackRel l raw rest₁ rest₂) :
    SfMatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  have hB := hcp.bLookup
  obtain ⟨c, hc, hstmt, hlay, hlayCls, _, _⟩ := classify_eq_resetD hcls
  have hargsLt := Inline.call_args_lt_freshBase hB (hstmt ▸ Array.getElem_mem_toList hpos)
  have hxLt : (x : Nat) < freshBase F :=
    Nat.lt_of_le_of_lt (Inline.mem_le_argsMax (by simp)) hargsLt
  have hxEq : fr₂.env[x]? = fr₁.env[x]? := (hagree x hxLt).symm
  have hF' : (inlineProgram l raw).funcs[fr₂.fn]? = some (inlineFunc l F) := by
    rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  let dead := deadFields lay.nobj mask
  let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
  let bodyStmts : List Lir.Stmt :=
    mkDeadLoads x tmp dead ++ mkShellStores x hdr lay.nobj ++
      mkDeadDecs l.freeDeepProc tmp dead ++ [Lir.Stmt.assign dst (.arg (.v x))]
  obtain ⟨inBlk, post, hin0, _, hinBody, _, _⟩ :=
    SfChunkPos.firstBlock_of_expandStmts l (newLabel l F) B.term B.cold rest' fr₂.label
      (tmp + dead.length) params (bodyStmts.reverse ++ acc)
  have hexp : expandStmts l (newLabel l F) B.term B.cold rest fr₂.label tmp params acc =
      expandStmts l (newLabel l F) B.term B.cold rest' fr₂.label (tmp + dead.length) params
        (bodyStmts.reverse ++ acc) := by
    rw [hrest]; simp [expandStmts, stepSingle, hcls, dead, hdr, bodyStmts]
  have hinBlk : (inlineFunc l F).blocks[fr₂.label]? = some inBlk := by
    simpa using hcp.blocksMatch 0 inBlk (by rw [hexp]; exact hin0)
  have hbodySplit : inBlk.body.toList = acc.reverse ++ bodyStmts ++ post := by
    simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hinBody
  have hcpNext : SfChunkPos l F fr₁.label B (fr₁.pos + 1) fr₂.label
      (fr₂.pos + dead.length + (1 + lay.nobj) + dead.length + 1) := by
    refine ⟨tmp + dead.length, params, bodyStmts.reverse ++ acc, rest', {
      bLookup := hcp.bLookup
      tmpGe := by have := hcp.tmpGe; omega
      split := by
        have htake : B.body.toList.take (fr₁.pos + 1) = B.body.toList.take fr₁.pos ++ [B.body[fr₁.pos]] := by
          rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hpos]; simp
        rw [htake, List.append_assoc]; simpa [hrest] using hcp.split
      posLe := by omega
      blocksMatch := fun k blk hk => hcp.blocksMatch k blk (by rw [hexp]; exact hk)
      inPosEq := by
        rw [hcp.inPosEq]
        simp only [List.length_append, List.length_reverse, bodyStmts, mkDeadLoads_length,
          mkShellStores_length, mkDeadDecs_length, List.length_cons, List.length_nil]
        omega
      endLbl := by
        have h1 := hcp.endLbl; rw [hrest] at h1
        simp only [stmtsExtra, stmtExtra, hcls, siteExtra] at h1
        dsimp only [Lir.Label] at h1 ⊢; omega }⟩
  cases hx : fr₁.env[x]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hstmt, Lir.evalArgs, Lir.Arg.eval, hx])
  | some xVal =>
    have hx₂ : fr₂.env[x]? = some xVal := by rw [hxEq, hx]
    have hraw := raw_resetD_setup hr (mem := mem) (ctx := ctx) (rest := rest₁) hF hB hpos hc hlay hlayCls hstmt hx
    dsimp only at hraw
    cases hlf : loadFieldsMem mem xVal (List.range lay.nobj) with
    | none =>
      rw [hlf] at hraw
      exact .rawStuckWithin (c₁ := 1) (by omega) hraw
    | some allVals =>
      rw [hlf] at hraw
      cases hws : writeShellMem mem xVal hdr lay.nobj with
      | none =>
        rw [hws] at hraw
        exact .rawStuckWithin (c₁ := 1) (by omega) hraw
      | some mem₁ =>
        rw [hws] at hraw
        obtain ⟨wEnv, s₁', hw0, hw1, hwVals, sCallRaw, hstarRaw⟩ := hraw
        obtain ⟨deadVals, hloadDead, hlenDead, hdeadEq⟩ :=
          loadFieldsMem_sublist hlf dead (fun j hj => deadFields_lt lay.nobj mask hj)
        have hbodyLoads : inBlk.body.toList =
            acc.reverse ++ mkDeadLoads x tmp dead ++
              (mkShellStores x hdr lay.nobj ++ mkDeadDecs l.freeDeepProc tmp dead ++
                [Lir.Stmt.assign dst (.arg (.v x))] ++ post) := by
          simpa [bodyStmts, List.append_assoc] using hbodySplit
        have hxTmp : (x : Nat) < tmp := Nat.lt_of_lt_of_le hxLt hcp.tmpGe
        obtain ⟨env1, hstarLoads, hag1, hdeadEnv⟩ :=
          exec_mkDeadLoads (p := inlineProgram l raw) (F := inlineFunc l F) (B := inBlk)
            (fn := fr₂.fn) (lbl := fr₂.label) (x := x) (xVal := xVal) (ctx := ctx) (rest := rest₂)
            hF' hinBlk hxTmp hx₂ hbodyLoads hloadDead
        have haccLen : acc.reverse.length = fr₂.pos := by simp [hcp.inPosEq]
        have hx1 : env1[x]? = some xVal := by rw [hag1 x hxTmp]; exact hx₂
        have hbodyShell : inBlk.body.toList =
            (acc.reverse ++ mkDeadLoads x tmp dead) ++ mkShellStores x hdr lay.nobj ++
              (mkDeadDecs l.freeDeepProc tmp dead ++ [Lir.Stmt.assign dst (.arg (.v x))] ++ post) := by
          simpa [List.append_assoc] using hbodyLoads
        have hsh := exec_mkShellStores (p := inlineProgram l raw) (F := inlineFunc l F) (B := inBlk)
          (fn := fr₂.fn) (lbl := fr₂.label) (x := x) (xVal := xVal) (hdr := hdr) (ctx := ctx) (rest := rest₂)
          hF' hinBlk hx1 hbodyShell (mem := mem)
        rw [hws] at hsh
        have hstarInlSetup : Sem.Star (Lir.semStep (inlineProgram l raw))
            { mem, ctx, stack := { fr₂ with dsts := [] } :: rest₂ } 0
            { mem := mem₁, ctx, stack := { fr₂ with pos := fr₂.pos + dead.length + (1 + lay.nobj), env := env1, dsts := [] } :: rest₂ } := by
          have h1 : Sem.Star (Lir.semStep (inlineProgram l raw))
              { mem, ctx, stack := { fr₂ with dsts := [] } :: rest₂ } 0
              { mem, ctx, stack := { fr₂ with pos := fr₂.pos + dead.length, env := env1, dsts := [] } :: rest₂ } := by
            simpa [haccLen] using hstarLoads
          have h2 : Sem.Star (Lir.semStep (inlineProgram l raw))
              { mem, ctx, stack := { fr₂ with pos := fr₂.pos + dead.length, env := env1, dsts := [] } :: rest₂ } 0
              { mem := mem₁, ctx, stack := { fr₂ with pos := fr₂.pos + dead.length + (1 + lay.nobj), env := env1, dsts := [] } :: rest₂ } := by
            simpa [List.length_append, haccLen, mkDeadLoads_length] using hsh
          exact h1.trans h2
        -- Note: `mkShellStores` has length `1 + lay.nobj ≥ 1`, so `hstarInlSetup` has ≥ 1 step!
        have hne : ({ mem, ctx, stack := { fr₂ with dsts := [] } :: rest₂ } : Lir.State) ≠
            { mem := mem₁, ctx, stack := { fr₂ with pos := fr₂.pos + dead.length + (1 + lay.nobj), env := env1, dsts := [] } :: rest₂ } := by
          intro heq
          have hfr := congrArg (fun s => (s.stack.head?.map (·.pos))) heq
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hfr
          omega
        obtain ⟨s₂', hs₂, hstarInlTail⟩ := Inline.star_zero_split hstarInlSetup hne
        rw [show ({ fr₂ with dsts := [] } : Lir.Frame) = fr₂ by cases fr₂; cases hdsts₂; rfl] at hs₂
        have hwrapF : raw.funcs[l.resetDWrapper idx]? = some (mkResetUWrapper l.freeDeepProc lay cls) := by
          rw [hlay]; exact hr.resetDWrap idx c cls hc (by rwa [← hlay])
        have hshape := mkResetUWrapper_decLoopShape l.freeDeepProc lay cls
        have hlenAll : allVals.length = lay.nobj := by simpa using loadFieldsMem_length hlf
        have hwvalsAll : ∀ j < lay.nobj, ∃ v, wEnv[2 + j]? = some v := fun j hj => by
          rw [hwVals j hj]; exact ⟨allVals[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
        let decBase := fr₂.pos + dead.length + (1 + lay.nobj)
        have hdecs : ∀ k < dead.length,
            inBlk.body[decBase + k]? = some (.call [] l.freeDeepProc [.v (tmp + k)]) := fun k hk => by
          have hpreLen : (acc.reverse ++ mkDeadLoads x tmp dead ++ mkShellStores x hdr lay.nobj).length = decBase := by
            simp [decBase, haccLen, mkDeadLoads_length, mkShellStores_length]; omega
          have hget : inBlk.body.toList[decBase + k]? =
              (mkDeadDecs l.freeDeepProc tmp dead)[k]? := by
            have hb' : inBlk.body.toList =
                (acc.reverse ++ mkDeadLoads x tmp dead ++ mkShellStores x hdr lay.nobj) ++
                  (mkDeadDecs l.freeDeepProc tmp dead ++ ([Lir.Stmt.assign dst (.arg (.v x))] ++ post)) := by
              simpa [bodyStmts, List.append_assoc] using hbodySplit
            rw [hb', List.getElem?_append_right (by omega), hpreLen, Nat.add_sub_cancel_left,
              List.getElem?_append_left (by rw [mkDeadDecs_length]; exact hk)]
          have hmk : ∀ (base : Nat) (ds : List Nat) (q : Nat), q < ds.length →
              (mkDeadDecs l.freeDeepProc base ds)[q]? = some (.call [] l.freeDeepProc [.v (base + q)]) := by
            intro base ds; induction ds generalizing base with
            | nil => intro _ hq; simp at hq
            | cons _ ds ih =>
              intro q hq
              cases q with
              | zero => simp [mkDeadDecs]
              | succ q' =>
                simpa [mkDeadDecs, Nat.add_assoc, Nat.add_comm 1 q'] using ih (base + 1) q' (by simp at hq; omega)
          rw [← Array.getElem?_toList, hget, hmk tmp dead k hk]
        have hfinPos : decBase + dead.length < inBlk.body.size := by
          have := congrArg List.length hbodySplit
          simp only [Array.length_toList, List.length_append, haccLen, bodyStmts,
            mkDeadLoads_length, mkShellStores_length, mkDeadDecs_length, List.length_cons, List.length_nil] at this
          omega
        have hfinStmt : inBlk.body[decBase + dead.length]? = some (.assign dst (.arg (.v x))) := by
          have hpreLen : (acc.reverse ++ mkDeadLoads x tmp dead ++ mkShellStores x hdr lay.nobj ++
              mkDeadDecs l.freeDeepProc tmp dead).length = decBase + dead.length := by
            simp [decBase, haccLen, mkDeadLoads_length, mkShellStores_length, mkDeadDecs_length]; omega
          rw [← Array.getElem?_toList]
          have hb' : inBlk.body.toList =
              (acc.reverse ++ mkDeadLoads x tmp dead ++ mkShellStores x hdr lay.nobj ++
                mkDeadDecs l.freeDeepProc tmp dead) ++ ([Lir.Stmt.assign dst (.arg (.v x))] ++ post) := by
            simpa [bodyStmts, List.append_assoc] using hbodySplit
          rw [hb', List.getElem?_append_right (by omega), hpreLen, Nat.sub_self]; rfl
        have hvalsEq : ∀ q, (hq : q < dead.length) → env1[tmp + q]? = wEnv[2 + dead[q]]? := fun q hq => by
          rw [hdeadEnv q hq, hdeadEq q hq, hwVals dead[q] (deadFields_lt lay.nobj mask (List.getElem_mem hq)),
            List.getElem?_eq_getElem (by
              have := deadFields_lt lay.nobj mask (List.getElem_mem hq); omega)]
        have hagree1 : AgreeBelow (freshBase F) fr₁.env env1 := fun r hr' => by
          rw [hag1 r (Nat.lt_of_lt_of_le hr' hcp.tmpGe), hagree r hr']
        refine .sync sCallRaw hstarRaw hs₂ hstarInlTail (by simp) ?_
        refine ⟨rfl, rfl, .consResetD hwrapF hshape ⟨rfl, rfl, rfl⟩ (Nat.zero_le _) hw0 hw1 hwvalsAll
          hlt hfn hF rfl rfl ⟨rfl, by simp [decBase]⟩ hinBlk
          (by simpa [dead] using (deadFrom_zero lay.nobj mask).symm) (Nat.zero_le _)
          hdecs hvalsEq hx1 hfinPos hfinStmt (by simpa [decBase] using hcpNext) hagree1 hrestStk,
          fun _ _ h => by cases h; rfl⟩

/-! ## Split step handlers for `step_match` -/

private theorem star_succ_split {σ α : Type} {st : σ → Sem.Step σ α} {s₁ s₂ : σ} {c : Nat}
    (h : Sem.Star st s₁ (c + 1) s₂) :
    ∃ s' b c', st s₁ = .next s' b ∧ Sem.Star st s' c' s₂ ∧ (if b then 1 else 0) + c' = c + 1 := by
  generalize hk : c + 1 = k at h
  cases h with
  | refl => omega
  | free hs htail => exact ⟨_, false, _, hs, htail, by simp⟩
  | charge hs htail => exact ⟨_, true, _, hs, htail, by simp; omega⟩

private theorem step_consFreeDeep {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw)
    {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
    {tail₁ tail₂ : List Lir.Frame} {dst x : Lir.VReg} {inLbl : Lir.Label}
    {mem₁ : X86.Memory} {ctx₁ : Lir.Word}
    (hwrap : wrapFr.fn = l.freeDeepWrapper ∧ wrapFr.label = 0 ∧ wrapFr.pos = 1 ∧ wrapFr.dsts = [])
    (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
    (hF : raw.funcs[caller₁.fn]? = some F)
    (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [])
    (hpos₂ : caller₂.label = inLbl + 1 ∧ caller₂.pos = 1)
    (hcallBlk : ∃ cb, (inlineFunc l F).blocks[inLbl + 1]? = some cb ∧
      cb.body = #[.call [] l.freeDeepProc [.v x]] ∧ cb.term = .jump ⟨inLbl + 2, []⟩)
    (hjoinBlk : ∃ jb, (inlineFunc l F).blocks[inLbl + 2]? = some jb ∧
      jb.params = [] ∧ 0 < jb.body.size ∧ jb.body[0]? = some (.assign dst (.arg (.imm 1))))
    (hcpNext : SfChunkPos l F caller₁.label B caller₁.pos (inLbl + 2) 1)
    (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
    (hrest' : SfStackRel l raw tail₁ tail₂) :
    SfMatchedStep l raw { mem := mem₁, ctx := ctx₁, stack := wrapFr :: caller₁ :: tail₁ }
      { mem := mem₁, ctx := ctx₁, stack := caller₂ :: tail₂ } := by
  have hwf : raw.funcs[wrapFr.fn]? = some (freeDeepWrapperFunc l.freeDeepProc) := by
    rw [hwrap.1]; exact hr.freeDeepWrap
  have hwb : (freeDeepWrapperFunc l.freeDeepProc).blocks[wrapFr.label]? =
      some { body := #[.call [] l.freeDeepProc [.v 0]], term := .ret [.imm 1] } := by
    rw [hwrap.2.1]; rfl
  have hwrapRet : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := wrapFr :: caller₁ :: tail₁ } =
      .next { mem := mem₁, ctx := ctx₁, stack := { caller₁ with env := caller₁.env.insert dst 1, dsts := [] } :: tail₁ } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term hwf hwb (by simp [hwrap.2.2.1])]
    simp [Lir.evalArgs, Lir.Arg.eval, hdsts₁, Lir.bindParams]
  have hF' : (inlineProgram l raw).funcs[caller₂.fn]? = some (inlineFunc l F) := by
    rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  obtain ⟨cb, hcb, hcbBody, hcbTerm⟩ := hcallBlk
  obtain ⟨jb, hjb, hjbPar, hjbSz, hjb0⟩ := hjoinBlk
  have hcbLbl : (inlineFunc l F).blocks[caller₂.label]? = some cb := by rw [hpos₂.1]; exact hcb
  have hcbSz : caller₂.pos = cb.body.size := by rw [hpos₂.2, hcbBody]; rfl
  have hinlJmp : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := caller₂ :: tail₂ } =
      .next { mem := mem₁, ctx := ctx₁, stack := { caller₂ with label := inLbl + 2, pos := 0, dsts := [] } :: tail₂ } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term hF' hcbLbl hcbSz]
    have hfwd : ¬ (inLbl + 2 ≤ caller₂.label) := by rw [hpos₂.1]; dsimp only [Lir.Label]; omega
    simp [hcbTerm, Lir.takeEdge, Lir.evalArgs, hjb, hjbPar, Lir.bindParams, hdsts₂, hfwd]
  have hjb0' : jb.body[0] = .assign dst (.arg (.imm 1)) := by
    simp only [Array.getElem?_eq_getElem hjbSz, Option.some.injEq] at hjb0; exact hjb0
  have hinlAss : Lir.semStep (inlineProgram l raw)
      { mem := mem₁, ctx := ctx₁, stack := { caller₂ with label := inLbl + 2, pos := 0, dsts := [] } :: tail₂ } =
      .next { mem := mem₁, ctx := ctx₁, stack := { caller₂ with label := inLbl + 2, pos := 1, env := caller₂.env.insert dst 1, dsts := [] } :: tail₂ } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt (fr := { caller₂ with label := inLbl + 2, pos := 0, dsts := [] })
      hF' hjb hjbSz hjb0' rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
  refine .sync hwrapRet (.refl _) hinlJmp (.free hinlAss (.refl _)) (by omega) ?_
  exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) rfl) hrest',
    fun _ _ h => by cases h; rfl⟩

private theorem step_consResetD {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw)
    {F W : Lir.Func} {B inBlk : Lir.Block} {wFr caller₁ caller₂ : Lir.Frame}
    {tail₁ tail₂ : List Lir.Frame} {dst x deadBase : Lir.VReg}
    {n base oldBase k i decBasePos : Nat} {xVal mask : Lir.Word} {inLbl : Lir.Label}
    {mem₁ : X86.Memory} {ctx₁ : Lir.Word}
    (hW : raw.funcs[wFr.fn]? = some W)
    (hshape : DecLoopShape l.freeDeepProc n base oldBase W)
    (hwPos : wFr.label = base + 2 * k ∧ wFr.pos = 0 ∧ wFr.dsts = [])
    (hkLe : k ≤ n) (hw0 : wFr.env[0]? = some xVal) (hw1 : wFr.env[1]? = some mask)
    (hwvals : ∀ j < n, ∃ v, wFr.env[oldBase + j]? = some v)
    (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
    (hF : raw.funcs[caller₁.fn]? = some F) (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [])
    (hinPos : caller₂.label = inLbl ∧ caller₂.pos = decBasePos + i)
    (hinBlk : (inlineFunc l F).blocks[inLbl]? = some inBlk)
    (hdrop : (deadFields n mask).drop i = deadFrom n mask k)
    (hiLe : i ≤ (deadFields n mask).length)
    (hdecs : ∀ idx < (deadFields n mask).length,
      inBlk.body[decBasePos + idx]? = some (.call [] l.freeDeepProc [.v (deadBase + idx)]))
    (hvals : ∀ idx, (hi : idx < (deadFields n mask).length) →
      caller₂.env[deadBase + idx]? = wFr.env[oldBase + (deadFields n mask)[idx]]?)
    (hx : caller₂.env[x]? = some xVal)
    (hfinPos : decBasePos + (deadFields n mask).length < inBlk.body.size)
    (hfinStmt : inBlk.body[decBasePos + (deadFields n mask).length]? = some (.assign dst (.arg (.v x))))
    (hcpNext : SfChunkPos l F caller₁.label B caller₁.pos inLbl (decBasePos + (deadFields n mask).length + 1))
    (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
    (hrest' : SfStackRel l raw tail₁ tail₂) :
    SfMatchedStep l raw { mem := mem₁, ctx := ctx₁, stack := wFr :: caller₁ :: tail₁ }
      { mem := mem₁, ctx := ctx₁, stack := caller₂ :: tail₂ } := by
  have hloop := raw_freeDeepLoop_step hr hW hshape (mem := mem₁) (ctx := ctx₁) (rest := tail₁)
    hw0 hw1 hdsts₁ hwvals k hkLe
  have hF' : (inlineProgram l raw).funcs[caller₂.fn]? = some (inlineFunc l F) := by
    rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  have hFdGet : (inlineProgram l raw).funcs[l.freeDeepProc]? = some Rt.Rc.Gen.freeDeep := by
    rw [inlineProgram_get_ge l raw (by simp [Layout.freeDeepProc, Layout.staticFreeBase, Layout.init, Layout.incProc]; omega)]
    exact hr.freeDeepProc
  have hwEq : wFr = { fn := wFr.fn, label := base + 2 * k, pos := 0, env := wFr.env, dsts := [] } := by
    cases wFr; dsimp only at hwPos; obtain ⟨rfl, rfl, rfl⟩ := hwPos; rfl
  cases hdf : deadFrom n mask k with
  | nil =>
    rw [hdf] at hloop hdrop
    have hiEq : i = (deadFields n mask).length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hstarRaw : Sem.Star (Lir.semStep raw) { mem := mem₁, ctx := ctx₁, stack := wFr :: caller₁ :: tail₁ } 0
        { mem := mem₁, ctx := ctx₁, stack := { caller₁ with env := caller₁.env.insert dst xVal, dsts := [] } :: tail₁ } := by
      rw [hwEq]; exact hloop
    have hneRaw : ({ mem := mem₁, ctx := ctx₁, stack := wFr :: caller₁ :: tail₁ } : Lir.State) ≠
        { mem := mem₁, ctx := ctx₁, stack := { caller₁ with env := caller₁.env.insert dst xVal, dsts := [] } :: tail₁ } := by
      intro heq; have := congrArg (fun s => s.stack.length) heq; simp at this
    obtain ⟨s₁', hs₁, hstarRaw'⟩ := Inline.star_zero_split hstarRaw hneRaw
    have hfinPos' : caller₂.pos < inBlk.body.size := by rw [hinPos.2, hiEq]; exact hfinPos
    have hfinStmt' : inBlk.body[caller₂.pos] = .assign dst (.arg (.v x)) := by
      have := hfinStmt
      rw [← hiEq, ← hinPos.2, Array.getElem?_eq_getElem hfinPos', Option.some.injEq] at this
      exact this
    have hinBlk' : (inlineFunc l F).blocks[caller₂.label]? = some inBlk := by rw [hinPos.1]; exact hinBlk
    have sInlAss : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := caller₂ :: tail₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { caller₂ with pos := caller₂.pos + 1, env := caller₂.env.insert dst xVal } :: tail₂ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hF' hinBlk' hfinPos' hfinStmt' rfl
        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hx])
    have hcpFin : SfChunkPos l F caller₁.label B caller₁.pos caller₂.label (caller₂.pos + 1) := by
      rw [hinPos.1, hinPos.2, hiEq]; exact hcpNext
    refine .sync hs₁ hstarRaw' sInlAss (.refl _) (by omega) ?_
    exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpFin (hagree.insert_same dst xVal) hdsts₂) hrest',
      fun _ _ h => by cases h; rfl⟩
  | cons j rem =>
    rw [hdf] at hloop hdrop
    obtain ⟨hjLt, val, hval, hrem, hstarRaw⟩ := hloop
    have hiLt : i < (deadFields n mask).length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hheadEq : (deadFields n mask)[i] = j := by
      have h0 : ((deadFields n mask).drop i)[0]? = some j := by rw [hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hiLt, Option.some.injEq] at h0
      exact h0
    have hdropNext : (deadFields n mask).drop (i + 1) = deadFrom n mask (j + 1) := by
      have h1 : (deadFields n mask).drop i = (deadFields n mask)[i] :: (deadFields n mask).drop (i + 1) :=
        List.drop_eq_getElem_cons hiLt
      rw [hdrop, hheadEq, hrem] at h1
      exact (List.cons.inj h1).2.symm
    have hstarRaw' : Sem.Star (Lir.semStep raw) { mem := mem₁, ctx := ctx₁, stack := wFr :: caller₁ :: tail₁ } 1
        { mem := mem₁, ctx := ctx₁, stack :=
          { fn := l.freeDeepProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 val } ::
          { fn := wFr.fn, label := base + 2 * j + 1, pos := 1, env := wFr.env, dsts := [] } :: caller₁ :: tail₁ } := by
      rw [hwEq]; exact hstarRaw
    obtain ⟨s₁', b₁, c₁', hs₁, htail₁, hchgEq⟩ := star_succ_split hstarRaw'
    have hdecStmt := hdecs i hiLt
    have hinPosLt : caller₂.pos < inBlk.body.size := by rw [hinPos.2]; omega
    have hinStmt : inBlk.body[caller₂.pos] = .call [] l.freeDeepProc [.v (deadBase + i)] := by
      rw [← hinPos.2, Array.getElem?_eq_getElem hinPosLt, Option.some.injEq] at hdecStmt; exact hdecStmt
    have hinBlk' : (inlineFunc l F).blocks[caller₂.label]? = some inBlk := by rw [hinPos.1]; exact hinBlk
    have hval₂ : caller₂.env[deadBase + i]? = some val := by
      rw [hvals i hiLt, hheadEq, hval]
    have sInlCall : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := caller₂ :: tail₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack :=
          { fn := l.freeDeepProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 val } ::
          { caller₂ with pos := caller₂.pos + 1, dsts := [] } :: tail₂ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call (vs := [val]) hF' hinBlk' hinPosLt hinStmt
        (by simp [Lir.evalArgs, Lir.Arg.eval, hval₂])
        (by simp [Lir.enter, hFdGet, freeDeep_params, Lir.bindParams])
    have hfdGe : l.sourceCount ≤ l.freeDeepProc := by
      simp [Layout.freeDeepProc, Layout.staticFreeBase, Layout.init, Layout.incProc]; omega
    refine .sync hs₁ htail₁ sInlCall (.refl _) (by omega) ?_
    refine ⟨rfl, rfl, .cons (.runtime hfdGe) (.consResetDCall hW hshape ⟨rfl, rfl, rfl⟩ hjLt hw0 hw1 hwvals
      hlt hfn hF hdsts₁ rfl ⟨hinPos.1, by dsimp; rw [hinPos.2]; omega⟩ hinBlk hdropNext (by omega)
      hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest'), fun _ _ h => by cases h; rfl⟩

private theorem step_consResetDCall {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw)
    {F W : Lir.Func} {B inBlk : Lir.Block} {wFr caller₁ caller₂ : Lir.Frame}
    {tail₁ tail₂ : List Lir.Frame} {dst x deadBase : Lir.VReg}
    {n base oldBase j i decBasePos : Nat} {xVal mask : Lir.Word} {inLbl : Lir.Label}
    {mem₁ : X86.Memory} {ctx₁ : Lir.Word}
    (hW : raw.funcs[wFr.fn]? = some W)
    (hshape : DecLoopShape l.freeDeepProc n base oldBase W)
    (hwPos : wFr.label = base + 2 * j + 1 ∧ wFr.pos = 1 ∧ wFr.dsts = [])
    (hjLt : j < n) (hw0 : wFr.env[0]? = some xVal) (hw1 : wFr.env[1]? = some mask)
    (hwvals : ∀ q < n, ∃ v, wFr.env[oldBase + q]? = some v)
    (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
    (hF : raw.funcs[caller₁.fn]? = some F) (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [])
    (hinPos : caller₂.label = inLbl ∧ caller₂.pos = decBasePos + i)
    (hinBlk : (inlineFunc l F).blocks[inLbl]? = some inBlk)
    (hdrop : (deadFields n mask).drop i = deadFrom n mask (j + 1))
    (hiLe : i ≤ (deadFields n mask).length)
    (hdecs : ∀ idx < (deadFields n mask).length,
      inBlk.body[decBasePos + idx]? = some (.call [] l.freeDeepProc [.v (deadBase + idx)]))
    (hvals : ∀ idx, (hi : idx < (deadFields n mask).length) →
      caller₂.env[deadBase + idx]? = wFr.env[oldBase + (deadFields n mask)[idx]]?)
    (hx : caller₂.env[x]? = some xVal)
    (hfinPos : decBasePos + (deadFields n mask).length < inBlk.body.size)
    (hfinStmt : inBlk.body[decBasePos + (deadFields n mask).length]? = some (.assign dst (.arg (.v x))))
    (hcpNext : SfChunkPos l F caller₁.label B caller₁.pos inLbl (decBasePos + (deadFields n mask).length + 1))
    (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
    (hrest' : SfStackRel l raw tail₁ tail₂) :
    SfMatchedStep l raw { mem := mem₁, ctx := ctx₁, stack := wFr :: caller₁ :: tail₁ }
      { mem := mem₁, ctx := ctx₁, stack := caller₂ :: tail₂ } := by
  have hnextBlk : ∃ nb, W.blocks[base + 2 * (j + 1)]? = some nb ∧ nb.params = [] := by
    by_cases hjn : j + 1 < n
    · exact ⟨_, hshape.brBlk (j + 1) hjn, rfl⟩
    · have heq : j + 1 = n := by omega
      rw [heq]; exact ⟨_, hshape.retBlk, rfl⟩
  obtain ⟨nb, hnb, hnbp⟩ := hnextBlk
  have hwJmp : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := wFr :: caller₁ :: tail₁ } =
      .next { mem := mem₁, ctx := ctx₁, stack := { wFr with label := base + 2 * (j + 1), pos := 0, dsts := [] } :: caller₁ :: tail₁ } false := by
    apply Lir.semStep_next.mpr
    have hcb : W.blocks[wFr.label]? = some ({
        body := #[.call [] l.freeDeepProc [.v (oldBase + j)]]
        term := .jump ⟨base + 2 * j + 2, []⟩ } : Lir.Block) := by
      rw [hwPos.1]; exact hshape.callBlk j hjLt
    rw [Lir.step_term hW hcb (by simp [hwPos.2.1])]
    have heq2 : base + 2 * j + 2 = base + 2 * (j + 1) := by omega
    have hfwd : ¬ (base + 2 * (j + 1) ≤ wFr.label) := by rw [hwPos.1]; omega
    simp [Lir.takeEdge, Lir.evalArgs, heq2, hnb, hnbp, Lir.bindParams, hwPos.2.2, hfwd]
  have hloop := raw_freeDeepLoop_step hr hW hshape (mem := mem₁) (ctx := ctx₁) (rest := tail₁)
    hw0 hw1 hdsts₁ hwvals (j + 1) (by omega)
  have hF' : (inlineProgram l raw).funcs[caller₂.fn]? = some (inlineFunc l F) := by
    rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  have hFdGet : (inlineProgram l raw).funcs[l.freeDeepProc]? = some Rt.Rc.Gen.freeDeep := by
    rw [inlineProgram_get_ge l raw (by simp [Layout.freeDeepProc, Layout.staticFreeBase, Layout.init, Layout.incProc]; omega)]
    exact hr.freeDeepProc
  cases hdf : deadFrom n mask (j + 1) with
  | nil =>
    rw [hdf] at hloop hdrop
    have hiEq : i = (deadFields n mask).length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hfinPos' : caller₂.pos < inBlk.body.size := by rw [hinPos.2, hiEq]; exact hfinPos
    have hfinStmt' : inBlk.body[caller₂.pos] = .assign dst (.arg (.v x)) := by
      have := hfinStmt
      rw [← hiEq, ← hinPos.2, Array.getElem?_eq_getElem hfinPos', Option.some.injEq] at this
      exact this
    have hinBlk' : (inlineFunc l F).blocks[caller₂.label]? = some inBlk := by rw [hinPos.1]; exact hinBlk
    have sInlAss : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := caller₂ :: tail₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { caller₂ with pos := caller₂.pos + 1, env := caller₂.env.insert dst xVal } :: tail₂ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hF' hinBlk' hfinPos' hfinStmt' rfl
        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hx])
    have hcpFin : SfChunkPos l F caller₁.label B caller₁.pos caller₂.label (caller₂.pos + 1) := by
      rw [hinPos.1, hinPos.2, hiEq]; exact hcpNext
    refine .sync hwJmp hloop sInlAss (.refl _) (by omega) ?_
    exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpFin (hagree.insert_same dst xVal) hdsts₂) hrest',
      fun _ _ h => by cases h; rfl⟩
  | cons j' rem =>
    rw [hdf] at hloop hdrop
    obtain ⟨hj'Lt, val, hval, hrem, hstarRaw⟩ := hloop
    have hiLt : i < (deadFields n mask).length := by
      have := congrArg List.length hdrop; simp at this; omega
    have hheadEq : (deadFields n mask)[i] = j' := by
      have h0 : ((deadFields n mask).drop i)[0]? = some j' := by rw [hdrop]; rfl
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hiLt, Option.some.injEq] at h0
      exact h0
    have hdropNext : (deadFields n mask).drop (i + 1) = deadFrom n mask (j' + 1) := by
      have h1 : (deadFields n mask).drop i = (deadFields n mask)[i] :: (deadFields n mask).drop (i + 1) :=
        List.drop_eq_getElem_cons hiLt
      rw [hdrop, hheadEq, hrem] at h1
      exact (List.cons.inj h1).2.symm
    have hdecStmt := hdecs i hiLt
    have hinPosLt : caller₂.pos < inBlk.body.size := by rw [hinPos.2]; omega
    have hinStmt : inBlk.body[caller₂.pos] = .call [] l.freeDeepProc [.v (deadBase + i)] := by
      rw [← hinPos.2, Array.getElem?_eq_getElem hinPosLt, Option.some.injEq] at hdecStmt; exact hdecStmt
    have hinBlk' : (inlineFunc l F).blocks[caller₂.label]? = some inBlk := by rw [hinPos.1]; exact hinBlk
    have hval₂ : caller₂.env[deadBase + i]? = some val := by
      rw [hvals i hiLt, hheadEq, hval]
    have sInlCall : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := caller₂ :: tail₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack :=
          { fn := l.freeDeepProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 val } ::
          { caller₂ with pos := caller₂.pos + 1, dsts := [] } :: tail₂ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call (vs := [val]) hF' hinBlk' hinPosLt hinStmt
        (by simp [Lir.evalArgs, Lir.Arg.eval, hval₂])
        (by simp [Lir.enter, hFdGet, freeDeep_params, Lir.bindParams])
    have hfdGe : l.sourceCount ≤ l.freeDeepProc := by
      simp [Layout.freeDeepProc, Layout.staticFreeBase, Layout.init, Layout.incProc]; omega
    refine .sync hwJmp hstarRaw sInlCall (.refl _) (by simp) ?_
    refine ⟨rfl, rfl, .cons (.runtime hfdGe) (.consResetDCall hW hshape ⟨rfl, rfl, rfl⟩ hj'Lt hw0 hw1 hwvals
      hlt hfn hF hdsts₁ rfl ⟨hinPos.1, by dsimp; rw [hinPos.2]; omega⟩ hinBlk hdropNext (by omega)
      hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest'), fun _ _ h => by cases h; rfl⟩

private theorem step_runtime {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw)
    {fr₁ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame} {mem₁ : X86.Memory} {ctx₁ : Lir.Word}
    (hge : l.sourceCount ≤ fr₁.fn) (hfr₁Dst : fr₁.dsts = []) (hrest : SfStackRel l raw rest₁ rest₂) :
    SfMatchedStep l raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
      { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } := by
  have hFget := inlineProgram_get_ge l raw hge
  cases hF : raw.funcs[fr₁.fn]? with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF])
  | some F =>
    have hF' : (inlineProgram l raw).funcs[fr₁.fn]? = some F := by rw [hFget, hF]
    cases hB : F.blocks[fr₁.label]? with
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB])
    | some B =>
      by_cases hpos : fr₁.pos < B.body.size
      · cases hstmt : B.body[fr₁.pos] with
        | call rs g as =>
          cases hargs : Lir.evalArgs fr₁.env as with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hstmt, hargs])
          | some vs =>
            obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
            cases hent : Lir.enter raw g vs with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hstmt, hargs, hent])
            | some callee₁ =>
              obtain ⟨callee₂, hent₂, hfrCallee, hdstCallee⟩ := heFwd callee₁ hent
              have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                  .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: { fr₁ with pos := fr₁.pos + 1, dsts := rs } :: rest₁ } true := by
                apply Lir.semStep_next.mpr
                exact Lir.step_call hF hB hpos hstmt hargs hent
              have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                  .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: { fr₁ with pos := fr₁.pos + 1, dsts := rs } :: rest₂ } true := by
                apply Lir.semStep_next.mpr
                exact Lir.step_call hF' hB hpos hstmt hargs hent₂
              refine .sync hs₁ (.refl _) hs₂ (.refl _) (by omega) ?_
              exact ⟨rfl, rfl, .cons hfrCallee (.cons (.runtime hge) hrest),
                fun _ _ h => by cases h; exact hdstCallee⟩
        | assign _ _ | limb _ _ _ | store _ _ _ =>
          cases hex : B.body[fr₁.pos].exec fr₁.env mem₁ ctx₁ with
          | none =>
            exact .rawStuck (by unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte, hstmt]; rw [← hstmt]; simp [hex])
          | some pm =>
            have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                .next { mem := pm.2, ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := pm.1 } :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hF hB hpos hstmt rfl (by rw [← hstmt]; exact hex)
            have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                .next { mem := pm.2, ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := pm.1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hF' hB hpos hstmt rfl (by rw [← hstmt]; exact hex)
            refine .sync hs₁ (.refl _) hs₂ (.refl _) (by simp) ?_
            exact ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; exact hfr₁Dst⟩
      · have hposGe : ¬ fr₁.pos < B.body.size := hpos
        cases ht : B.term with
        | jump e =>
          cases he : Lir.evalArgs fr₁.env e.args with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, Lir.takeEdge, he])
          | some vals =>
            cases hT : F.blocks[e.target]? with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, Lir.takeEdge, he, hT])
            | some T =>
              cases hbp : Lir.bindParams fr₁.env T.params vals with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, Lir.takeEdge, he, hT, hbp])
              | some ρ' =>
                have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                    .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := ρ', dsts := [] } :: rest₁ }
                      (decide (e.target ≤ fr₁.label)) := by
                  apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF, hB, hposGe, ht, Lir.takeEdge, he, hT, hbp, hfr₁Dst]
                have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                    .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := ρ', dsts := [] } :: rest₂ }
                      (decide (e.target ≤ fr₁.label)) := by
                  apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF', hB, hposGe, ht, Lir.takeEdge, he, hT, hbp, hfr₁Dst]
                refine .sync hs₁ (.refl _) hs₂ (.refl _) (by omega) ?_
                exact ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; rfl⟩
        | br cond w a b' t f =>
          cases ha : a.eval fr₁.env with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha])
          | some va =>
            cases hb' : b'.eval fr₁.env with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb'])
            | some vb =>
              cases hcond : cond.holds w va vb with
              | true =>
                cases he : Lir.evalArgs fr₁.env t.args with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he])
                | some vals =>
                  cases hT : F.blocks[t.target]? with
                  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he, hT])
                  | some T =>
                    cases hbp : Lir.bindParams fr₁.env T.params vals with
                    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he, hT, hbp])
                    | some ρ' =>
                      have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                          .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := t.target, pos := 0, env := ρ', dsts := [] } :: rest₁ }
                            (decide (t.target ≤ fr₁.label)) := by
                        apply Lir.semStep_next.mpr; unfold Lir.step
                        simp [hF, hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he, hT, hbp, hfr₁Dst]
                      have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                          .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := t.target, pos := 0, env := ρ', dsts := [] } :: rest₂ }
                            (decide (t.target ≤ fr₁.label)) := by
                        apply Lir.semStep_next.mpr; unfold Lir.step
                        simp [hF', hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he, hT, hbp, hfr₁Dst]
                      refine .sync hs₁ (.refl _) hs₂ (.refl _) (by omega) ?_
                      exact ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; rfl⟩
              | false =>
                cases he : Lir.evalArgs fr₁.env f.args with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he])
                | some vals =>
                  cases hT : F.blocks[f.target]? with
                  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he, hT])
                  | some T =>
                    cases hbp : Lir.bindParams fr₁.env T.params vals with
                    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he, hT, hbp])
                    | some ρ' =>
                      have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                          .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := f.target, pos := 0, env := ρ', dsts := [] } :: rest₁ }
                            (decide (f.target ≤ fr₁.label)) := by
                        apply Lir.semStep_next.mpr; unfold Lir.step
                        simp [hF, hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he, hT, hbp, hfr₁Dst]
                      have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                          .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := f.target, pos := 0, env := ρ', dsts := [] } :: rest₂ }
                            (decide (f.target ≤ fr₁.label)) := by
                        apply Lir.semStep_next.mpr; unfold Lir.step
                        simp [hF', hB, hposGe, ht, ha, hb', hcond, Lir.takeEdge, he, hT, hbp, hfr₁Dst]
                      refine .sync hs₁ (.refl _) hs₂ (.refl _) (by omega) ?_
                      exact ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; rfl⟩
        | brOvf op x a b' ok ovf =>
          cases ha : a.eval fr₁.env with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha])
          | some va =>
            cases hb' : b'.eval fr₁.env with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb'])
            | some vb =>
              let ρ₀ := fr₁.env.insert x (op.eval va vb).1
              cases hov : (op.eval va vb).2 with
              | true =>
                cases he : Lir.evalArgs ρ₀ ovf.args with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he])
                | some vals =>
                  cases hT : F.blocks[ovf.target]? with
                  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he, hT])
                  | some T =>
                    cases hbp : Lir.bindParams ρ₀ T.params vals with
                    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he, hT, hbp])
                    | some ρ' =>
                      have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                          .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := ovf.target, pos := 0, env := ρ', dsts := [] } :: rest₁ }
                            (decide (ovf.target ≤ fr₁.label)) := by
                        apply Lir.semStep_next.mpr; unfold Lir.step
                        simp [hF, hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he, hT, hbp, hfr₁Dst]
                      have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                          .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := ovf.target, pos := 0, env := ρ', dsts := [] } :: rest₂ }
                            (decide (ovf.target ≤ fr₁.label)) := by
                        apply Lir.semStep_next.mpr; unfold Lir.step
                        simp [hF', hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he, hT, hbp, hfr₁Dst]
                      refine .sync hs₁ (.refl _) hs₂ (.refl _) (by omega) ?_
                      exact ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; rfl⟩
              | false =>
                cases he : Lir.evalArgs ρ₀ ok.args with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he])
                | some vals =>
                  cases hT : F.blocks[ok.target]? with
                  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he, hT])
                  | some T =>
                    cases hbp : Lir.bindParams ρ₀ T.params vals with
                    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he, hT, hbp])
                    | some ρ' =>
                      have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                          .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := ok.target, pos := 0, env := ρ', dsts := [] } :: rest₁ }
                            (decide (ok.target ≤ fr₁.label)) := by
                        apply Lir.semStep_next.mpr; unfold Lir.step
                        simp [hF, hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he, hT, hbp, hfr₁Dst]
                      have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                          .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := ok.target, pos := 0, env := ρ', dsts := [] } :: rest₂ }
                            (decide (ok.target ≤ fr₁.label)) := by
                        apply Lir.semStep_next.mpr; unfold Lir.step
                        simp [hF', hB, hposGe, ht, ha, hb', hov, Lir.takeEdge, ρ₀, he, hT, hbp, hfr₁Dst]
                      refine .sync hs₁ (.refl _) hs₂ (.refl _) (by omega) ?_
                      exact ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; rfl⟩
        | ret as =>
          cases hargs : Lir.evalArgs fr₁.env as with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, hargs])
          | some vals =>
            exact matched_of_ret hr (vals := vals)
              (by unfold Lir.step; simp only [hF, hB, hposGe, ↓reduceDIte, ht, hargs]; rfl)
              (by unfold Lir.step; simp only [hF', hB, hposGe, ↓reduceDIte, ht, hargs]; rfl) hrest
        | tail g as =>
          cases hargs : Lir.evalArgs fr₁.env as with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, hargs])
          | some vs =>
            obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
            cases hent : Lir.enter raw g vs with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hposGe, ht, hargs, hent])
            | some callee₁ =>
              obtain ⟨callee₂, hent₂, hfrCallee, hdstCallee⟩ := heFwd callee₁ hent
              have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                  .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: rest₁ } true := by
                apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF, hB, hposGe, ht, hargs, hent]
              have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                  .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: rest₂ } true := by
                apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF', hB, hposGe, ht, hargs, hent₂]
              refine .sync hs₁ (.refl _) hs₂ (.refl _) (by omega) ?_
              exact ⟨rfl, rfl, .cons hfrCallee hrest, fun _ _ h => by cases h; exact hdstCallee⟩
        | fail r =>
          refine .sameFinal (r := .resource r) ?_ ?_
          · rw [Lir.semStep]; unfold Lir.step; simp [hF, hB, hposGe, ht]; exact .fail
          · rw [Lir.semStep]; unfold Lir.step; simp [hF', hB, hposGe, ht]; exact .fail
        | trap =>
          refine .sameFinal (r := .trap) ?_ ?_
          · rw [Lir.semStep]; unfold Lir.step; simp [hF, hB, hposGe, ht]; exact .trap
          · rw [Lir.semStep]; unfold Lir.step; simp [hF', hB, hposGe, ht]; exact .trap

private theorem argMax_mono_local (x : Lir.Arg) {a b : Nat} (h : a ≤ b) :
    Inline.argMax x a ≤ Inline.argMax x b := by
  cases x <;> simp [Inline.argMax] <;> omega

private theorem argsMax_mono_local (xs : List Lir.Arg) {a b : Nat} (h : a ≤ b) :
    argsMax xs a ≤ argsMax xs b := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (argMax_mono_local x h)

private theorem step_source {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame}
    {rest₁ rest₂ : List Lir.Frame} {mem₁ : X86.Memory} {ctx₁ : Lir.Word}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn)
    (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : SfChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env)
    (hdsts : fr₂.dsts = fr₁.dsts) (hfr₁Dst : fr₁.dsts = [])
    (hrest : SfStackRel l raw rest₁ rest₂) :
    SfMatchedStep l raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
      { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } := by
  obtain ⟨tmp, params, acc, rest, cp⟩ := hcp
  have hB := cp.bLookup
  have hF' : (inlineProgram l raw).funcs[fr₂.fn]? = some (inlineFunc l F) := by
    rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  by_cases hpos : fr₁.pos < B.body.size
  · obtain ⟨rest', hrestEq⟩ := SfChunkPos.rest_cons cp hpos
    cases hcls : classify l B.body[fr₁.pos] with
    | none =>
      obtain ⟨⟨blk, hblk, hinPosLt, hinStmt⟩, hcpNext⟩ :=
        SfChunkPos.step_normal cp hrestEq hcls hpos rfl
      have hsMax : stmtMax B.body[fr₁.pos] 0 < freshBase F := by
        have := Inline.stmt_le_maxVReg hB (Array.getElem_mem_toList hpos); unfold freshBase; omega
      have hinStmt' : blk.body[fr₂.pos] = B.body[fr₁.pos] := by
        simp only [Array.getElem?_eq_getElem hinPosLt, Option.some.injEq] at hinStmt; exact hinStmt
      cases hstmt : B.body[fr₁.pos] with
      | call rs g as =>
        have hargsLt : argsMax as 0 < freshBase F := by
          have : argsMax as 0 ≤ stmtMax B.body[fr₁.pos] 0 := by
            rw [hstmt]; unfold stmtMax; exact argsMax_mono_local _ (Nat.zero_le _)
          omega
        have hargsEq := hagree.evalArgs_eq hargsLt
        cases hargs : Lir.evalArgs fr₁.env as with
        | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hstmt, hargs])
        | some vs =>
          obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
          cases hent : Lir.enter raw g vs with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hstmt, hargs, hent])
          | some callee₁ =>
            obtain ⟨callee₂, hent₂, hfrCallee, hdstCallee⟩ := heFwd callee₁ hent
            have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: { fr₁ with pos := fr₁.pos + 1, dsts := rs } :: rest₁ } true := by
              apply Lir.semStep_next.mpr; exact Lir.step_call hF hB hpos hstmt hargs hent
            have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } =
                .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: { fr₂ with pos := fr₂.pos + 1, dsts := rs } :: rest₂ } true := by
              apply Lir.semStep_next.mpr
              exact Lir.step_call hF' hblk hinPosLt (hinStmt'.trans hstmt) (hargsEq.symm.trans hargs) hent₂
            refine .sync hs₁ (.refl _) hs₂ (.refl _) (by omega) ?_
            exact ⟨rfl, rfl, .cons hfrCallee (.cons (.source hlt hfn hF hcpNext hagree rfl) hrest),
              fun _ _ h => by cases h; exact hdstCallee⟩
      | assign _ _ | limb _ _ _ | store _ _ _ =>
        cases hex : B.body[fr₁.pos].exec fr₁.env mem₁ ctx₁ with
        | none =>
          exact .rawStuck (by unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte, hstmt]; rw [← hstmt]; simp [hex])
        | some pm =>
          obtain ⟨env₂', hex₂, hagree'⟩ := (AgreeBelow.stmt_exec hagree hsMax mem₁ ctx₁).1 pm.1 pm.2 hex
          have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
              .next { mem := pm.2, ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := pm.1 } :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hF hB hpos hstmt rfl (by rw [← hstmt]; exact hex)
          have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } =
              .next { mem := pm.2, ctx := ctx₁, stack := { fr₂ with pos := fr₂.pos + 1, env := env₂' } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hF' hblk hinPosLt (hinStmt'.trans hstmt) rfl (by rw [← hstmt]; exact hex₂)
          refine .sync hs₁ (.refl _) hs₂ (.refl _) (by simp) ?_
          exact ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hagree' hdsts) hrest, fun _ _ h => by cases h; exact hfr₁Dst⟩
    | some site =>
      cases site with
      | freeLeaf dst x => exact step_freeLeaf hr hlt hfn hF cp hpos hrestEq hcls hagree (hdsts.trans hfr₁Dst) hrest
      | freeDeep dst x => exact step_freeDeep hr hlt hfn hF cp hpos hrestEq hcls hagree (hdsts.trans hfr₁Dst) hrest
      | resetD dst x idx lay cls mask =>
        exact step_resetD hr hlt hfn hF cp hpos hrestEq hcls hagree (hdsts.trans hfr₁Dst) hrest
  · have hposEq : fr₁.pos = B.body.size := Nat.le_antisymm cp.posLe (Nat.not_lt.mp hpos)
    obtain ⟨blk, hblk, hinPosEq, htermEq, hlblEnd⟩ := SfChunkPos.at_term ⟨tmp, params, acc, rest, cp⟩ hposEq
    have hinPosGe : ¬ fr₂.pos < blk.body.size := by omega
    have htMax : termMax B.term 0 < freshBase F := by
      have := Inline.term_le_maxVReg hB; unfold freshBase; omega
    cases ht : B.term with
    | jump e =>
      have heMax : Inline.edgeMax e 0 < freshBase F := by simpa [ht, termMax] using htMax
      exact takeEdge_source hlt hfn hF hB hlblEnd hagree hfr₁Dst (hdsts.trans hfr₁Dst) heMax hrest
        (by unfold Lir.step; simp [hF, hB, hpos, ht])
        (by unfold Lir.step; simp [hF', hblk, hinPosGe, htermEq, ht, relabelTerm])
    | br cond w a b' t f =>
      have haLt : Inline.argMax a 0 < freshBase F := by
        have : Inline.argMax a 0 ≤ termMax B.term 0 := by
          rw [ht]; unfold termMax
          exact Nat.le_trans (Inline.le_argMax b' _) (Nat.le_trans (Inline.le_edgeMax t _) (Inline.le_edgeMax f _))
        omega
      have hbLt : Inline.argMax b' 0 < freshBase F := by
        have : Inline.argMax b' 0 ≤ termMax B.term 0 := by
          rw [ht]; unfold termMax
          exact Nat.le_trans (argMax_mono_local b' (Nat.zero_le _))
            (Nat.le_trans (Inline.le_edgeMax t _) (Inline.le_edgeMax f _))
        omega
      have haEq := hagree.arg_eval haLt
      have hbEq := hagree.arg_eval hbLt
      cases ha : a.eval fr₁.env with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha])
      | some va =>
        cases hb' : b'.eval fr₁.env with
        | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb'])
        | some vb =>
          by_cases hcond : cond.holds w va vb = true
          · have heMax : Inline.edgeMax t 0 < freshBase F := by
              have : Inline.edgeMax t 0 ≤ termMax B.term 0 := by
                rw [ht]; unfold termMax
                exact Nat.le_trans (argsMax_mono_local t.args (Nat.zero_le _)) (Inline.le_edgeMax f _)
              omega
            exact takeEdge_source hlt hfn hF hB hlblEnd hagree hfr₁Dst (hdsts.trans hfr₁Dst) heMax hrest
              (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb', hcond])
              (by unfold Lir.step; simp [hF', hblk, hinPosGe, htermEq, ht, relabelTerm, ← haEq, ha, ← hbEq, hb', hcond])
          · have heMax : Inline.edgeMax f 0 < freshBase F := by
              have : Inline.edgeMax f 0 ≤ termMax B.term 0 := by
                rw [ht]; unfold termMax; exact argsMax_mono_local f.args (Nat.zero_le _)
              omega
            have hcondF : cond.holds w va vb = false := Bool.eq_false_iff.mpr hcond
            exact takeEdge_source hlt hfn hF hB hlblEnd hagree hfr₁Dst (hdsts.trans hfr₁Dst) heMax hrest
              (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb', hcondF])
              (by unfold Lir.step; simp [hF', hblk, hinPosGe, htermEq, ht, relabelTerm, ← haEq, ha, ← hbEq, hb', hcondF])
    | brOvf op x a b' ok ovf =>
      have haLt : Inline.argMax a 0 < freshBase F := by
        have : Inline.argMax a 0 ≤ termMax B.term 0 := by
          rw [ht]; unfold termMax
          exact Nat.le_trans (argMax_mono_local a (Nat.zero_le _))
            (Nat.le_trans (Inline.le_argMax b' _) (Nat.le_trans (Inline.le_edgeMax ok _) (Inline.le_edgeMax ovf _)))
        omega
      have hbLt : Inline.argMax b' 0 < freshBase F := by
        have : Inline.argMax b' 0 ≤ termMax B.term 0 := by
          rw [ht]; unfold termMax
          exact Nat.le_trans (argMax_mono_local b' (Nat.zero_le _))
            (Nat.le_trans (Inline.le_edgeMax ok _) (Inline.le_edgeMax ovf _))
        omega
      have haEq := hagree.arg_eval haLt
      have hbEq := hagree.arg_eval hbLt
      cases ha : a.eval fr₁.env with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha])
      | some va =>
        cases hb' : b'.eval fr₁.env with
        | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb'])
        | some vb =>
          cases hov : (op.eval va vb).2 with
          | true =>
            have heMax : Inline.edgeMax ovf 0 < freshBase F := by
              have : Inline.edgeMax ovf 0 ≤ termMax B.term 0 := by
                rw [ht]; unfold termMax; exact argsMax_mono_local ovf.args (Nat.zero_le _)
              omega
            exact takeEdge_source hlt hfn hF hB hlblEnd (hagree.insert_same x (op.eval va vb).1) hfr₁Dst (hdsts.trans hfr₁Dst) heMax hrest
              (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb', hov])
              (by unfold Lir.step; simp [hF', hblk, hinPosGe, htermEq, ht, relabelTerm, ← haEq, ha, ← hbEq, hb', hov])
          | false =>
            have heMax : Inline.edgeMax ok 0 < freshBase F := by
              have : Inline.edgeMax ok 0 ≤ termMax B.term 0 := by
                rw [ht]; unfold termMax
                exact Nat.le_trans (argsMax_mono_local ok.args (Nat.zero_le _)) (Inline.le_edgeMax ovf _)
              omega
            exact takeEdge_source hlt hfn hF hB hlblEnd (hagree.insert_same x (op.eval va vb).1) hfr₁Dst (hdsts.trans hfr₁Dst) heMax hrest
              (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb', hov])
              (by unfold Lir.step; simp [hF', hblk, hinPosGe, htermEq, ht, relabelTerm, ← haEq, ha, ← hbEq, hb', hov])
    | ret as =>
      have hargsLt : argsMax as 0 < freshBase F := by simpa [ht, termMax] using htMax
      have hargsEq := hagree.evalArgs_eq hargsLt
      cases hargs : Lir.evalArgs fr₁.env as with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs])
      | some vals =>
        exact matched_of_ret hr (vals := vals)
          (by unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte, ht, hargs]; rfl)
          (by unfold Lir.step; simp only [hF', hblk, hinPosGe, ↓reduceDIte, htermEq, ht, relabelTerm, ← hargsEq, hargs]; rfl) hrest
    | tail g as =>
      have hargsLt : argsMax as 0 < freshBase F := by simpa [ht, termMax] using htMax
      have hargsEq := hagree.evalArgs_eq hargsLt
      cases hargs : Lir.evalArgs fr₁.env as with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs])
      | some vs =>
        obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
        cases hent : Lir.enter raw g vs with
        | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs, hent])
        | some callee₁ =>
          obtain ⟨callee₂, hent₂, hfrCallee, hdstCallee⟩ := heFwd callee₁ hent
          have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
              .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: rest₁ } true := by
            apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF, hB, hpos, ht, hargs, hent]
          have hs₂ : Lir.semStep (inlineProgram l raw) { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } =
              .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: rest₂ } true := by
            apply Lir.semStep_next.mpr; unfold Lir.step
            simp [hF', hblk, hinPosGe, htermEq, ht, relabelTerm, ← hargsEq, hargs, hent₂]
          refine .sync hs₁ (.refl _) hs₂ (.refl _) (by omega) ?_
          exact ⟨rfl, rfl, .cons hfrCallee hrest, fun _ _ h => by cases h; exact hdstCallee⟩
    | fail r =>
      refine .sameFinal (r := .resource r) ?_ ?_
      · rw [Lir.semStep]; unfold Lir.step; simp [hF, hB, hpos, ht]; exact .fail
      · rw [Lir.semStep]; unfold Lir.step; simp [hF', hblk, hinPosGe, htermEq, ht, relabelTerm]; exact .fail
    | trap =>
      refine .sameFinal (r := .trap) ?_ ?_
      · rw [Lir.semStep]; unfold Lir.step; simp [hF, hB, hpos, ht]; exact .trap
      · rw [Lir.semStep]; unfold Lir.step; simp [hF', hblk, hinPosGe, htermEq, ht, relabelTerm]; exact .trap

/-! ## Main step matching lemma (`step_match`) -/

private theorem step_match {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw)
    {s₁ s₂ : Lir.State} (hrel : SfStateRel l raw s₁ s₂) :
    SfMatchedStep l raw s₁ s₂ := by
  obtain ⟨hmem, hctx, hstack, htopDst⟩ := hrel
  cases s₁ with | mk mem₁ ctx₁ st₁ =>
  cases s₂ with | mk mem₂ ctx₂ st₂ =>
  dsimp only at hmem hctx hstack htopDst
  subst hmem; subst hctx
  cases hstack with
  | nil => exact .rawStuck (by simp [Lir.step])
  | consFreeDeep hwrap hlt hfn hF hdsts₁ hdsts₂ hpos₂ hcallBlk hjoinBlk hcpNext hagree hrest' =>
    exact step_consFreeDeep hr hwrap hlt hfn hF hdsts₁ hdsts₂ hpos₂ hcallBlk hjoinBlk hcpNext hagree hrest'
  | consResetD hW hshape hwPos hkLe hw0 hw1 hwvals hlt hfn hF hdsts₁ hdsts₂ hinPos hinBlk
      hdrop hiLe hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest' =>
    exact step_consResetD hr hW hshape hwPos hkLe hw0 hw1 hwvals hlt hfn hF hdsts₁ hdsts₂ hinPos hinBlk
      hdrop hiLe hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest'
  | consResetDCall hW hshape hwPos hjLt hw0 hw1 hwvals hlt hfn hF hdsts₁ hdsts₂ hinPos hinBlk
      hdrop hiLe hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest' =>
    exact step_consResetDCall hr hW hshape hwPos hjLt hw0 hw1 hwvals hlt hfn hF hdsts₁ hdsts₂ hinPos hinBlk
      hdrop hiLe hdecs hvals hx hfinPos hfinStmt hcpNext hagree hrest'
  | cons hfr hrest =>
    rename_i fr₁ fr₂ rest₁ rest₂
    have hfr₁Dst : fr₁.dsts = [] := htopDst fr₁ rest₁ rfl
    cases hfr with
    | runtime hge => exact step_runtime hr hge hfr₁Dst hrest
    | emptySource _ hF hnone => exact .rawStuck (by unfold Lir.step; simp [hF, hnone])
    | source hlt hfn hF hcp hagree hdsts =>
      exact step_source hr hlt hfn hF hcp hagree hdsts hfr₁Dst hrest

/-! ## Forward / backward runs and top-level `inlineProgram_sim` -/

private theorem runClocked_step_inv {σ α : Type} {st : σ → Sem.Step σ α}
    {fuel k : Nat} {s s' : σ} {b : Bool} {r : Sem.Result α}
    (hs : st s = .next s' b) (hrun : Sem.runClocked st fuel k s = r) (hnt : r ≠ .timeout) :
    ∃ fuel' k', fuel' < fuel ∧ k = k' + (if b then 1 else 0) ∧ Sem.runClocked st fuel' k' s' = r := by
  cases fuel with
  | zero => simp [Sem.runClocked] at hrun; exact absurd hrun.symm hnt
  | succ f =>
    unfold Sem.runClocked at hrun; rw [hs] at hrun
    cases b with
    | false => exact ⟨f, k, Nat.lt_succ_self f, rfl, hrun⟩
    | true =>
      cases k with
      | zero => simp at hrun; exact absurd hrun.symm hnt
      | succ k' => exact ⟨f, k', Nat.lt_succ_self f, rfl, hrun⟩

private theorem runClocked_star_inv {σ α : Type} {st : σ → Sem.Step σ α} :
    ∀ {s s' : σ} {c : Nat}, Sem.Star st s c s' →
      ∀ {fuel k : Nat} {r : Sem.Result α},
        Sem.runClocked st fuel k s = r → r ≠ .timeout →
        ∃ fuel' k', fuel' ≤ fuel ∧ k = k' + c ∧ Sem.runClocked st fuel' k' s' = r
  | _, _, _, .refl _, fuel, k, _, hrun, _ => ⟨fuel, k, Nat.le_refl _, rfl, hrun⟩
  | _, _, _, .free hs htail, fuel, k, _, hrun, hnt => by
    obtain ⟨f1, k1, hf1, hk1, hrun1⟩ := runClocked_step_inv hs hrun hnt
    obtain ⟨f2, k2, hf2, hk2, hrun2⟩ := runClocked_star_inv htail hrun1 hnt
    exact ⟨f2, k2, by omega, by simp at hk1; omega, hrun2⟩
  | _, _, _, .charge hs htail, fuel, k, _, hrun, hnt => by
    obtain ⟨f1, k1, hf1, hk1, hrun1⟩ := runClocked_step_inv hs hrun hnt
    obtain ⟨f2, k2, hf2, hk2, hrun2⟩ := runClocked_star_inv htail hrun1 hnt
    exact ⟨f2, k2, by omega, by simp at hk1; omega, hrun2⟩

private theorem runClocked_star_inv_lt {σ α : Type} {st : σ → Sem.Step σ α}
    {s s' s'' : σ} {b : Bool} {c fuel k : Nat} {r : Sem.Result α}
    (hs : st s = .next s' b) (hstar : Sem.Star st s' c s'')
    (hrun : Sem.runClocked st fuel k s = r) (hnt : r ≠ .timeout) :
    ∃ fuel' k', fuel' < fuel ∧ k = k' + (if b then 1 else 0) + c ∧ Sem.runClocked st fuel' k' s'' = r := by
  obtain ⟨f1, k1, hf1, hk1, hrun1⟩ := runClocked_step_inv hs hrun hnt
  obtain ⟨f2, k2, hf2, hk2, hrun2⟩ := runClocked_star_inv hstar hrun1 hnt
  exact ⟨f2, k2, by omega, by omega, hrun2⟩

private theorem forward_run {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw) :
    ∀ fuel k s₁ s₂ r, SfStateRel l raw s₁ s₂ →
      Sem.runClocked (Lir.semStep raw) fuel k s₁ = r →
      r ≠ .timeout → r ≠ .stuck →
      ∃ k' r₂, Sem.Reaches (Lir.semStep (inlineProgram l raw)) s₂ k' r₂ ∧ Sem.Result.Refines Eq r r₂ := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro k s₁ s₂ r hrel hrun hnt hns
    have hr1 : Sem.Reaches (Lir.semStep raw) s₁ k r := Sem.runClocked_sound hrun hnt
    cases step_match hr hrel with
    | rawStuck hst =>
      have h2 : Sem.Reaches (Lir.semStep raw) s₁ k .stuck := .final (by rw [Lir.semStep, hst]; exact .stuck)
      exact absurd (hr1.det h2) hns
    | @rawStuckWithin c₁ _ hst =>
      have h2 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) .stuck := hst.mono (by simp) (Nat.le_max_right k c₁)
      have h1 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) r := hr1.mono hnt (Nat.le_max_left k c₁)
      exact absurd (h1.det h2) hns
    | sameFinal hf₁ hf₂ =>
      have heq : r = _ := hr1.det (.final hf₁)
      subst heq
      exact ⟨0, _, .final hf₂, Sem.Result.Refines.refl (fun _ => rfl)⟩
    | sync hs₁ hstar₁ hs₂ hstar₂ _ hrel' =>
      obtain ⟨fuel', k', hflt, _, hrun'⟩ := runClocked_star_inv_lt hs₁ hstar₁ hrun hnt
      obtain ⟨k₂, r₂, hreach₂, href⟩ := ih fuel' hflt k' _ _ r hrel' hrun' hnt hns
      exact ⟨_, r₂, reaches_of_star_reuse (Sem.Star.head hs₂ hstar₂) hreach₂, href⟩

private theorem backward_run {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw) :
    ∀ fuel k s₁ s₂ r, SfStateRel l raw s₁ s₂ →
      Sem.runClocked (Lir.semStep (inlineProgram l raw)) fuel k s₂ = r →
      r ≠ .timeout → (∀ fail, r ≠ .resource fail) →
      ∃ r₁, r₁ ≠ .timeout ∧ Sem.Reaches (Lir.semStep raw) s₁ (k + 12 * fuel) r₁ := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro k s₁ s₂ r hrel hrun hnt hnr
    have hfuelPos : 1 ≤ fuel := by
      cases fuel with
      | zero => simp [Sem.runClocked] at hrun; exact absurd hrun.symm hnt
      | succ _ => omega
    have hr2 : Sem.Reaches (Lir.semStep (inlineProgram l raw)) s₂ k r := Sem.runClocked_sound hrun hnt
    cases step_match hr hrel with
    | rawStuck hst =>
      exact ⟨.stuck, by simp, .final (by rw [Lir.semStep, hst]; exact .stuck)⟩
    | rawStuckWithin hc hst =>
      exact ⟨.stuck, by simp, hst.mono (by simp) (by omega)⟩
    | sameFinal hf₁ hf₂ =>
      have heq : r = _ := hr2.det (.final hf₂)
      subst heq
      exact ⟨r, hnt, .final hf₁⟩
    | @sync _ _ s₁'' s₂'' b₁ b₂ c₁ c₂ hs₁ hstar₁ hs₂ hstar₂ hchg hrel' =>
      obtain ⟨fuel', k', hflt, hkEq, hrun'⟩ := runClocked_star_inv_lt hs₂ hstar₂ hrun hnt
      obtain ⟨r₁, hr₁nt, hreach₁⟩ := ih fuel' hflt k' s₁'' s₂'' r hrel' hrun' hnt hnr
      have htotal := reaches_of_star_reuse (Sem.Star.head hs₁ hstar₁) hreach₁
      exact ⟨r₁, hr₁nt, htotal.mono hr₁nt (by cases b₁ <;> cases b₂ <;> simp at hchg hkEq ⊢ <;> omega)⟩

theorem inlineProgram_sim {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Sem.Sim Eq (fun k => k + 12 * Lir.fuelFor (inlineProgram l raw) k)
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineProgram l raw) k args mem ctx) := by
  let inl := inlineProgram l raw
  have hmain : inl.main = raw.main := rfl
  obtain ⟨heFwd, heNone⟩ := enter_rel l raw (g := raw.main) (vs := args)
  cases hent : Lir.enter raw raw.main args with
  | none =>
    have hent₂ : Lir.enter inl inl.main args = none := by rw [hmain]; exact heNone.mp hent
    have he1 : ∀ k, Lir.eval raw k args mem ctx = .stuck := fun k => by
      simp [Lir.eval, Lir.State.initial, hent]
    have he2 : ∀ k, Lir.eval inl k args mem ctx = .stuck := fun k => by
      simp [Lir.eval, Lir.State.initial, hent₂]
    exact {
      forward := fun k _ => ⟨k, by rw [he1, he2]; exact .stuck⟩
      timeout := fun k hk => by rw [he1] at hk; cases hk }
  | some fr₁ =>
    obtain ⟨fr₂, hent₂, hfr, hdst₁⟩ := heFwd fr₁ hent
    let s₁ : Lir.State := { mem, ctx, stack := [fr₁] }
    let s₂ : Lir.State := { mem, ctx, stack := [fr₂] }
    have hinit₁ : Lir.State.initial raw args mem ctx = some s₁ := by simp [Lir.State.initial, hent, s₁]
    have hinit₂ : Lir.State.initial inl args mem ctx = some s₂ := by simp [Lir.State.initial, hmain, inl, hent₂, s₂]
    have hruns₁ := Lir.runs_eval hinit₁
    have hruns₂ := Lir.runs_eval hinit₂
    have hrel : SfStateRel l raw s₁ s₂ :=
      ⟨rfl, rfl, .cons hfr .nil, fun _ _ h => by cases h; exact hdst₁⟩
    exact {
      forward := fun k hk => by
        by_cases hst : Lir.eval raw k args mem ctx = .stuck
        · exact ⟨0, hst ▸ .stuck⟩
        · have hrun : Sem.runClocked (Lir.semStep raw) (Lir.fuelFor raw k) k s₁ =
              Lir.eval raw k args mem ctx := by rw [Lir.eval_eq, hinit₁]
          obtain ⟨k', r₂, hreach₂, href⟩ := forward_run hr (Lir.fuelFor raw k) k s₁ s₂ _ hrel hrun hk hst
          exact ⟨k', hruns₂.eq hreach₂ ▸ href⟩
      timeout := fun k hk => by
        by_cases hto : Lir.eval inl k args mem ctx = .timeout
        · exact .inl hto
        · by_cases hres : ∃ fail, Lir.eval inl k args mem ctx = .resource fail
          · exact .inr hres
          · have hres' : ∀ fail, Lir.eval inl k args mem ctx ≠ .resource fail := fun fail h => hres ⟨fail, h⟩
            have hrun₂ : Sem.runClocked (Lir.semStep inl) (Lir.fuelFor inl k) k s₂ =
                Lir.eval inl k args mem ctx := by rw [Lir.eval_eq, hinit₂]
            obtain ⟨r₁, hr₁nt, hreach₁⟩ := backward_run hr (Lir.fuelFor inl k) k s₁ s₂ _ hrel hrun₂ hto hres'
            have hto₁ : Sem.Reaches (Lir.semStep raw) s₁ (k + 12 * Lir.fuelFor inl k) .timeout :=
              hk ▸ hruns₁ (k + 12 * Lir.fuelFor inl k)
            exact absurd (hreach₁.det hto₁) hr₁nt }

theorem inlineProgram_sim_clock {l : Layout} {raw : Lir.Program} (hr : StaticFreeRuntime l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word)
    {f : Nat → Nat} (hf : ∀ k, k + 12 * Lir.fuelFor (inlineProgram l raw) k ≤ f k) :
    Sem.Sim Eq f
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineProgram l raw) k args mem ctx) :=
  let hsim := inlineProgram_sim hr args mem ctx
  { forward := hsim.forward
    timeout := fun k hk => by
      apply hsim.timeout k
      by_cases h0 : Lir.eval raw (k + 12 * Lir.fuelFor (inlineProgram l raw) k) args mem ctx = .timeout
      · exact h0
      · have heq := Lir.eval_mono raw args mem ctx (hf k) h0
        dsimp only at heq; rw [hk] at heq; exact absurd heq.symm h0 }

/-! ## Dead static-free runtime pruning (`pruneDeadStaticFree`) -/

theorem pruneDeadStaticFree_main (l : Layout) (p : Lir.Program) :
    (pruneDeadStaticFree l p).main = p.main := rfl

theorem pruneDeadStaticFree_funcs_size (l : Layout) (p : Lir.Program) :
    (pruneDeadStaticFree l p).funcs.size = p.funcs.size := by
  simp [pruneDeadStaticFree]

theorem pruneDeadStaticFree_get_not_prunable {l : Layout} {p : Lir.Program} {f : Nat}
    (h : isPrunableStaticFree l f = false) :
    (pruneDeadStaticFree l p).funcs[f]? = p.funcs[f]? := by
  simp only [pruneDeadStaticFree, Array.getElem?_mapIdx]
  cases p.funcs[f]? with
  | none => simp
  | some F => simp [h]

theorem pruneDeadStaticFree_get_used {l : Layout} {p : Lir.Program} {f : Nat}
    (h : (calledStaticFree l p).contains f = true) :
    (pruneDeadStaticFree l p).funcs[f]? = p.funcs[f]? := by
  simp only [pruneDeadStaticFree, Array.getElem?_mapIdx]
  cases p.funcs[f]? with
  | none => simp
  | some F => simp [h]

private theorem natSet_contains_insert_self (s : Src.NatSet) (k : Nat) :
    (s.insert k).contains k = true := by
  simp [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_self]

private theorem natSet_contains_insert_mono {s : Src.NatSet} {k g : Nat}
    (h : s.contains g = true) : (s.insert k).contains g = true := by
  by_cases hgk : g = k
  · subst hgk; exact natSet_contains_insert_self s g
  · simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert_ne _ _ hgk]; exact h

private theorem stmtCallee_mono {s : Lir.Stmt} {acc : Src.NatSet} {g : Nat}
    (h : acc.contains g = true) : (Prune.stmtCallee s acc).contains g = true := by
  cases s with | call _ _ _ => exact natSet_contains_insert_mono h | _ => exact h

private theorem termCallee_mono {t : Lir.Term} {acc : Src.NatSet} {g : Nat}
    (h : acc.contains g = true) : (Prune.termCallee t acc).contains g = true := by
  cases t with | tail _ _ => exact natSet_contains_insert_mono h | _ => exact h

private theorem foldl_stmtCallee_mono :
    ∀ (ss : List Lir.Stmt) (acc : Src.NatSet) {g : Nat},
      acc.contains g = true → (ss.foldl (fun m s => Prune.stmtCallee s m) acc).contains g = true
  | [], _, _, h => h
  | s :: ss, acc, _, h => foldl_stmtCallee_mono ss (Prune.stmtCallee s acc) (stmtCallee_mono h)

private theorem blockCallees_mono {b : Lir.Block} {acc : Src.NatSet} {g : Nat}
    (h : acc.contains g = true) : (Prune.blockCallees b acc).contains g = true :=
  termCallee_mono (foldl_stmtCallee_mono b.body.toList acc h)

private theorem foldl_blockCallees_mono :
    ∀ (bs : List Lir.Block) (acc : Src.NatSet) {g : Nat},
      acc.contains g = true → (bs.foldl (fun m b => Prune.blockCallees b m) acc).contains g = true
  | [], _, _, h => h
  | b :: bs, acc, _, h => foldl_blockCallees_mono bs (Prune.blockCallees b acc) (blockCallees_mono h)

private theorem funcCallees_mono {F : Lir.Func} {acc : Src.NatSet} {g : Nat}
    (h : acc.contains g = true) : (Prune.funcCallees F acc).contains g = true :=
  foldl_blockCallees_mono F.blocks.toList acc h

private theorem calledByIndices_mono {p : Lir.Program} :
    ∀ (fs : List Nat) (acc : Src.NatSet) {g : Nat},
      acc.contains g = true → (Prune.calledByIndices fs p acc).contains g = true
  | [], _, _, h => h
  | fi :: fs, acc, _, h => by
    unfold Prune.calledByIndices at *
    simp only [List.foldl_cons]
    cases p.funcs[fi]? with
    | none => exact calledByIndices_mono fs acc h
    | some F => exact calledByIndices_mono fs (Prune.funcCallees F acc) (funcCallees_mono h)

private theorem foldl_stmtCallee_mem :
    ∀ (ss : List Lir.Stmt) (acc : Src.NatSet) {rs : List Lir.VReg} {g : Nat} {as : List Lir.Arg},
      Lir.Stmt.call rs g as ∈ ss →
      (ss.foldl (fun m s => Prune.stmtCallee s m) acc).contains g = true
  | [], _, _, _, _, h => nomatch h
  | s :: ss, acc, rs, g, as, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact foldl_stmtCallee_mono ss (Prune.stmtCallee (.call rs g as) acc) (natSet_contains_insert_self acc g)
    · exact foldl_stmtCallee_mem ss (Prune.stmtCallee s acc) hmem

private theorem foldl_blockCallees_mem_call :
    ∀ (bs : List Lir.Block) (acc : Src.NatSet) {b : Lir.Block} {rs : List Lir.VReg} {g : Nat} {as : List Lir.Arg},
      b ∈ bs → Lir.Stmt.call rs g as ∈ b.body.toList →
      (bs.foldl (fun m blk => Prune.blockCallees blk m) acc).contains g = true
  | [], _, _, _, _, _, hb, _ => nomatch hb
  | blk :: bs, acc, b, rs, g, as, hb, hcall => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact foldl_blockCallees_mono bs (Prune.blockCallees b acc)
        (termCallee_mono (foldl_stmtCallee_mem b.body.toList acc hcall))
    · exact foldl_blockCallees_mem_call bs (Prune.blockCallees blk acc) hmem hcall

private theorem foldl_blockCallees_mem_tail :
    ∀ (bs : List Lir.Block) (acc : Src.NatSet) {b : Lir.Block} {g : Nat} {as : List Lir.Arg},
      b ∈ bs → b.term = .tail g as →
      (bs.foldl (fun m blk => Prune.blockCallees blk m) acc).contains g = true
  | [], _, _, _, _, hb, _ => nomatch hb
  | blk :: bs, acc, b, g, as, hb, htail => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact foldl_blockCallees_mono bs (Prune.blockCallees b acc) (by
        simp only [Prune.blockCallees, htail, Prune.termCallee]; exact natSet_contains_insert_self _ g)
    · exact foldl_blockCallees_mem_tail bs (Prune.blockCallees blk acc) hmem htail

private theorem calledByIndices_mem (p : Lir.Program) :
    ∀ (fs : List Nat) (acc : Src.NatSet) {fi : Nat} {F : Lir.Func} {g : Nat},
      fi ∈ fs → p.funcs[fi]? = some F → (∀ m, (Prune.funcCallees F m).contains g = true) →
      (Prune.calledByIndices fs p acc).contains g = true
  | [], _, _, _, _, hfi, _, _ => nomatch hfi
  | idx :: fs, acc, fi, F, g, hfi, hget, hcal => by
    unfold Prune.calledByIndices at *
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hfi with rfl | hmem
    · rw [hget]; exact calledByIndices_mono fs (Prune.funcCallees F acc) (hcal acc)
    · cases p.funcs[idx]? with
      | none => exact calledByIndices_mem p fs acc hmem hget hcal
      | some fn => exact calledByIndices_mem p fs (Prune.funcCallees fn acc) hmem hget hcal

private theorem calledByIndices_push (p : Lir.Program) (fn : Lir.Func) :
    ∀ (fs : List Nat) (acc : Src.NatSet),
      (∀ fi ∈ fs, fi < p.funcs.size) →
      Prune.calledByIndices fs { p with funcs := p.funcs.push fn } acc = Prune.calledByIndices fs p acc
  | [], _, _ => rfl
  | fi :: fs, acc, hlt => by
    have hfi : fi < p.funcs.size := hlt fi (List.mem_cons_self ..)
    have hrest : ∀ i ∈ fs, i < p.funcs.size := fun i hi => hlt i (List.mem_cons_of_mem fi hi)
    unfold Prune.calledByIndices at *
    simp only [List.foldl_cons, Array.getElem?_push_lt hfi, Array.getElem?_eq_getElem hfi]
    exact calledByIndices_push p fn fs _ hrest

theorem calledStaticFree_push {l : Layout} {p : Lir.Program} {fn : Lir.Func}
    (hsize : l.staticFreeBase + 3 + l.ctors.length ≤ p.funcs.size) :
    calledStaticFree l { p with funcs := p.funcs.push fn } = calledStaticFree l p := by
  have hsrc : ∀ fi ∈ List.range l.sourceCount, fi < p.funcs.size := fun fi hfi => by
    have := List.mem_range.mp hfi
    simp only [Layout.staticFreeBase, Layout.init, Layout.incProc] at hsize; omega
  have hres : ∀ fi ∈ ((List.range l.ctors.length).map (fun j => l.resetDWrapper j)).filter
      (fun fi => (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains fi),
      fi < p.funcs.size := fun fi hfi => by
    rcases List.mem_map.mp (List.mem_filter.mp hfi).1 with ⟨j, hj, rfl⟩
    have := List.mem_range.mp hj
    simp only [Layout.resetDWrapper] at *; omega
  have hwrap : ∀ fi ∈ [l.freeDeepWrapper], fi < p.funcs.size := fun fi hfi => by
    simp only [List.mem_singleton] at hfi; subst hfi
    simp only [Layout.freeDeepWrapper]; omega
  unfold calledStaticFree
  dsimp only
  rw [calledByIndices_push p fn _ .leaf hsrc, calledByIndices_push p fn _ _ hres]
  split
  · exact calledByIndices_push p fn _ _ hwrap
  · rfl

theorem pruneDeadStaticFree_push {l : Layout} {p : Lir.Program} {fn : Lir.Func}
    (hsize : l.staticFreeBase + 3 + l.ctors.length ≤ p.funcs.size) :
    pruneDeadStaticFree l { p with funcs := p.funcs.push fn } =
      { pruneDeadStaticFree l p with funcs := (pruneDeadStaticFree l p).funcs.push fn } := by
  have hnp : isPrunableStaticFree l p.funcs.size = false := by
    simp [isPrunableStaticFree]; omega
  simp only [pruneDeadStaticFree, calledStaticFree_push hsize, Array.mapIdx_push, hnp,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ### Exact step and `Lir.eval` preservation for `pruneDeadStaticFree` -/

def NoStaticFreeCallsInFunc (l : Layout) (F : Lir.Func) : Prop :=
  ∀ b ∈ F.blocks.toList,
    (∀ rs g as, Lir.Stmt.call rs g as ∈ b.body.toList → isPrunableStaticFree l g = false) ∧
    (∀ g as, b.term = .tail g as → isPrunableStaticFree l g = false)

theorem noStaticFreeCalls_of_funcHasNoCalls {l : Layout} {F : Lir.Func}
    (h : Prune.funcHasNoCalls F = true) : NoStaticFreeCallsInFunc l F := by
  intro b hb
  have hblk := List.all_eq_true.mp h b hb
  simp only [Bool.and_eq_true] at hblk
  constructor
  · intro rs g as hcall
    have hs := List.all_eq_true.mp hblk.1 (.call rs g as) hcall
    simp [Prune.stmtNotCall] at hs
  · intro g as htail
    rw [htail] at hblk; simp [Prune.termNotTail] at hblk

def NoStaticFreeCalls (l : Layout) (p : Lir.Program) : Prop :=
  ∀ fi F, l.sourceCount ≤ fi →
    fi ≠ l.freeDeepWrapper →
    ¬ (l.resetDWrapper 0 ≤ fi ∧ fi < l.resetDWrapper l.ctors.length) →
    p.funcs[fi]? = some F → NoStaticFreeCallsInFunc l F

def StaticFreeWrappersOnlyCallFreeDeep (l : Layout) (p : Lir.Program) : Prop :=
  ∀ fi F,
    (fi = l.freeDeepWrapper ∨ (l.resetDWrapper 0 ≤ fi ∧ fi < l.resetDWrapper l.ctors.length)) →
    p.funcs[fi]? = some F →
    ∀ b ∈ F.blocks.toList,
      (∀ rs g as, Lir.Stmt.call rs g as ∈ b.body.toList → g = l.freeDeepProc) ∧
      (∀ g as, b.term = .tail g as → g = l.freeDeepProc)

def LiveStaticFreeFn (l : Layout) (p : Lir.Program) (fi : Nat) : Prop :=
  (isPrunableStaticFree l fi = false ∨ (calledStaticFree l p).contains fi = true) ∧
  ((fi = l.freeDeepWrapper ∨ (l.resetDWrapper 0 ≤ fi ∧ fi < l.resetDWrapper l.ctors.length)) →
    (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains fi = true)

theorem liveStaticFreeFn_of_not_prunable {l : Layout} {p : Lir.Program} {fi : Nat}
    (h : isPrunableStaticFree l fi = false) : LiveStaticFreeFn l p fi := by
  refine ⟨.inl h, fun hwrap => ?_⟩
  simp only [isPrunableStaticFree, decide_eq_false_iff_not] at h
  rcases hwrap with rfl | ⟨h1, h2⟩
  · exact False.elim (h ⟨by simp [Layout.freeDeepWrapper], by simp [Layout.freeDeepWrapper]; omega⟩)
  · exact False.elim (h ⟨by simp [Layout.resetDWrapper] at h1 ⊢; omega, by simp [Layout.resetDWrapper] at h2 ⊢; omega⟩)

theorem liveStaticFreeFn_get {l : Layout} {p : Lir.Program} {fi : Nat}
    (h : LiveStaticFreeFn l p fi) :
    (pruneDeadStaticFree l p).funcs[fi]? = p.funcs[fi]? := by
  rcases h.1 with hnp | hused
  · exact pruneDeadStaticFree_get_not_prunable hnp
  · exact pruneDeadStaticFree_get_used hused

private def GoodStaticFreeState (l : Layout) (p : Lir.Program) (s : Lir.State) : Prop :=
  ∀ fr ∈ s.stack, LiveStaticFreeFn l p fr.fn

private theorem calledStaticFree_mono_s1 {l : Layout} {p : Lir.Program} {g : Nat}
    (h : (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains g = true) :
    (calledStaticFree l p).contains g = true := by
  unfold calledStaticFree
  dsimp only
  have hs2 : (Prune.calledByIndices
      (((List.range l.ctors.length).map (fun j => l.resetDWrapper j)).filter
        (fun fi => (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains fi))
      p (Prune.calledByIndices (List.range l.sourceCount) p .leaf)).contains g = true :=
    calledByIndices_mono _ _ h
  split
  · exact calledByIndices_mono _ _ hs2
  · exact hs2

private theorem liveStaticFreeFn_callee {l : Layout} {p : Lir.Program}
    (hno : NoStaticFreeCalls l p) (hw : StaticFreeWrappersOnlyCallFreeDeep l p)
    {fi g : Nat} {F : Lir.Func}
    (hlive : LiveStaticFreeFn l p fi) (hF : p.funcs[fi]? = some F)
    (hcal : ∀ m, (Prune.funcCallees F m).contains g = true)
    (hnotPrun : NoStaticFreeCallsInFunc l F → isPrunableStaticFree l g = false)
    (honlyFd : (∀ b ∈ F.blocks.toList,
      (∀ rs g' as, Lir.Stmt.call rs g' as ∈ b.body.toList → g' = l.freeDeepProc) ∧
      (∀ g' as, b.term = .tail g' as → g' = l.freeDeepProc)) → g = l.freeDeepProc) :
    LiveStaticFreeFn l p g := by
  by_cases hsrc : fi < l.sourceCount
  · have hs1 : (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains g = true :=
      calledByIndices_mem p (List.range l.sourceCount) .leaf (List.mem_range.mpr hsrc) hF hcal
    exact ⟨.inr (calledStaticFree_mono_s1 hs1), fun _ => hs1⟩
  · by_cases hwrap : fi = l.freeDeepWrapper
    · have hs1 := hlive.2 (.inl hwrap)
      have hgeq : g = l.freeDeepProc := honlyFd (hw fi F (.inl hwrap) hF)
      have hs2 : (Prune.calledByIndices
          (((List.range l.ctors.length).map (fun j => l.resetDWrapper j)).filter
            (fun fi => (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains fi))
          p (Prune.calledByIndices (List.range l.sourceCount) p .leaf)).contains l.freeDeepWrapper = true :=
        calledByIndices_mono _ _ (hwrap ▸ hs1)
      have hused : (calledStaticFree l p).contains g = true := by
        unfold calledStaticFree
        simp only [hs2, ↓reduceIte]
        exact calledByIndices_mem p [l.freeDeepWrapper] _ (List.mem_singleton.mpr rfl) (hwrap ▸ hF) hcal
      refine ⟨.inr hused, fun hgw => ?_⟩
      rw [hgeq] at hgw
      rcases hgw with h1 | ⟨h1, _⟩
      · simp [Layout.freeDeepProc, Layout.freeDeepWrapper] at h1
      · simp [Layout.freeDeepProc, Layout.resetDWrapper] at h1; omega
    · by_cases hres : l.resetDWrapper 0 ≤ fi ∧ fi < l.resetDWrapper l.ctors.length
      · have hs1 := hlive.2 (.inr hres)
        have hgeq : g = l.freeDeepProc := honlyFd (hw fi F (.inr hres) hF)
        have hmemRes : fi ∈ ((List.range l.ctors.length).map (fun j => l.resetDWrapper j)).filter
            (fun idx => (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains idx) := by
          rw [List.mem_filter]
          refine ⟨?_, hs1⟩
          rw [List.mem_map]
          refine ⟨fi - l.resetDWrapper 0, List.mem_range.mpr ?_, ?_⟩ <;>
            simp [Layout.resetDWrapper] at hres ⊢ <;> omega
        have hs2 : (Prune.calledByIndices
            (((List.range l.ctors.length).map (fun j => l.resetDWrapper j)).filter
              (fun idx => (Prune.calledByIndices (List.range l.sourceCount) p .leaf).contains idx))
            p (Prune.calledByIndices (List.range l.sourceCount) p .leaf)).contains g = true :=
          calledByIndices_mem p _ _ hmemRes hF hcal
        have hused : (calledStaticFree l p).contains g = true := by
          unfold calledStaticFree
          dsimp only
          split
          · exact calledByIndices_mono _ _ hs2
          · exact hs2
        refine ⟨.inr hused, fun hgw => ?_⟩
        rw [hgeq] at hgw
        rcases hgw with h1 | ⟨h1, _⟩
        · simp [Layout.freeDeepProc, Layout.freeDeepWrapper] at h1
        · simp [Layout.freeDeepProc, Layout.resetDWrapper] at h1; omega
      · exact liveStaticFreeFn_of_not_prunable (hnotPrun (hno fi F (Nat.not_lt.mp hsrc) hwrap hres hF))

private theorem enter_eq_of_get_eq {p q : Lir.Program} {g : Lir.FunId} {vals : List Lir.Word}
    (h : p.funcs[g]? = q.funcs[g]?) : Lir.enter p g vals = Lir.enter q g vals := by
  simp [Lir.enter, h]

private theorem enter_fn {p : Lir.Program} {g : Lir.FunId} {vals : List Lir.Word} {fr : Lir.Frame}
    (h : Lir.enter p g vals = some fr) : fr.fn = g := by
  unfold Lir.enter at h
  cases hF : p.funcs[g]? with
  | none => simp [hF] at h
  | some F =>
    simp only [hF] at h
    cases hbp : Lir.bindParams {} F.params vals with
    | none => simp [hbp] at h
    | some ρ => simp only [hbp, bind, Option.bind, Option.some.injEq] at h; cases h; rfl

private theorem takeEdge_goodSF {l : Layout} {p : Lir.Program} {f : Lir.Func}
    {s : Lir.State} {fr : Lir.Frame} {rest : List Lir.Frame} {ρ : Lir.Env} {e : Lir.Edge}
    (hgood : GoodStaticFreeState l p { s with stack := fr :: rest })
    {s' : Lir.State} {chg : Bool}
    (ht : Lir.takeEdge f s fr rest ρ e = .next s' chg) :
    GoodStaticFreeState l p s' := by
  unfold Lir.takeEdge at ht
  cases he : Lir.evalArgs ρ e.args with
  | none => simp [he] at ht
  | some vals =>
    cases hb : f.blocks[e.target]? with
    | none => simp [he, hb] at ht
    | some target =>
      cases hp : Lir.bindParams ρ target.params vals with
      | none => simp [he, hb, hp] at ht
      | some ρ' =>
        simp only [he, hb, hp, Lir.Step.next.injEq] at ht
        obtain ⟨rfl, _⟩ := ht
        intro fr' hmem
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hgood fr (List.mem_cons_self ..)
        · exact hgood fr' (List.mem_cons_of_mem fr hrest)

theorem pruneDeadStaticFree_step {l : Layout} {p : Lir.Program}
    (hno : NoStaticFreeCalls l p) (hw : StaticFreeWrappersOnlyCallFreeDeep l p) {s : Lir.State}
    (hgood : GoodStaticFreeState l p s) :
    Lir.step (pruneDeadStaticFree l p) s = Lir.step p s ∧
    (∀ s' chg, Lir.step p s = .next s' chg → GoodStaticFreeState l p s') := by
  let pruned := pruneDeadStaticFree l p
  change Lir.step pruned s = Lir.step p s ∧
    (∀ s' chg, Lir.step p s = .next s' chg → GoodStaticFreeState l p s')
  cases hstack : s.stack with
  | nil => exact ⟨by simp [Lir.step, hstack], fun _ _ h => by simp [Lir.step, hstack] at h⟩
  | cons fr rest =>
    have hfrLive : LiveStaticFreeFn l p fr.fn := hgood fr (by rw [hstack]; exact List.mem_cons_self ..)
    have hfr : pruned.funcs[fr.fn]? = p.funcs[fr.fn]? := liveStaticFreeFn_get hfrLive
    have hgood' : GoodStaticFreeState l p { s with stack := fr :: rest } :=
      fun x hx => hgood x (by rw [hstack]; exact hx)
    cases hF : p.funcs[fr.fn]? with
    | none => exact ⟨by simp [Lir.step, hstack, hfr, hF], fun _ _ h => by simp [Lir.step, hstack, hF] at h⟩
    | some F =>
      cases hb : F.blocks[fr.label]? with
      | none => exact ⟨by simp [Lir.step, hstack, hfr, hF, hb], fun _ _ h => by simp [Lir.step, hstack, hF, hb] at h⟩
      | some b =>
        have hbMem : b ∈ F.blocks.toList := by rw [← Array.getElem?_toList] at hb; exact List.mem_of_getElem? hb
        by_cases hpos : fr.pos < b.body.size
        · have hsMem : b.body[fr.pos] ∈ b.body.toList := Array.getElem_mem_toList hpos
          cases hstmt : b.body[fr.pos] with
          | call rs g as =>
            have hgLive : LiveStaticFreeFn l p g :=
              liveStaticFreeFn_callee hno hw hfrLive hF
                (fun m => foldl_blockCallees_mem_call F.blocks.toList m hbMem (hstmt ▸ hsMem))
                (fun h => (h b hbMem).1 rs g as (hstmt ▸ hsMem))
                (fun h => (h b hbMem).1 rs g as (hstmt ▸ hsMem))
            have hgEq : pruned.funcs[g]? = p.funcs[g]? := liveStaticFreeFn_get hgLive
            have hbind : (Lir.evalArgs fr.env as >>= Lir.enter pruned g) =
                (Lir.evalArgs fr.env as >>= Lir.enter p g) := by
              cases Lir.evalArgs fr.env as with | none => rfl | some vals => exact enter_eq_of_get_eq hgEq
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hstmt, hbind]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hstmt] at hstep
              cases hev : Lir.evalArgs fr.env as with
              | none => simp [hev] at hstep
              | some vals =>
                simp only [hev, bind, Option.bind] at hstep
                cases hent : Lir.enter p g vals with
                | none => simp [hent] at hstep
                | some callee =>
                  simp only [hent, Lir.Step.next.injEq] at hstep
                  obtain ⟨rfl, _⟩ := hstep
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx1
                  · rw [enter_fn hent]; exact hgLive
                  · rcases List.mem_cons.mp hx1 with rfl | hx2
                    · exact hfrLive
                    · exact hgood' x (List.mem_cons_of_mem fr hx2)
          | assign x r | limb x _ _ | store x _ _ =>
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hstmt]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hstmt] at hstep
              cases hex : b.body[fr.pos].exec fr.env s.mem s.ctx with
              | none => rw [hstmt] at hex; simp [hex] at hstep
              | some pm =>
                rw [hstmt] at hex; simp only [hex, Lir.Step.next.injEq] at hstep
                obtain ⟨rfl, _⟩ := hstep
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hrest
                · exact hfrLive
                · exact hgood' y (List.mem_cons_of_mem fr hrest)
        · cases hterm : b.term with
          | jump e =>
            exact ⟨by simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm],
              fun _ _ hstep => by
                simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
                exact takeEdge_goodSF hgood' hstep⟩
          | br c w a b' t e =>
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
              cases ha : a.eval fr.env with
              | none => simp [ha] at hstep
              | some va =>
                cases hb' : b'.eval fr.env with
                | none => simp [ha, hb'] at hstep
                | some vb => simp only [ha, hb'] at hstep; exact takeEdge_goodSF hgood' hstep
          | brOvf o x a b' ok ovf =>
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
              cases ha : a.eval fr.env with
              | none => simp [ha] at hstep
              | some va =>
                cases hb' : b'.eval fr.env with
                | none => simp [ha, hb'] at hstep
                | some vb => simp only [ha, hb'] at hstep; exact takeEdge_goodSF hgood' hstep
          | ret as =>
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
              cases hev : Lir.evalArgs fr.env as with
              | none => simp [hev] at hstep
              | some vals =>
                simp only [hev] at hstep
                cases rest with
                | nil => cases hstep
                | cons caller rest' =>
                  cases hbp : Lir.bindParams caller.env caller.dsts vals with
                  | none => simp [hbp] at hstep
                  | some ρ =>
                    simp only [hbp, Lir.Step.next.injEq] at hstep
                    obtain ⟨rfl, _⟩ := hstep
                    intro y hy
                    rcases List.mem_cons.mp hy with rfl | hrest
                    · exact hgood' caller (List.mem_cons_of_mem fr (List.mem_cons_self ..))
                    · exact hgood' y (List.mem_cons_of_mem fr (List.mem_cons_of_mem caller hrest))
          | tail g as =>
            have hgLive : LiveStaticFreeFn l p g :=
              liveStaticFreeFn_callee hno hw hfrLive hF
                (fun m => foldl_blockCallees_mem_tail F.blocks.toList m hbMem hterm)
                (fun h => (h b hbMem).2 g as hterm)
                (fun h => (h b hbMem).2 g as hterm)
            have hgEq : pruned.funcs[g]? = p.funcs[g]? := liveStaticFreeFn_get hgLive
            have hbind : (Lir.evalArgs fr.env as >>= Lir.enter pruned g) =
                (Lir.evalArgs fr.env as >>= Lir.enter p g) := by
              cases Lir.evalArgs fr.env as with | none => rfl | some vals => exact enter_eq_of_get_eq hgEq
            constructor
            · simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm, hbind]
            · intro s' chg hstep
              simp only [Lir.step, hstack, hF, hb, hpos, ↓reduceDIte, hterm] at hstep
              cases hev : Lir.evalArgs fr.env as with
              | none => simp [hev] at hstep
              | some vals =>
                simp only [hev, bind, Option.bind] at hstep
                cases hent : Lir.enter p g vals with
                | none => simp [hent] at hstep
                | some callee =>
                  simp only [hent, Lir.Step.next.injEq] at hstep
                  obtain ⟨rfl, _⟩ := hstep
                  intro y hy
                  rcases List.mem_cons.mp hy with rfl | hrest
                  · rw [enter_fn hent]; exact hgLive
                  · exact hgood' y (List.mem_cons_of_mem fr hrest)
          | fail _ | trap =>
            exact ⟨by simp only [Lir.step, hstack, hfr, hF, hb, hpos, ↓reduceDIte, hterm],
              fun _ _ hstep => by simp [Lir.step, hstack, hF, hb, hpos, hterm] at hstep⟩

theorem pruneDeadStaticFree_reaches {l : Layout} {p : Lir.Program}
    (hno : NoStaticFreeCalls l p) (hw : StaticFreeWrappersOnlyCallFreeDeep l p)
    {s : Lir.State} {k : Nat} {r : Lir.Outcome}
    (hreach : Sem.Reaches (Lir.semStep p) s k r) (hgood : GoodStaticFreeState l p s) :
    Sem.Reaches (Lir.semStep (pruneDeadStaticFree l p)) s k r := by
  induction hreach with
  | @final s0 _ _ hf =>
    obtain ⟨hstepEq, _⟩ := pruneDeadStaticFree_step hno hw hgood
    exact .final (by simp [Lir.semStep, hstepEq]; exact hf)
  | @free s0 _ _ _ hs _ ih =>
    obtain ⟨hstepEq, hnext⟩ := pruneDeadStaticFree_step hno hw hgood
    have hsem : Lir.semStep (pruneDeadStaticFree l p) s0 = Lir.semStep p s0 := by simp [Lir.semStep, hstepEq]
    exact .free (hsem.trans hs) (ih (hnext _ false (Lir.semStep_next.mp hs)))
  | @charge s0 _ _ _ hs _ ih =>
    obtain ⟨hstepEq, hnext⟩ := pruneDeadStaticFree_step hno hw hgood
    have hsem : Lir.semStep (pruneDeadStaticFree l p) s0 = Lir.semStep p s0 := by simp [Lir.semStep, hstepEq]
    exact .charge (hsem.trans hs) (ih (hnext _ true (Lir.semStep_next.mp hs)))
  | @timeout s0 _ hs =>
    obtain ⟨hstepEq, _⟩ := pruneDeadStaticFree_step hno hw hgood
    have hsem : Lir.semStep (pruneDeadStaticFree l p) s0 = Lir.semStep p s0 := by simp [Lir.semStep, hstepEq]
    exact .timeout (hsem.trans hs)

theorem pruneDeadStaticFree_eval_eq {l : Layout} {p : Lir.Program}
    (hno : NoStaticFreeCalls l p) (hw : StaticFreeWrappersOnlyCallFreeDeep l p)
    (hmain : LiveStaticFreeFn l p p.main)
    (k : Nat) (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Lir.eval (pruneDeadStaticFree l p) k args mem ctx = Lir.eval p k args mem ctx := by
  let pruned := pruneDeadStaticFree l p
  change Lir.eval pruned k args mem ctx = Lir.eval p k args mem ctx
  have hmainGet : pruned.funcs[p.main]? = p.funcs[p.main]? := liveStaticFreeFn_get hmain
  cases hent : Lir.enter p p.main args with
  | none =>
    have hent' : Lir.enter pruned pruned.main args = none := by
      rw [pruneDeadStaticFree_main, enter_eq_of_get_eq hmainGet, hent]
    simp [Lir.eval, Lir.State.initial, hent, hent']
  | some fr =>
    have hent' : Lir.enter pruned pruned.main args = some fr := by
      rw [pruneDeadStaticFree_main, enter_eq_of_get_eq hmainGet, hent]
    let s : Lir.State := { mem, ctx, stack := [fr] }
    have hinit : Lir.State.initial p args mem ctx = some s := by simp [Lir.State.initial, hent, s]
    have hinit' : Lir.State.initial pruned args mem ctx = some s := by simp [Lir.State.initial, hent', s]
    have hgood : GoodStaticFreeState l p s := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hnil
      · rw [enter_fn hent]; exact hmain
      · cases hnil
    exact (Lir.runs_eval hinit').eq (pruneDeadStaticFree_reaches hno hw (Lir.runs_eval hinit k) hgood)

/-! ### Combined disjoint size bound across `pruneDeadRuntime` and `pruneDeadStaticFree` -/

def StaticFreeSizeBound (l : Layout) (p : Lir.Program) : Prop :=
  ∀ fi F, isPrunableStaticFree l fi = true → p.funcs[fi]? = some F → F.size ≤ 1280

private theorem pruneStub_size (F : Lir.Func) : (Prune.pruneStub F).size = 1 := by
  simp [Prune.pruneStub, Lir.Func.size, Lir.Block.size]

private theorem list_sum_le_mul_of_pointwise (c : Nat) :
    ∀ (xs ys : List Nat), xs.length = ys.length →
      (∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ c * ys[i]) →
      xs.sum ≤ c * ys.sum
  | [], [], _, _ => by simp
  | x :: xs, y :: ys, hlen, hpt => by
    have h0 : x ≤ c * y := hpt 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hrest : xs.sum ≤ c * ys.sum :=
      list_sum_le_mul_of_pointwise c xs ys (Nat.succ.inj hlen) fun i hx hy =>
        hpt (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
    simp only [List.sum_cons, Nat.mul_add]; omega

theorem pruneDeadBoth_size_bound {l : Layout} {p : Lir.Program}
    (hb1 : Prune.DeadRuntimeSizeBound l p)
    (hb2 : StaticFreeSizeBound l p) :
    p.size ≤ 1280 * (pruneDeadStaticFree l (Prune.pruneDeadRuntime l p)).size := by
  let p1 := Prune.pruneDeadRuntime l p
  let p2 := pruneDeadStaticFree l p1
  change p.size ≤ 1280 * p2.size
  rw [Inline.program_size_eq_sum, Inline.program_size_eq_sum]
  apply list_sum_le_mul_of_pointwise 1280
  · simp [p2, p1, pruneDeadStaticFree, Prune.pruneDeadRuntime]
  · intro i hx hy
    have hi : i < p.funcs.size := by simpa using hx
    have hi1 : i < p1.funcs.size := by simpa [p1, Prune.pruneDeadRuntime] using hi
    have hi2 : i < p2.funcs.size := by simpa [p2, pruneDeadStaticFree] using hi1
    simp only [List.getElem_map, Array.getElem_toList]
    by_cases hsf : isPrunableStaticFree l i = true
    · -- Disjoint from isPrunableDeadRuntime!
      have hnd : Prune.isPrunableDeadRuntime l i = false := by
        simp only [isPrunableStaticFree, decide_eq_true_eq] at hsf
        apply Prune.isPrunableDeadRuntime_of_gt_isUnique
        simp only [Layout.staticFreeBase, Layout.isUniqueProc] at hsf ⊢; omega
      have hle : p.funcs[i].size ≤ 1280 := hb2 i p.funcs[i] hsf (Array.getElem?_eq_getElem hi)
      have hp1i : p1.funcs[i] = p.funcs[i] := by simp [p1, Prune.pruneDeadRuntime, hnd]
      simp only [p2, pruneDeadStaticFree, Array.getElem_mapIdx]
      split
      · rw [pruneStub_size]; omega
      · rw [hp1i]; omega
    · have hsfF : isPrunableStaticFree l i = false := Bool.eq_false_iff.mpr hsf
      have hp2i : p2.funcs[i] = p1.funcs[i] := by simp [p2, pruneDeadStaticFree, hsfF]
      rw [hp2i]
      simp only [p1, Prune.pruneDeadRuntime, Array.getElem_mapIdx]
      split
      · next hpr =>
        have hpr' : Prune.isPrunableDeadRuntime l i = true := (Bool.and_eq_true _ _).mp hpr |>.1
        have hle : p.funcs[i].size ≤ 256 := hb1 i p.funcs[i] hpr' (Array.getElem?_eq_getElem hi)
        rw [pruneStub_size]; omega
      · omega

theorem fuelFor_le_mul_pruneDeadBoth {l : Layout} {p : Lir.Program}
    (hb1 : Prune.DeadRuntimeSizeBound l p)
    (hb2 : StaticFreeSizeBound l p) (k : Nat) :
    Lir.fuelFor p k ≤ 1280 * Lir.fuelFor (pruneDeadStaticFree l (Prune.pruneDeadRuntime l p)) k := by
  have hsz := pruneDeadBoth_size_bound hb1 hb2
  simp only [Lir.fuelFor]
  have h1 : p.size + 1 ≤ 1280 * ((pruneDeadStaticFree l (Prune.pruneDeadRuntime l p)).size + 1) := by omega
  calc (2 * k + 3) * (p.size + 1)
      ≤ (2 * k + 3) * (1280 * ((pruneDeadStaticFree l (Prune.pruneDeadRuntime l p)).size + 1)) :=
        Nat.mul_le_mul_left _ h1
    _ = 1280 * ((2 * k + 3) * ((pruneDeadStaticFree l (Prune.pruneDeadRuntime l p)).size + 1)) := by
        rw [Nat.mul_left_comm]

end IxCC.Cfg.Rc.StaticFree
