import IxCC.Cfg.Rc.ArrayInline
import IxCC.Cfg.Rc.Proof.Inline
import IxCC.Cfg.Rc.Proof.Array.Activation

/-! # Semantic Preservation of Certified RC Array Inline Fast Paths (`Cfg.Rc.ArrayInline`)

Proves `ArrayInline.inlineProgram_sim`: for any raw certified RC array LIR program whose
runtime wrappers and procedures match `ArrRuntimeFuncs l raw`, `ArrayInline.inlineProgram l raw`
simulates `raw` with exact result equality (`Eq`) and clock map
`fun k => k + 3 * Lir.fuelFor (ArrayInline.inlineProgram l raw) k`.

Covers all 6 inlined fast-path site kinds over arbitrary memory and register environments
(zero heap invariants required):
1. `inc` (`l.incWrapper`) — immediate skip + inline `rc += 1` + cold overflow/static check.
2. `dec` (`l.decWrapper`) — immediate/static skip + inline `rc -= 1` + cold `Gen.decArr`.
3. `arrEmpty` (`arrOpWrapperId l 0`) — evaluates `cap` and returns `1`.
4. `arrSize` (`arrOpWrapperId l 2`) — empty immediate `1` or retagged `load64 [arr + 8]`.
5. `arrGet` (`arrOpWrapperId l 3`) — empty/OOB trap or direct `load64 [arr + idx'*8 + 24]`.
6. `arrSet` (`arrOpWrapperId l 4`) — empty/OOB trap, unique in-place store with immediate-skip
   or cold `Gen.decArr` on overwritten element, and cold COW fallback to `wrapSet` when shared.

Also composes `inlineProgram_sim` with `Cfg.Rc.Proof.Array.Sound` to establish end-to-end
FIR → `ArrayInline.lowerPublic` LIR and x86-64 object soundness (`arr_inlined_entry_eval_sim`,
`arr_inlined_object_call_sound`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.ArrayInline

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative
open IxCC.Cfg.Rc.Inline (cellAddr relabelEdge relabelTerm freshBase AgreeBelow
  stmt_le_maxVReg term_le_maxVReg call_args_lt_freshBase
  argMax argsMax stmtMax termMax edgeMax le_argMax le_argsMax le_stmtMax le_termMax le_edgeMax
  vreg_le_argMax mem_le_argsMax mem_le_maxList
  w32_truncate_lt w32_signedValue_lt_zero w32_eq_maxMinus1 w32_ult_maxMinus1 w32_eq_zero
  addr_cell runClocked_star_inv_lt reaches_of_star_reaches fuelFor_le_split)
open IxCC.Cfg.Rc.Inline.AgreeBelow (edge_lt_of_chain)
open IxCC.Rt.Rc.Array

/-! ## Section 1: Runtime Contract & Program Lookups -/

private theorem step_jump_ok {p : Lir.Program} {mem : X86.Memory} {ctx : Lir.Word} {fr : Lir.Frame}
    {rest : List Lir.Frame} {F : Lir.Func} {B T : Lir.Block} {e : Lir.Edge}
    {vals : List Lir.Word} {ρ' : Lir.Env}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : fr.pos = B.body.size) (ht : B.term = .jump e)
    (ha : Lir.evalArgs fr.env e.args = some vals) (hT : F.blocks[e.target]? = some T)
    (hp : Lir.bindParams fr.env T.params vals = some ρ') :
    Lir.step p { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := { fr with label := e.target, pos := 0, env := ρ' } :: rest }
        (decide (e.target ≤ fr.label)) :=
  (Lir.step_jump hf hb hpos ht).trans (Lir.takeEdge_ok ha hT hp)

private theorem step_stmt_none {p : Lir.Program} {mem : X86.Memory} {ctx : Lir.Word} {fr : Lir.Frame}
    {rest : List Lir.Frame} {F : Lir.Func} {B : Lir.Block} {s : Lir.Stmt}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size) (hs : B.body[fr.pos] = s) (hnc : s.isCall = false)
    (hx : s.exec fr.env mem ctx = none) :
    Lir.step p { mem, ctx, stack := fr :: rest } = .stuck := by
  unfold Lir.step; simp only [hf, hb, hpos, ↓reduceDIte, hs]
  cases s with
  | call => simp [Lir.Stmt.isCall] at hnc
  | assign _ _ => simp [hx]
  | limb _ _ _ => simp [hx]
  | store _ _ _ => simp [hx]

/-- Exact runtime function lookups in the un-inlined certified RC array LIR program. -/
structure ArrRuntimeFuncs (l : Layout) (p : Lir.Program) : Prop where
  incWrap : p.funcs[l.incWrapper]? = some (incrementWrapper l.incProc)
  decWrap : p.funcs[l.decWrapper]? = some (decrementWrapper l.decProc)
  incProc : p.funcs[l.incProc]? = some Rt.Rc.Procs.inc
  decProc : p.funcs[l.decProc]? = some Rt.Rc.Gen.decArr
  wrapEmpty : p.funcs[arrOpWrapperId l 0]? = some wrapEmpty
  wrapSize : p.funcs[arrOpWrapperId l 2]? = some (wrapSize (wrapperFns l))
  wrapGet : p.funcs[arrOpWrapperId l 3]? = some (wrapGet (wrapperFns l))
  wrapSet : p.funcs[arrOpWrapperId l 4]? = some (wrapSet (wrapperFns l))
  wrapPush : p.funcs[arrOpWrapperId l 5]? = some (wrapPush (wrapperFns l))
  opsSize : p.funcs[(wrapperFns l).size]? = some Ops.size
  opsGet : p.funcs[(wrapperFns l).get]? = some (Ops.get .boxed)
  opsSet : p.funcs[(wrapperFns l).set]? = some (Ops.set (opsFns l) .boxed)
  opsPush : p.funcs[(wrapperFns l).push]? = some (Ops.push (opsFns l) .boxed)
  sourceBound : l.sourceCount ≤ p.funcs.size

theorem inlineProgram_get_lt (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : f < l.sourceCount) :
    (inlineProgram l p).funcs[f]? = (p.funcs[f]?).map (inlineFunc l) := by
  simp only [inlineProgram, Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [hf]

theorem inlineProgram_get_ge (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : l.sourceCount ≤ f) :
    (inlineProgram l p).funcs[f]? = p.funcs[f]? := by
  simp only [inlineProgram, Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [Nat.not_lt.mpr hf]

theorem inlineProgram_decProc (l : Layout) (p : Lir.Program) (hr : ArrRuntimeFuncs l p) :
    (inlineProgram l p).funcs[l.decProc]? = some Rt.Rc.Gen.decArr := by
  rw [inlineProgram_get_ge l p (by simp [Layout.decProc, Layout.incProc]; omega)]
  exact hr.decProc

theorem inlineProgram_wrapSet (l : Layout) (p : Lir.Program) (hr : ArrRuntimeFuncs l p) :
    (inlineProgram l p).funcs[arrOpWrapperId l 4]? = some (wrapSet (wrapperFns l)) := by
  rw [inlineProgram_get_ge l p (by simp [arrOpWrapperId, arrBase, Layout.init, Layout.incProc]; omega)]
  exact hr.wrapSet

theorem inlineProgram_wrapPush (l : Layout) (p : Lir.Program) (hr : ArrRuntimeFuncs l p) :
    (inlineProgram l p).funcs[arrOpWrapperId l 5]? = some (wrapPush (wrapperFns l)) := by
  rw [inlineProgram_get_ge l p (by simp [arrOpWrapperId, arrBase, Layout.init, Layout.incProc]; omega)]
  exact hr.wrapPush

/-! ## Section 2: `classify` Inversion Lemmas -/

private theorem classify_eq_some {l : Layout} {s : Lir.Stmt} {site : ArrSite}
    (h : classify l s = some site) :
    match site with
    | .inc dst x => ∃ wLit, s = .call [dst] l.incWrapper [.v x, .imm wLit]
    | .dec dst x => s = .call [dst] l.decWrapper [.v x]
    | .arrEmpty dst cap => s = .call [dst] (arrOpWrapperId l 0) [cap]
    | .arrSize dst arr => s = .call [dst] (arrOpWrapperId l 2) [.v arr]
    | .arrGet dst arr idx => s = .call [dst] (arrOpWrapperId l 3) [.v arr, idx]
    | .arrSet dst arr idx val => s = .call [dst] (arrOpWrapperId l 4) [.v arr, idx, val]
    | .arrPush dst arr val => s = .call [dst] (arrOpWrapperId l 5) [.v arr, val] := by
  unfold classify at h
  cases s with
  | assign _ _ => cases h
  | limb _ _ _ => cases h
  | store _ _ _ => cases h
  | call rs f as =>
    cases rs with
    | nil => cases h
    | cons d rs' =>
      cases rs' with
      | cons _ _ => cases h
      | nil =>
        by_cases h1 : (f == l.incWrapper) = true
        · simp only [h1, ↓reduceIte] at h
          have hf := beq_iff_eq.mp h1
          cases as with
          | nil => cases h
          | cons a1 as1 =>
            cases a1 with
            | imm _ => cases h
            | v x =>
              cases as1 with
              | nil => cases h
              | cons a2 as2 =>
                cases a2 with
                | v _ => cases h
                | imm w =>
                  cases as2 with
                  | cons _ _ => cases h
                  | nil =>
                    cases h; exact ⟨w, by subst hf; rfl⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h2 : (f == l.decWrapper) = true
          · simp only [h2, ↓reduceIte] at h
            have hf := beq_iff_eq.mp h2
            cases as with
            | nil => cases h
            | cons a1 as1 =>
              cases a1 with
              | imm _ => cases h
              | v x =>
                cases as1 with
                | cons _ _ => cases h
                | nil => cases h; subst hf; rfl
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
            by_cases h3 : (f == arrOpWrapperId l 0) = true
            · simp only [h3, ↓reduceIte] at h
              have hf := beq_iff_eq.mp h3
              cases as with
              | nil => cases h
              | cons cap as1 =>
                cases as1 with
                | cons _ _ => cases h
                | nil => cases h; subst hf; rfl
            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h4 : (f == arrOpWrapperId l 2) = true
              · simp only [h4, ↓reduceIte] at h
                have hf := beq_iff_eq.mp h4
                cases as with
                | nil => cases h
                | cons a1 as1 =>
                  cases a1 with
                  | imm _ => cases h
                  | v arr =>
                    cases as1 with
                    | cons _ _ => cases h
                    | nil => cases h; subst hf; rfl
              · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
                by_cases h5 : (f == arrOpWrapperId l 3) = true
                · simp only [h5, ↓reduceIte] at h
                  have hf := beq_iff_eq.mp h5
                  cases as with
                  | nil => cases h
                  | cons a1 as1 =>
                    cases a1 with
                    | imm _ => cases h
                    | v arr =>
                      cases as1 with
                      | nil => cases h
                      | cons idx as2 =>
                        cases as2 with
                        | cons _ _ => cases h
                        | nil => cases h; subst hf; rfl
                · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h6 : (f == arrOpWrapperId l 4) = true
                  · simp only [h6, ↓reduceIte] at h
                    have hf := beq_iff_eq.mp h6
                    cases as with
                    | nil => cases h
                    | cons a1 as1 =>
                      cases a1 with
                      | imm _ => cases h
                      | v arr =>
                        cases as1 with
                        | nil => cases h
                        | cons idx as2 =>
                          cases as2 with
                          | nil => cases h
                          | cons val as3 =>
                            cases as3 with
                            | cons _ _ => cases h
                            | nil => cases h; subst hf; rfl
                  · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h7 : (f == arrOpWrapperId l 5) = true
                    · simp only [h7, ↓reduceIte] at h
                      have hf := beq_iff_eq.mp h7
                      cases as with
                      | nil => cases h
                      | cons a1 as1 =>
                        cases a1 with
                        | imm _ => cases h
                        | v arr =>
                          cases as1 with
                          | nil => cases h
                          | cons val as2 =>
                            cases as2 with
                            | cons _ _ => cases h
                            | nil => cases h; subst hf; rfl
                    · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-! ## Section 3: Layout, `newLabel`, and `ChunkPos` Lemmas -/

theorem stepSingle_props (l : Layout) (cold : Bool) (s : Lir.Stmt)
    (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    let res := stepSingle l cold s cur nextTmp params acc
    res.1.length = stmtExtra l s ∧
    res.2.1 = cur + stmtExtra l s ∧
    res.2.2.1 = nextTmp + stmtTemps l s := by
  unfold stepSingle stmtExtra stmtTemps
  cases hc : classify l s with
  | none => simp
  | some site => cases site <;> simp [siteExtra, siteTemps]

theorem expandStmts_length (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool)
    (stmts : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    (expandStmts l rel term cold stmts cur nextTmp params acc).1.length = 1 + stmtsExtra l stmts := by
  induction stmts generalizing cur nextTmp params acc with
  | nil => simp [expandStmts, stmtsExtra]
  | cons s rest ih =>
    simp only [expandStmts, stmtsExtra]
    have hp := stepSingle_props l cold s cur nextTmp params acc
    dsimp only at hp
    generalize hstep : stepSingle l cold s cur nextTmp params acc = res at hp ⊢
    rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
    rcases hp with ⟨hpreLen, _, _⟩
    have hih := ih cur' nextTmp' params' acc'
    simp only [List.length_append, hih, hpreLen]
    omega

theorem expandBlock_length (l : Layout) (rel : Lir.Label → Lir.Label) (cur nextTmp : Nat) (b : Lir.Block) :
    (expandBlock l rel cur nextTmp b).1.length = 1 + blockExtra l b :=
  expandStmts_length l rel b.term b.cold b.body.toList cur nextTmp b.params []

theorem expandStmts_nextTmp_ge (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool)
    (stmts : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    nextTmp ≤ (expandStmts l rel term cold stmts cur nextTmp params acc).2 := by
  induction stmts generalizing cur nextTmp params acc with
  | nil => simp [expandStmts]
  | cons s rest ih =>
    simp only [expandStmts]
    have hp := stepSingle_props l cold s cur nextTmp params acc
    dsimp only at hp
    generalize hstep : stepSingle l cold s cur nextTmp params acc = res at hp ⊢
    rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
    rcases hp with ⟨_, _, htmp'⟩
    dsimp only at htmp'
    have h1 := ih cur' nextTmp' params' acc'
    dsimp only
    rw [htmp'] at h1 ⊢
    exact Nat.le_trans (Nat.le_add_right nextTmp (stmtTemps l s)) h1

theorem expandBlock_nextTmp_ge (l : Layout) (rel : Lir.Label → Lir.Label) (cur nextTmp : Nat) (b : Lir.Block) :
    nextTmp ≤ (expandBlock l rel cur nextTmp b).2 :=
  expandStmts_nextTmp_ge l rel b.term b.cold b.body.toList cur nextTmp b.params []

theorem expandBlocks_length (l : Layout) (rel : Lir.Label → Lir.Label)
    (bs : List Lir.Block) (cur nextTmp : Nat) :
    (expandBlocks l rel bs cur nextTmp).length = bs.length + (bs.map (blockExtra l)).sum := by
  induction bs generalizing cur nextTmp with
  | nil => simp [expandBlocks]
  | cons b bs ih =>
    simp only [expandBlocks, List.length_append, List.length_cons, List.map_cons, List.sum_cons,
      expandBlock_length, ih]
    omega

private theorem list_sum_take_succ (xs : List Nat) {i x : Nat} (hi : xs[i]? = some x) :
    (xs.take (i + 1)).sum = (xs.take i).sum + x := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero => simp at hi; subst hi; simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [List.take_succ_cons, List.sum_cons, ih hi]
      omega

private theorem list_sum_take_mono (xs : List Nat) {i j : Nat} (h : i ≤ j) :
    (xs.take i).sum ≤ (xs.take j).sum := by
  induction xs generalizing i j with
  | nil => simp
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.take_succ_cons, List.sum_cons]
        have := ih (by omega : i ≤ j)
        omega

theorem newLabel_zero (l : Layout) (F : Lir.Func) : newLabel l F 0 = 0 := by
  simp [newLabel]

theorem newLabel_succ (l : Layout) (F : Lir.Func) {i : Nat} {B : Lir.Block}
    (hi : F.blocks[i]? = some B) :
    newLabel l F (i + 1) = newLabel l F i + 1 + blockExtra l B := by
  unfold newLabel
  have hmap : (F.blocks.toList.map (blockExtra l))[i]? = some (blockExtra l B) := by
    rw [List.getElem?_map, Array.getElem?_toList, hi]; rfl
  rw [list_sum_take_succ _ hmap]
  omega

theorem newLabel_mono (l : Layout) (F : Lir.Func) {i j : Nat} (h : i ≤ j) :
    newLabel l F i ≤ newLabel l F j := by
  unfold newLabel
  have := list_sum_take_mono (F.blocks.toList.map (blockExtra l)) h
  omega

theorem newLabel_end_le_iff (l : Layout) (F : Lir.Func) {b t : Nat} {B : Lir.Block}
    (hb : F.blocks[b]? = some B) :
    decide (newLabel l F t ≤ newLabel l F b + blockExtra l B) = decide (t ≤ b) := by
  by_cases h : t ≤ b
  · have h1 := newLabel_mono l F h
    simp only [decide_eq_true h, decide_eq_true (by omega : newLabel l F t ≤ newLabel l F b + blockExtra l B)]
  · have hgt : b + 1 ≤ t := by omega
    have h1 := newLabel_mono l F hgt
    have h2 := newLabel_succ l F hb
    have hnot : ¬ (newLabel l F t ≤ newLabel l F b + blockExtra l B) := by omega
    simp only [decide_eq_false h, decide_eq_false hnot]

theorem newLabel_oob (l : Layout) (F : Lir.Func) {t : Nat} (ht : F.blocks.size ≤ t) :
    (inlineFunc l F).blocks.size ≤ newLabel l F t := by
  unfold inlineFunc newLabel
  rw [List.size_toArray, expandBlocks_length, Array.length_toList]
  have htake : (F.blocks.toList.map (blockExtra l)).take t = F.blocks.toList.map (blockExtra l) :=
    List.take_of_length_le (by simp [ht])
  rw [htake]
  omega

theorem expandBlocks_at (l : Layout) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp i : Nat) (B : Lir.Block),
      bs[i]? = some B →
      let off := i + ((bs.map (blockExtra l)).take i).sum
      ∃ baseTmp, nextTmp ≤ baseTmp ∧
        ∀ k, k < 1 + blockExtra l B →
          (expandBlocks l rel bs cur nextTmp)[off + k]? =
            (expandBlock l rel (cur + off) baseTmp B).1[k]?
  | [], _, _, _, _, hi => by simp at hi
  | b :: bs, cur, nextTmp, 0, B, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    refine ⟨nextTmp, Nat.le_refl _, fun k hk => ?_⟩
    simp only [List.take_zero, List.sum_nil, Nat.add_zero, Nat.zero_add, expandBlocks]
    rw [List.getElem?_append_left (by rw [expandBlock_length]; exact hk)]
  | b :: bs, cur, nextTmp, i + 1, B, hi => by
    simp only [List.getElem?_cons_succ] at hi
    have hge := expandBlock_nextTmp_ge l rel cur nextTmp b
    obtain ⟨baseTmp, htmp, hget⟩ :=
      expandBlocks_at l rel bs (cur + 1 + blockExtra l b) (expandBlock l rel cur nextTmp b).2 i B hi
    refine ⟨baseTmp, Nat.le_trans hge htmp, fun k hk => ?_⟩
    simp only [expandBlocks, List.map_cons, List.take_succ_cons, List.sum_cons]
    have hlen : (expandBlock l rel cur nextTmp b).1.length = 1 + blockExtra l b :=
      expandBlock_length l rel cur nextTmp b
    have hidx : i + 1 + (blockExtra l b + ((bs.map (blockExtra l)).take i).sum) + k =
        (expandBlock l rel cur nextTmp b).1.length + (i + ((bs.map (blockExtra l)).take i).sum + k) := by
      rw [hlen]; omega
    rw [hidx, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    have hcur : cur + 1 + blockExtra l b + (i + ((bs.map (blockExtra l)).take i).sum) =
        cur + (i + 1 + (blockExtra l b + ((bs.map (blockExtra l)).take i).sum)) := by omega
    rw [← hcur]
    exact hget k hk

/-- First block emitted by `expandStmts`: preserves `params` and starts with `acc.reverse`. -/
theorem expandStmts_head_prefix (l : Layout) (rel : Lir.Label → Lir.Label) (term : Lir.Term) (cold : Bool)
    (stmts : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    ∃ blk tail,
      (expandStmts l rel term cold stmts cur nextTmp params acc).1[0]? = some blk ∧
      blk.params = params ∧
      blk.body.toList = acc.reverse ++ tail := by
  induction stmts generalizing cur nextTmp params acc with
  | nil =>
    exact ⟨{ params, body := acc.reverse.toArray, term := relabelTerm rel term, cold }, [],
      by simp [expandStmts], rfl, by simp⟩
  | cons s rest ih =>
    unfold expandStmts
    cases hc : classify l s with
    | none =>
      simp only [stepSingle, hc]
      obtain ⟨blk, tail, h0, hp, hb⟩ := ih cur nextTmp params (s :: acc)
      refine ⟨blk, s :: tail, h0, hp, ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hb
    | some site =>
      cases site with
      | arrEmpty dst cap =>
        simp only [stepSingle, hc]
        obtain ⟨blk, tail, h0, hp, hb⟩ :=
          ih cur (nextTmp + 1) params (.assign dst (.arg (.imm 1)) :: .assign nextTmp (.arg cap) :: acc)
        refine ⟨blk, .assign nextTmp (.arg cap) :: .assign dst (.arg (.imm 1)) :: tail, h0, hp, ?_⟩
        simpa [List.reverse_cons, List.append_assoc] using hb
      | inc dst x =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [], rfl, rfl, by simp⟩
      | dec dst x =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [], rfl, rfl, by simp⟩
      | arrSize dst arr =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [], rfl, rfl, by simp⟩
      | arrGet dst arr idx =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.bin .shr .w64 idx (.imm 1))], rfl, rfl, by simp [List.reverse_cons]⟩
      | arrSet dst arr idx val =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.bin .shr .w64 idx (.imm 1)), .assign (nextTmp + 1) (.arg val)],
          rfl, rfl, by simp [List.reverse_cons, List.append_assoc]⟩
      | arrPush dst arr val =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.arg val)], rfl, rfl, by simp [List.reverse_cons]⟩

/-- Concrete witness behind `ChunkPos`. -/
structure ChunkPosAt (l : Layout) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat)
    (baseTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) : Prop where
  hB : F.blocks[b]? = some B
  hPosLe : rawPos ≤ B.body.size
  hTmpGe : freshBase F ≤ baseTmp
  hInPos : inPos = acc.length
  hInRange : newLabel l F b ≤ inLbl ∧
    inLbl + stmtsExtra l (B.body.toList.drop rawPos) = newLabel l F b + blockExtra l B
  hSlice : ∀ k, k < 1 + stmtsExtra l (B.body.toList.drop rawPos) →
    (inlineFunc l F).blocks[inLbl + k]? =
      (expandStmts l (newLabel l F) B.term B.cold (B.body.toList.drop rawPos)
        inLbl baseTmp params acc).1[k]?

/-- Cursor relating raw position `(b, rawPos)` in `F` to expanded position `(inLbl, inPos)`
in `inlineFunc l F`. -/
def ChunkPos (l : Layout) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat) : Prop :=
  ∃ baseTmp params acc, ChunkPosAt l F b B rawPos inLbl inPos baseTmp params acc

theorem ChunkPos.hB {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (hcp : ChunkPos l F b B rawPos inLbl inPos) :
    F.blocks[b]? = some B :=
  let ⟨_, _, _, h⟩ := hcp; h.hB

theorem ChunkPos.entry (l : Layout) (F : Lir.Func) {b : Lir.Label} {B : Lir.Block}
    (hB : F.blocks[b]? = some B) :
    ChunkPos l F b B 0 (newLabel l F b) 0 := by
  have hBList : F.blocks.toList[b]? = some B := by rw [Array.getElem?_toList]; exact hB
  obtain ⟨baseTmp, htmp, hget⟩ := expandBlocks_at l (newLabel l F) F.blocks.toList 0 (freshBase F) b B hBList
  refine ⟨baseTmp, B.params, [], ⟨hB, Nat.zero_le _, htmp, rfl, ⟨Nat.le_refl _, by simp [blockExtra]⟩, ?_⟩⟩
  intro k hk
  simp only [List.drop_zero, inlineFunc, List.getElem?_toArray]
  have h0 := hget k (by simpa [blockExtra] using hk)
  simpa [newLabel, expandBlock] using h0

theorem ChunkPos.entry_params (l : Layout) (F : Lir.Func) {b : Lir.Label} {B : Lir.Block}
    (hB : F.blocks[b]? = some B) :
    ∃ blk, (inlineFunc l F).blocks[newLabel l F b]? = some blk ∧ blk.params = B.params := by
  have hBList : F.blocks.toList[b]? = some B := by rw [Array.getElem?_toList]; exact hB
  obtain ⟨baseTmp, _, hget⟩ := expandBlocks_at l (newLabel l F) F.blocks.toList 0 (freshBase F) b B hBList
  have h0 : (inlineFunc l F).blocks[newLabel l F b]? =
      (expandStmts l (newLabel l F) B.term B.cold B.body.toList (newLabel l F b) baseTmp B.params []).1[0]? := by
    have h1 := hget 0 (by omega)
    simpa [inlineFunc, List.getElem?_toArray, newLabel, expandBlock] using h1
  obtain ⟨blk, _, hb0, hp, _⟩ := expandStmts_head_prefix l (newLabel l F) B.term B.cold
    B.body.toList (newLabel l F b) baseTmp B.params []
  rw [h0, hb0]
  exact ⟨blk, rfl, hp⟩

theorem ChunkPos.end_block {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (hcp : ChunkPos l F b B rawPos inLbl inPos)
    (hend : B.body.size ≤ rawPos) :
    ∃ blk,
      (inlineFunc l F).blocks[inLbl]? = some blk ∧
      inLbl = newLabel l F b + blockExtra l B ∧
      inPos = blk.body.size ∧
      blk.term = relabelTerm (newLabel l F) B.term := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  have hdrop : B.body.toList.drop rawPos = [] :=
    List.drop_eq_nil_of_le (by simpa using hend)
  have h0 := hcp.hSlice 0 (by simp [hdrop, stmtsExtra])
  rw [Nat.add_zero, hdrop] at h0
  simp only [expandStmts, List.getElem?_cons_zero] at h0
  have hlbl : inLbl = newLabel l F b + blockExtra l B := by
    have := hcp.hInRange.2; rw [hdrop] at this; simpa [stmtsExtra] using this
  exact ⟨_, h0, hlbl, by simp [hcp.hInPos], rfl⟩

private theorem drop_cons_of_lt {α : Type} {xs : Array α} {i : Nat} (hi : i < xs.size) :
    xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  rfl

theorem ChunkPos.stmt_none {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (hcp : ChunkPos l F b B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hnone : classify l B.body[rawPos] = none) :
    (∃ blk, (inlineFunc l F).blocks[inLbl]? = some blk ∧
      inPos < blk.body.size ∧ blk.body[inPos]? = some B.body[rawPos]) ∧
    ChunkPos l F b B (rawPos + 1) inLbl (inPos + 1) := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  have hdrop := drop_cons_of_lt hlt
  have h0 := hcp.hSlice 0 (by omega)
  rw [Nat.add_zero, hdrop] at h0
  simp only [expandStmts, stepSingle, hnone, List.nil_append] at h0
  obtain ⟨blk, tail, hb0, _, hbody⟩ := expandStmts_head_prefix l (newLabel l F) B.term B.cold
    (B.body.toList.drop (rawPos + 1)) inLbl baseTmp params (B.body[rawPos] :: acc)
  rw [hb0] at h0
  have hsz : inPos < blk.body.size := by
    have := congrArg List.length hbody
    rw [Array.length_toList] at this
    simp [List.reverse_cons] at this
    have := hcp.hInPos
    omega
  have hstmt : blk.body[inPos]? = some B.body[rawPos] := by
    rw [← Array.getElem?_toList, hbody]
    simp [List.reverse_cons, hcp.hInPos]
  refine ⟨⟨blk, h0, hsz, hstmt⟩, baseTmp, params, B.body[rawPos] :: acc, ?_⟩
  refine ⟨hcp.hB, by omega, hcp.hTmpGe, by simp [hcp.hInPos], ?_, ?_⟩
  · have hrange := hcp.hInRange
    rw [hdrop] at hrange
    simpa [stmtsExtra, stmtExtra, hnone] using hrange
  · intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop]; simpa [stmtsExtra, stmtExtra, hnone] using hk)
    rw [hdrop] at hk'
    simpa [expandStmts, stepSingle, hnone] using hk'

theorem ChunkPos.stmt_arrEmpty {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} {dst : Lir.VReg} {cap : Lir.Arg}
    (hcp : ChunkPos l F b B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hc : classify l B.body[rawPos] = some (.arrEmpty dst cap)) :
    (∃ baseTmp blk, freshBase F ≤ baseTmp ∧
      (inlineFunc l F).blocks[inLbl]? = some blk ∧
      inPos + 1 < blk.body.size ∧
      blk.body[inPos]? = some (.assign baseTmp (.arg cap)) ∧
      blk.body[inPos + 1]? = some (.assign dst (.arg (.imm 1)))) ∧
    ChunkPos l F b B (rawPos + 1) inLbl (inPos + 2) := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  have hdrop := drop_cons_of_lt hlt
  have h0 := hcp.hSlice 0 (by omega)
  rw [Nat.add_zero, hdrop] at h0
  simp only [expandStmts, stepSingle, hc, List.nil_append] at h0
  obtain ⟨blk, tail, hb0, _, hbody⟩ := expandStmts_head_prefix l (newLabel l F) B.term B.cold
    (B.body.toList.drop (rawPos + 1)) inLbl (baseTmp + 1) params
    (.assign dst (.arg (.imm 1)) :: .assign baseTmp (.arg cap) :: acc)
  rw [hb0] at h0
  have hsz : inPos + 1 < blk.body.size := by
    have := congrArg List.length hbody
    rw [Array.length_toList] at this
    simp [List.reverse_cons] at this
    have := hcp.hInPos
    omega
  have hs0 : blk.body[inPos]? = some (.assign baseTmp (.arg cap)) := by
    rw [← Array.getElem?_toList, hbody]
    simp [List.reverse_cons, List.append_assoc, hcp.hInPos]
  have hs1 : blk.body[inPos + 1]? = some (.assign dst (.arg (.imm 1))) := by
    rw [← Array.getElem?_toList, hbody]
    have : (acc.reverse ++ [.assign baseTmp (.arg cap), .assign dst (.arg (.imm 1))] ++ tail)[acc.length + 1]? =
        some (.assign dst (.arg (.imm 1))) := by
      rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_reverse]
      simp
    simpa [List.reverse_cons, List.append_assoc, hcp.hInPos] using this
  refine ⟨⟨baseTmp, blk, hcp.hTmpGe, h0, hsz, hs0, hs1⟩, baseTmp + 1, params,
    .assign dst (.arg (.imm 1)) :: .assign baseTmp (.arg cap) :: acc, ?_⟩
  refine ⟨hcp.hB, by omega, by have := hcp.hTmpGe; omega, by simp [hcp.hInPos], ?_, ?_⟩
  · have hrange := hcp.hInRange
    rw [hdrop] at hrange
    simpa [stmtsExtra, stmtExtra, hc, siteExtra] using hrange
  · intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop]; simpa [stmtsExtra, stmtExtra, hc, siteExtra] using hk)
    rw [hdrop] at hk'
    simpa [expandStmts, stepSingle, hc] using hk'

/-- Generic decomposition of any multi-block inlined site (`siteExtra site > 0`). -/
theorem ChunkPos.stmt_split {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} {site : ArrSite}
    (hcp : ChunkPos l F b B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hc : classify l B.body[rawPos] = some site) :
    ∃ baseTmp params acc, freshBase F ≤ baseTmp ∧ inPos = acc.length ∧
      let step := stepSingle l B.cold B.body[rawPos] inLbl baseTmp params acc
      (∀ k, k < siteExtra site → (inlineFunc l F).blocks[inLbl + k]? = step.1[k]?) ∧
      (∃ jb tail, (inlineFunc l F).blocks[inLbl + siteExtra site]? = some jb ∧
        jb.params = step.2.2.2.1 ∧ jb.body.toList = step.2.2.2.2.reverse ++ tail) ∧
      ChunkPos l F b B (rawPos + 1) (inLbl + siteExtra site) step.2.2.2.2.length := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  refine ⟨baseTmp, params, acc, hcp.hTmpGe, hcp.hInPos, ?_⟩
  have hdrop := drop_cons_of_lt hlt
  have hprops := stepSingle_props l B.cold B.body[rawPos] inLbl baseTmp params acc
  simp only [stmtExtra, stmtTemps, hc] at hprops
  generalize hstep : stepSingle l B.cold B.body[rawPos] inLbl baseTmp params acc = res at hprops ⊢
  rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
  rcases hprops with ⟨hpreLen, hcur', htmp'⟩
  dsimp only at hpreLen hcur' htmp'
  have hslice_all : ∀ k, k < 1 + (siteExtra site + stmtsExtra l (B.body.toList.drop (rawPos + 1))) →
      (inlineFunc l F).blocks[inLbl + k]? =
        (pre ++ (expandStmts l (newLabel l F) B.term B.cold (B.body.toList.drop (rawPos + 1))
          cur' nextTmp' params' acc').1)[k]? := by
    intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop]; simpa [stmtsExtra, stmtExtra, hc] using hk)
    rw [hdrop] at hk'
    simpa [expandStmts, hstep] using hk'
  have hpre : ∀ k, k < siteExtra site → (inlineFunc l F).blocks[inLbl + k]? = pre[k]? := by
    intro k hk
    rw [hslice_all k (by omega), List.getElem?_append_left (by omega)]
  have hcpNextAt : ChunkPosAt l F b B (rawPos + 1) (inLbl + siteExtra site) acc'.length nextTmp' params' acc' := by
    refine ⟨hcp.hB, by omega, by have := hcp.hTmpGe; rw [htmp']; omega, rfl, ?_, ?_⟩
    · have hrange := hcp.hInRange
      rw [hdrop] at hrange
      simp only [stmtsExtra, stmtExtra, hc] at hrange
      have h2 := hrange.2
      rw [← Nat.add_assoc] at h2
      exact ⟨by have := hrange.1; omega, h2⟩
    · intro k hk
      have h1 := hslice_all (siteExtra site + k) (by omega)
      rw [← Nat.add_assoc] at h1
      rw [h1, List.getElem?_append_right (by omega), hpreLen, Nat.add_sub_cancel_left, hcur']
  obtain ⟨jb, tail, hjb0, hjbp, hjbBody⟩ := expandStmts_head_prefix l (newLabel l F) B.term B.cold
    (B.body.toList.drop (rawPos + 1)) (inLbl + siteExtra site) nextTmp' params' acc'
  have hjbGet := hcpNextAt.hSlice 0 (by omega)
  rw [Nat.add_zero, hjb0] at hjbGet
  exact ⟨hpre, ⟨jb, tail, hjbGet, hjbp, hjbBody⟩, ⟨nextTmp', params', acc', hcpNextAt⟩⟩

/-! ## Section 4: Frame, Stack, and State Relations -/

/-- Frame-level correspondence for normal frames. -/
inductive FrameRel (l : Layout) (raw : Lir.Program) : Lir.Frame → Lir.Frame → Prop
  | runtime {fr : Lir.Frame} (hge : l.sourceCount ≤ fr.fn) :
      FrameRel l raw fr fr
  | emptySource {F : Lir.Func} {fr : Lir.Frame}
      (hlt : fr.fn < l.sourceCount)
      (hF : raw.funcs[fr.fn]? = some F)
      (hnone : F.blocks[fr.label]? = none) :
      FrameRel l raw fr fr
  | source {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame}
      (hlt : fr₁.fn < l.sourceCount)
      (hfn : fr₂.fn = fr₁.fn)
      (hF : raw.funcs[fr₁.fn]? = some F)
      (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
      (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env)
      (hdsts : fr₂.dsts = fr₁.dsts) :
      FrameRel l raw fr₁ fr₂

/-- Stack-level correspondence: matching frames plus the 3 suspended slow-path call frames
(`dec` → `Gen.decArr`, `arrSet` unique pointer-overwrite → `Gen.decArr`, `arrSet` shared COW → `wrapSet`). -/
inductive StackRel (l : Layout) (raw : Lir.Program) : List Lir.Frame → List Lir.Frame → Prop
  | nil : StackRel l raw [] []
  | cons {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
      (hfr : FrameRel l raw fr₁ fr₂)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (fr₁ :: rest₁) (fr₂ :: rest₂)
  | consDecSlow {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst x : Lir.VReg} {inLbl : Lir.Label}
      (hwrap : wrapFr.fn = l.decWrapper ∧ wrapFr.label = 0 ∧ wrapFr.pos = 1 ∧ wrapFr.dsts = [])
      (hlt : caller₁.fn < l.sourceCount)
      (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst])
      (hdsts₂ : caller₂.dsts = [])
      (hfree : caller₂.label = inLbl + 2 ∧ caller₂.pos = 1)
      (hfreeBlk : (inlineFunc l F).blocks[inLbl + 2]? =
        some { body := #[.call [] l.decProc [.v x]], term := .jump ⟨inLbl + 5, []⟩, cold := B.cold })
      (hjoinBlk : ∃ jb, (inlineFunc l F).blocks[inLbl + 5]? = some jb ∧
        jb.params = [] ∧ 0 < jb.body.size ∧ jb.body[0]? = some (.assign dst (.arg (.imm 1))))
      (hcpNext : ChunkPos l F caller₁.label B caller₁.pos (inLbl + 5) 1)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (wrapFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
  | consArrSetDec {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst arr tOld : Lir.VReg} {vArr : Lir.Word}
      {inLbl : Lir.Label}
      (hwrap : wrapFr.fn = arrOpWrapperId l 4 ∧ wrapFr.label = 2 ∧ wrapFr.pos = 3 ∧
        wrapFr.dsts = [] ∧ wrapFr.env[4]? = some vArr)
      (hlt : caller₁.fn < l.sourceCount)
      (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst])
      (hdsts₂ : caller₂.dsts = [])
      (hdecPos : caller₂.label = inLbl + 4 ∧ caller₂.pos = 1)
      (hdecBlk : (inlineFunc l F).blocks[inLbl + 4]? =
        some { body := #[.call [] l.decProc [.v tOld]], term := .jump ⟨inLbl + 7, [.v arr]⟩, cold := true })
      (harr : caller₂.env[arr]? = some vArr)
      (hjoinBlk : ∃ jb, (inlineFunc l F).blocks[inLbl + 7]? = some jb ∧ jb.params = [dst])
      (hcpNext : ChunkPos l F caller₁.label B caller₁.pos (inLbl + 7) 0)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (wrapFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
  | consColdRedirect {F : Lir.Func} {B : Lir.Block} {caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst tmpReg : Lir.VReg} {coldLbl joinLbl : Lir.Label}
      {coldBlk : Lir.Block}
      (hlt : caller₁.fn < l.sourceCount)
      (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst])
      (hdsts₂ : caller₂.dsts = [tmpReg])
      (htmpGe : freshBase F ≤ tmpReg)
      (hcoldPos : caller₂.label = coldLbl ∧ caller₂.pos = 1)
      (hltLbl : coldLbl < joinLbl)
      (hcoldBlk : (inlineFunc l F).blocks[coldLbl]? = some coldBlk)
      (hcoldSz : coldBlk.body.size = 1)
      (hcoldTerm : coldBlk.term = .jump ⟨joinLbl, [.v tmpReg]⟩)
      (hjoinBlk : ∃ jb, (inlineFunc l F).blocks[joinLbl]? = some jb ∧ jb.params = [dst])
      (hcpNext : ChunkPos l F caller₁.label B caller₁.pos joinLbl 0)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (caller₁ :: rest₁) (caller₂ :: rest₂)

/-- Whole-state correspondence between `raw` and `inlineProgram l raw`. -/
structure StateRel (l : Layout) (raw : Lir.Program) (s₁ s₂ : Lir.State) : Prop where
  memEq : s₁.mem = s₂.mem
  ctxEq : s₁.ctx = s₂.ctx
  stack : StackRel l raw s₁.stack s₂.stack
  topDsts : ∀ fr rest, s₁.stack = fr :: rest → fr.dsts = []

/-- Lockstep/multi-step matching outcome from a related state pair. -/
inductive MatchedStep (l : Layout) (raw : Lir.Program) (s₁ s₂ : Lir.State) : Prop
  | rawStuck (hst : Lir.step raw s₁ = .stuck) : MatchedStep l raw s₁ s₂
  | rawStuckWithin {c₁ : Nat} (hc : c₁ ≤ 3)
      (hst : Sem.Reaches (Lir.semStep raw) s₁ c₁ .stuck) : MatchedStep l raw s₁ s₂
  | sameFinal {r : Sem.Result (List Lir.Word × X86.Memory)}
      (hf₁ : Sem.Final (Lir.semStep raw s₁) r)
      (hf₂ : Sem.Final (Lir.semStep (inlineProgram l raw) s₂) r) : MatchedStep l raw s₁ s₂
  | sameOom {c₁ : Nat} (hc : c₁ ≤ 3)
      (hoom₁ : Sem.Reaches (Lir.semStep raw) s₁ c₁ (.resource .heap))
      (hoom₂ : Sem.Reaches (Lir.semStep (inlineProgram l raw)) s₂ 0 (.resource .heap)) :
      MatchedStep l raw s₁ s₂
  | sameTrap {c₁ : Nat} (hc : c₁ ≤ 3)
      (htrap₁ : Sem.Reaches (Lir.semStep raw) s₁ c₁ .trap)
      (htrap₂ : Sem.Reaches (Lir.semStep (inlineProgram l raw)) s₂ 0 .trap) :
      MatchedStep l raw s₁ s₂
  | sync {s₁' s₂' s₁'' s₂'' : Lir.State} {b₁ b₂ : Bool} {c₁ c₂ : Nat}
      (hs₁ : Lir.semStep raw s₁ = .next s₁' b₁)
      (hstar₁ : Sem.Star (Lir.semStep raw) s₁' c₁ s₁'')
      (hs₂ : Lir.semStep (inlineProgram l raw) s₂ = .next s₂' b₂)
      (hstar₂ : Sem.Star (Lir.semStep (inlineProgram l raw)) s₂' c₂ s₂'')
      (hchg : (if b₁ then 1 else 0) + c₁ ≤ (if b₂ then 1 else 0) + c₂ + 3)
      (hrel : StateRel l raw s₁'' s₂'') :
      MatchedStep l raw s₁ s₂

/-! ## Section 5: Entering Functions and Returning to Stacks -/

theorem enter_rel (l : Layout) (raw : Lir.Program) {g : Lir.FunId} {vs : List Lir.Word} :
    (∀ fr₁, Lir.enter raw g vs = some fr₁ →
      ∃ fr₂, Lir.enter (inlineProgram l raw) g vs = some fr₂ ∧
        FrameRel l raw fr₁ fr₂ ∧ fr₁.dsts = []) ∧
    (Lir.enter raw g vs = none ↔ Lir.enter (inlineProgram l raw) g vs = none) := by
  by_cases hlt : g < l.sourceCount
  · have hget := inlineProgram_get_lt l raw hlt
    cases hF : raw.funcs[g]? with
    | none =>
      simp [Lir.enter, hget, hF]
    | some F =>
      have hF' : (inlineProgram l raw).funcs[g]? = some (inlineFunc l F) := by rw [hget, hF]; rfl
      have hparams : (inlineFunc l F).params = F.params := rfl
      cases hbp : Lir.bindParams {} F.params vs with
      | none =>
        simp [Lir.enter, hF, hF', hparams, hbp]
      | some env =>
        constructor
        · intro fr₁ he₁
          simp only [Lir.enter, hF, hbp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at he₁
          subst he₁
          refine ⟨{ fn := g, label := 0, pos := 0, env }, by simp [Lir.enter, hF', hparams, hbp], ?_, rfl⟩
          cases hB : F.blocks[0]? with
          | none => exact .emptySource hlt hF hB
          | some B =>
            have hcp := ChunkPos.entry l F hB
            rw [newLabel_zero] at hcp
            exact .source hlt rfl hF hcp AgreeBelow.refl rfl
        · simp [Lir.enter, hF, hF', hparams, hbp]
  · have hge : l.sourceCount ≤ g := Nat.le_of_not_lt hlt
    have hget := inlineProgram_get_ge l raw hge
    cases hF : raw.funcs[g]? with
    | none => simp [Lir.enter, hget, hF]
    | some F =>
      have hF' : (inlineProgram l raw).funcs[g]? = some F := by rw [hget, hF]
      cases hbp : Lir.bindParams {} F.params vs with
      | none => simp [Lir.enter, hF, hF', hbp]
      | some env =>
        constructor
        · intro fr₁ he₁
          simp only [Lir.enter, hF, hbp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at he₁
          subst he₁
          exact ⟨_, by simp [Lir.enter, hF', hbp], .runtime hge, rfl⟩
        · simp [Lir.enter, hF, hF', hbp]

private theorem finish_ret_step {l : Layout} {raw : Lir.Program} {hr : ArrRuntimeFuncs l raw}
    {mem : X86.Memory} {ctx : Lir.Word} {vs : List Lir.Word}
    {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    (hstep₁ : Lir.step raw { mem, ctx, stack := fr₁ :: rest₁ } =
      match rest₁ with
      | [] => .done vs mem
      | caller :: rest =>
        match Lir.bindParams caller.env caller.dsts vs with
        | some env' => .next { mem, ctx, stack := { caller with env := env', dsts := [] } :: rest } false
        | none => .stuck)
    (hstep₂ : Lir.step (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
      match rest₂ with
      | [] => .done vs mem
      | caller :: rest =>
        match Lir.bindParams caller.env caller.dsts vs with
        | some env' => .next { mem, ctx, stack := { caller with env := env', dsts := [] } :: rest } false
        | none => .stuck)
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgram l raw
  cases hrest with
  | nil =>
    refine .sameFinal (r := .ok (vs, mem)) ?_ ?_
    · rw [Lir.semStep, hstep₁]; exact .done
    · rw [Lir.semStep, hstep₂]; exact .done
  | cons hfr hrest' =>
    rename_i c₁ c₂ rs₁ rs₂
    cases hfr with
    | runtime hge =>
      cases hbp : Lir.bindParams c₁.env c₁.dsts vs with
      | none => exact .rawStuck (by simp [hstep₁, hbp])
      | some env' =>
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: c₁ :: rs₁ } =
            .next { mem, ctx, stack := { c₁ with env := env', dsts := [] } :: rs₁ } false :=
          Lir.semStep_next.mpr (by simp [hstep₁, hbp])
        have hs₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: c₁ :: rs₂ } =
            .next { mem, ctx, stack := { c₁ with env := env', dsts := [] } :: rs₂ } false :=
          Lir.semStep_next.mpr (by simp [hstep₂, hbp])
        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by decide)
          ⟨rfl, rfl, .cons (.runtime hge) hrest', fun _ _ h => by cases h; rfl⟩
    | emptySource hlt hF hnone =>
      cases hbp : Lir.bindParams c₁.env c₁.dsts vs with
      | none => exact .rawStuck (by simp [hstep₁, hbp])
      | some env' =>
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: c₁ :: rs₁ } =
            .next { mem, ctx, stack := { c₁ with env := env', dsts := [] } :: rs₁ } false :=
          Lir.semStep_next.mpr (by simp [hstep₁, hbp])
        have hs₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: c₁ :: rs₂ } =
            .next { mem, ctx, stack := { c₁ with env := env', dsts := [] } :: rs₂ } false :=
          Lir.semStep_next.mpr (by simp [hstep₂, hbp])
        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by decide)
          ⟨rfl, rfl, .cons (.emptySource hlt hF hnone) hrest', fun _ _ h => by cases h; rfl⟩
    | source hlt hfn hF hcp hagree hdsts =>
      cases hbp₁ : Lir.bindParams c₁.env c₁.dsts vs with
      | none => exact .rawStuck (by simp [hstep₁, hbp₁])
      | some env₁' =>
        obtain ⟨env₂', hbp₂, hag'⟩ := (AgreeBelow.bindParams_agree c₁.dsts vs hagree).1 env₁' hbp₁
        rw [← hdsts] at hbp₂
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: c₁ :: rs₁ } =
            .next { mem, ctx, stack := { c₁ with env := env₁', dsts := [] } :: rs₁ } false :=
          Lir.semStep_next.mpr (by simp [hstep₁, hbp₁])
        have hs₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
            .next { mem, ctx, stack := { c₂ with env := env₂', dsts := [] } :: rs₂ } false :=
          Lir.semStep_next.mpr (by simp [hstep₂, hbp₂])
        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by decide)
          ⟨rfl, rfl, .cons (.source hlt hfn hF hcp hag' rfl) hrest', fun _ _ h => by cases h; rfl⟩
  | consDecSlow hwrap hlt hfn hF hdsts₁ hdsts₂ hfree hfreeBlk hjoinBlk hcpNext hagree hrest' =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst x inLbl
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, hwDsts⟩
    rcases hfree with ⟨hfLbl, hfPos⟩
    obtain ⟨jb, hjbGet, hjbParams, hjbSz, hjbStmt⟩ := hjoinBlk
    cases vs with
    | cons _ _ =>
      exact .rawStuck (by simp [hstep₁, hwDsts, Lir.bindParams])
    | nil =>
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: wrapFr :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } false :=
        Lir.semStep_next.mpr (by rw [hstep₁]; simp [hwDsts, Lir.bindParams])
      have hs₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } false :=
        Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams])
      have hF' : inl.funcs[c₂.fn]? = some (inlineFunc l F) := by
        rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
      -- raw: wrapFr executes `ret [.imm 1]`, binding `dst := 1` in c₁
      have hrawRet : Lir.semStep raw { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst 1, dsts := [] } :: rs₁ } false := by
        apply Lir.semStep_next.mpr
        have hblk : (decrementWrapper l.decProc).blocks[0]? =
            some { body := #[.call [] l.decProc [.v 0]], term := .ret [.imm 1] } := rfl
        exact Lir.step_ret_caller (vals := [1]) (by rw [hwFn]; exact hr.decWrap) (by rw [hwLbl]; exact hblk)
          (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval])
          (by simp [hdsts₁, Lir.bindParams])
      -- inl: c₂ jumps from `inLbl + 2` to `inLbl + 5`, then executes `assign dst (.arg (.imm 1))`
      have hinlJmp : Lir.semStep inl { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := inLbl + 5, pos := 0, dsts := [] } :: rs₂ } false := by
        apply Lir.semStep_next.mpr
        change Lir.step inl _ = _
        rw [step_jump_ok (fr := { c₂ with dsts := [] }) (vals := []) (ρ' := c₂.env)
          hF' (by rw [hfLbl]; exact hfreeBlk) (by simp [hfPos]) rfl
          (by simp [Lir.evalArgs]) hjbGet (by simp [hjbParams, Lir.bindParams])]
        rw [hfLbl]
        have hle : decide (inLbl + 5 ≤ inLbl + 2) = false := decide_eq_false (by simp)
        rw [hle]
      have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
        rw [Array.getElem?_eq_getElem hjbSz] at hjbStmt; exact Option.some.inj hjbStmt
      have hinlAsgn : Lir.semStep inl
          { mem, ctx, stack := { c₂ with label := inLbl + 5, pos := 0, dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := inLbl + 5, pos := 1, env := c₂.env.insert dst 1, dsts := [] } :: rs₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (p := inl) (mem := mem) (ctx := ctx) (rest := rs₂)
          hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
      exact .sync hs₁ (.single hrawRet) hs₂ (.free hinlJmp (.single hinlAsgn)) (by omega)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) rfl) hrest',
          fun _ _ h => by cases h; rfl⟩
  | consArrSetDec hwrap hlt hfn hF hdsts₁ hdsts₂ hdecPos hdecBlk harr hjoinBlk hcpNext hagree hrest' =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst arr tOld vArr inLbl
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, hwDsts, hw4⟩
    rcases hdecPos with ⟨hdLbl, hdPos⟩
    obtain ⟨jb, hjbGet, hjbParams⟩ := hjoinBlk
    cases vs with
    | cons _ _ => exact .rawStuck (by simp [hstep₁, hwDsts, Lir.bindParams])
    | nil =>
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: wrapFr :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } false :=
        Lir.semStep_next.mpr (by rw [hstep₁]; simp [hwDsts, Lir.bindParams])
      have hs₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } false :=
        Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams])
      have hF' : inl.funcs[c₂.fn]? = some (inlineFunc l F) := by
        rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
      -- raw: wrapSet at (2, 3) returns `[v 4]` = `[vArr]`, binding `dst := vArr`
      have hrawRet : Lir.semStep raw { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst vArr, dsts := [] } :: rs₁ } false := by
        apply Lir.semStep_next.mpr
        have hblk : (wrapSet (wrapperFns l)).blocks[2]? = some {
            body := #[
              .assign 3 (.bin .shr .w64 (.v 1) (.imm 1)),
              .call [4, 5] (wrapperFns l).set [.v 0, .v 3, .v 2],
              .call [] (wrapperFns l).ops.dec [.v 5]],
            term := .ret [.v 4] } := rfl
        exact Lir.step_ret_caller (vals := [vArr]) (by rw [hwFn]; exact hr.wrapSet) (by rw [hwLbl]; exact hblk)
          (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, hw4])
          (by simp [hdsts₁, Lir.bindParams])
      -- inl: c₂ jumps from `inLbl + 4` to `inLbl + 7` passing `[.v arr]`, binding `dst := vArr`
      have hinlJmp : Lir.semStep inl { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := inLbl + 7, pos := 0, env := c₂.env.insert dst vArr, dsts := [] } :: rs₂ } false := by
        apply Lir.semStep_next.mpr
        change Lir.step inl _ = _
        rw [step_jump_ok (fr := { c₂ with dsts := [] }) (vals := [vArr]) (ρ' := c₂.env.insert dst vArr)
          hF' (by rw [hdLbl]; exact hdecBlk) (by simp [hdPos]) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, harr]) hjbGet (by simp [hjbParams, Lir.bindParams])]
        rw [hdLbl]
        have hle : decide (inLbl + 7 ≤ inLbl + 4) = false := decide_eq_false (by simp)
        rw [hle]
      exact .sync hs₁ (.single hrawRet) hs₂ (.single hinlJmp) (by omega)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst vArr) rfl) hrest',
          fun _ _ h => by cases h; rfl⟩
  | consColdRedirect hlt hfn hF hdsts₁ hdsts₂ htmpGe hcoldPos hltLbl hcoldBlk hcoldSz hcoldTerm
      hjoinBlk hcpNext hagree hrest' =>
    rename_i F B c₁ c₂ rs₁ rs₂ dst tmpReg coldLbl joinLbl coldBlk
    rcases hcoldPos with ⟨hcLbl, hcPos⟩
    obtain ⟨jb, hjbGet, hjbParams⟩ := hjoinBlk
    cases vs with
    | nil => exact .rawStuck (by simp [hstep₁, hdsts₁, Lir.bindParams])
    | cons v vs' =>
      cases vs' with
      | cons _ _ => exact .rawStuck (by simp [hstep₁, hdsts₁, Lir.bindParams])
      | nil =>
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: c₁ :: rs₁ } =
            .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst v, dsts := [] } :: rs₁ } false :=
          Lir.semStep_next.mpr (by rw [hstep₁]; simp [hdsts₁, Lir.bindParams])
        have hs₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
            .next { mem, ctx, stack := { c₂ with env := c₂.env.insert tmpReg v, dsts := [] } :: rs₂ } false :=
          Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams])
        have hF' : inl.funcs[c₂.fn]? = some (inlineFunc l F) := by
          rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
        have hinlJmp : Lir.semStep inl
            { mem, ctx, stack := { c₂ with env := c₂.env.insert tmpReg v, dsts := [] } :: rs₂ } =
            .next { mem, ctx, stack :=
              { c₂ with label := joinLbl, pos := 0, env := (c₂.env.insert tmpReg v).insert dst v, dsts := [] } :: rs₂ } false := by
          apply Lir.semStep_next.mpr
          change Lir.step inl _ = _
          rw [step_jump_ok (fr := { c₂ with env := c₂.env.insert tmpReg v, dsts := [] })
            (vals := [v]) (ρ' := (c₂.env.insert tmpReg v).insert dst v)
            hF' (by rw [hcLbl]; exact hcoldBlk) (by simp [hcPos, hcoldSz]) hcoldTerm
            (by simp [Lir.evalArgs, Lir.Arg.eval]) hjbGet (by simp [hjbParams, Lir.bindParams])]
          rw [hcLbl]
          have hle : decide (joinLbl ≤ coldLbl) = false := decide_eq_false (Nat.not_le.mpr hltLbl)
          rw [hle]
        exact .sync hs₁ (.refl _) hs₂ (.single hinlJmp) (by omega)
          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge htmpGe v).insert_same dst v) rfl) hrest',
            fun _ _ h => by cases h; rfl⟩

/-! ## Section 6: Single-Site Simulation Lemmas (All 6 Inlined Fast-Path Sites) -/

private theorem incWrap_b0 (p : Lir.FunId) :
    (incrementWrapper p).blocks[0]? = some { body := #[.call [] p [.v 0]], term := .ret [.imm 1] } := rfl
private theorem decWrap_b0 (p : Lir.FunId) :
    (decrementWrapper p).blocks[0]? = some { body := #[.call [] p [.v 0]], term := .ret [.imm 1] } := rfl
private theorem inc_b0 : Rt.Rc.Procs.inc.blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨5, []⟩ ⟨1, []⟩ } := rfl
private theorem inc_b1 : Rt.Rc.Procs.inc.blocks[1]? =
    some { body := #[.assign 1 (.load .w32 .zero (cellAddr 0 4))],
           term := .br .slt .w32 (.v 1) (.imm 0) ⟨5, []⟩ ⟨2, []⟩ } := rfl
private theorem inc_b2 : Rt.Rc.Procs.inc.blocks[2]? =
    some { term := .br .eq .w32 (.v 1) (.imm (UInt64.ofNat (Rt.Rc.maxCount - 1))) ⟨4, []⟩ ⟨3, []⟩ } := rfl
private theorem inc_b3 : Rt.Rc.Procs.inc.blocks[3]? =
    some { body := #[.assign 2 (.bin .add .w32 (.v 1) (.imm 1)),
                     .store .w32 (cellAddr 0 4) (.v 2)],
           term := .jump ⟨5, []⟩ } := rfl
private theorem inc_b4 : Rt.Rc.Procs.inc.blocks[4]? =
    some { term := .fail .heap, cold := true } := rfl
private theorem inc_b5 : Rt.Rc.Procs.inc.blocks[5]? =
    some { term := .ret [] } := rfl
private theorem decArr_b0 : Rt.Rc.Gen.decArr.blocks[0]? =
    some { term := .jump ⟨1, [.v 0, .imm 0]⟩ } := rfl
private theorem decArr_b1 : Rt.Rc.Gen.decArr.blocks[1]? =
    some { params := [1, 2], term := .br .tnz .w64 (.v 1) (.imm 1) ⟨6, [.v 2]⟩ ⟨2, []⟩ } := rfl
private theorem decArr_b2 : Rt.Rc.Gen.decArr.blocks[2]? =
    some { body := #[.assign 3 (.load .w32 .zero (cellAddr 1 4))],
           term := .br .slt .w32 (.v 3) (.imm 0) ⟨6, [.v 2]⟩ ⟨3, []⟩ } := rfl
private theorem decArr_b3 : Rt.Rc.Gen.decArr.blocks[3]? =
    some { term := .br .eq .w32 (.v 3) (.imm 0) ⟨5, []⟩ ⟨4, []⟩ } := rfl
private theorem decArr_b4 : Rt.Rc.Gen.decArr.blocks[4]? =
    some { body := #[.assign 4 (.bin .sub .w32 (.v 3) (.imm 1)),
                     .store .w32 (cellAddr 1 4) (.v 4)],
           term := .jump ⟨6, [.v 2]⟩ } := rfl
private theorem decArr_b6 : Rt.Rc.Gen.decArr.blocks[6]? =
    some { params := [8], term := .br .eq .w64 (.v 8) (.imm 0) ⟨10, []⟩ ⟨7, []⟩ } := rfl
private theorem decArr_b10 : Rt.Rc.Gen.decArr.blocks[10]? =
    some { term := .ret [] } := rfl
private theorem wrapEmpty_b0 : wrapEmpty.blocks[0]? =
    some { term := .ret [.imm 1] } := rfl
private theorem wrapSize_b0 (t : ArrWrapperFns) : (wrapSize t).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapSize_b1 (t : ArrWrapperFns) : (wrapSize t).blocks[1]? =
    some { term := .ret [.imm 1] } := rfl
private theorem wrapSize_b2 (t : ArrWrapperFns) : (wrapSize t).blocks[2]? =
    some { body := #[.call [1] t.size [.v 0],
                     .assign 2 (.bin .shl .w64 (.v 1) (.imm 1)),
                     .assign 3 (.bin .or .w64 (.v 2) (.imm 1))],
           term := .ret [.v 3] } := rfl
private theorem wrapGet_b0 (t : ArrWrapperFns) : (wrapGet t).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapGet_b1 (t : ArrWrapperFns) : (wrapGet t).blocks[1]? =
    some { term := .trap, cold := true } := rfl
private theorem wrapGet_b2 (t : ArrWrapperFns) : (wrapGet t).blocks[2]? =
    some { body := #[.assign 2 (.bin .shr .w64 (.v 1) (.imm 1)),
                     .call [3] t.get [.v 0, .v 2]],
           term := .ret [.v 3] } := rfl
private theorem wrapSet_b0 (t : ArrWrapperFns) : (wrapSet t).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapSet_b1 (t : ArrWrapperFns) : (wrapSet t).blocks[1]? =
    some { term := .trap, cold := true } := rfl
private theorem wrapSet_b2 (t : ArrWrapperFns) : (wrapSet t).blocks[2]? =
    some { body := #[.assign 3 (.bin .shr .w64 (.v 1) (.imm 1)),
                     .call [4, 5] t.set [.v 0, .v 3, .v 2],
                     .call [] t.ops.dec [.v 5]],
           term := .ret [.v 4] } := rfl
private theorem opsSize_b0 : Ops.size.blocks[0]? =
    some { body := #[.assign 1 (.load .w64 .zero (cellAddr 0 8))], term := .ret [.v 1] } := rfl
private theorem opsGet_b0 : (Ops.get .boxed).blocks[0]? =
    some { body := #[.assign 2 (.load .w64 .zero (cellAddr 0 8))],
           term := .br .ult .w64 (.v 1) (.v 2) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem opsGet_b1 : (Ops.get .boxed).blocks[1]? =
    some { body := #[.assign 3 (.load .w64 .zero (Ops.elemAt .boxed 0 1))],
           term := .ret [.v 3] } := rfl
private theorem opsGet_b2 : (Ops.get .boxed).blocks[2]? =
    some { term := .trap, cold := true } := rfl
private theorem opsSet_b0 (t : Ops.Fns) : (Ops.set t .boxed).blocks[0]? =
    some { body := #[.assign 3 (.load .w64 .zero (cellAddr 0 8))],
           term := .br .ult .w64 (.v 1) (.v 3) ⟨1, []⟩ ⟨5, []⟩ } := rfl
private theorem opsSet_b1 (t : Ops.Fns) : (Ops.set t .boxed).blocks[1]? =
    some { body := #[.assign 4 (.load .w32 .zero (cellAddr 0 4))],
           term := .br .eq .w32 (.v 4) (.imm 0) ⟨2, []⟩ ⟨3, []⟩ } := rfl
private theorem opsSet_b2 (t : Ops.Fns) : (Ops.set t .boxed).blocks[2]? =
    some { body := #[.assign 5 (.load .w64 .zero (Ops.elemAt .boxed 0 1)),
                     .store .w64 (Ops.elemAt .boxed 0 1) (.v 2)],
           term := .ret [.v 0, .v 5] } := rfl
private theorem opsSet_b5 (t : Ops.Fns) : (Ops.set t .boxed).blocks[5]? =
    some { term := .trap, cold := true } := rfl
private theorem wrapPush_b0 (t : ArrWrapperFns) : (wrapPush t).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapPush_b2 (t : ArrWrapperFns) : (wrapPush t).blocks[2]? =
    some { body := #[.call [3] t.push [.v 0, .v 1]], term := .ret [.v 3] } := rfl
private theorem opsPush_b0 (t : Ops.Fns) : (Ops.push t .boxed).blocks[0]? =
    some { body := #[.assign 2 (.load .w64 .zero (cellAddr 0 8)),
                     .assign 3 (.load .w64 .zero (cellAddr 0 16)),
                     .assign 4 (.load .w32 .zero (cellAddr 0 4))],
           term := .br .eq .w32 (.v 4) (.imm 0) ⟨1, []⟩ ⟨4, []⟩ } := rfl
private theorem opsPush_b1 (t : Ops.Fns) : (Ops.push t .boxed).blocks[1]? =
    some { term := .br .ult .w64 (.v 2) (.v 3) ⟨2, []⟩ ⟨3, []⟩ } := rfl
private theorem opsPush_b2 (t : Ops.Fns) : (Ops.push t .boxed).blocks[2]? =
    some { body := #[.store .w64 (Ops.elemAt .boxed 0 2) (.v 1),
                     .assign 5 (.bin .add .w64 (.v 2) (.imm 1)),
                     .store .w64 (cellAddr 0 8) (.v 5)],
           term := .ret [.v 0] } := rfl

private theorem cond_tnz_one (w : Lir.Word) :
    Lir.Cond.holds .tnz .w64 w 1 = decide ((w &&& 1) ≠ 0) := by
  simp only [Lir.Cond.holds, X86.Encode.truncate64, bne]
  cases h : ((w &&& 1) == 0)
  · simp [beq_eq_false_iff_ne.mp h]
  · simp [beq_iff_eq.mp h]

private theorem elemAddr_eval (env : Lir.Env) (ctx : Lir.Word) (arr idx : Lir.VReg) (va vi : Lir.Word)
    (ha : env[arr]? = some va) (hi : env[idx]? = some vi) :
    Lir.Addr.eval env ctx (elemAddr arr idx) = some (va + vi * 8 + 24) := by
  have h24 : Lir.dispWord 24 = 24 := by decide
  simp [elemAddr, Lir.Addr.eval, ha, hi, X86.Scale.word, h24]

private theorem opsElemAt_eval (env : Lir.Env) (ctx : Lir.Word) (arr idx : Lir.VReg) (va vi : Lir.Word)
    (ha : env[arr]? = some va) (hi : env[idx]? = some vi) :
    Lir.Addr.eval env ctx (Ops.elemAt .boxed arr idx) = some (va + vi * 8 + 24) :=
  elemAddr_eval env ctx arr idx va vi ha hi

/-- Common helper: `raw` steps through `Gen.decArr` when passed an odd immediate `v` (`v &&& 1 ≠ 0`). -/
private theorem decArr_imm_star {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {mem : X86.Memory} {ctx v : Lir.Word} {caller : Lir.Frame} {rest : List Lir.Frame}
    (hodd : (v &&& 1) ≠ 0) (hcDsts : caller.dsts = []) :
    Sem.Star (Lir.semStep raw)
      { mem, ctx, stack := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 v } :: caller :: rest }
      0 { mem, ctx, stack := { caller with dsts := [] } :: rest } := by
  have h0 : Lir.semStep raw
      { mem, ctx, stack := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 v } :: caller :: rest } =
      .next { mem, ctx, stack := { fn := l.decProc, label := 1, pos := 0, env := (({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [step_jump_ok (vals := [v, 0]) (ρ' := (({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0) hr.decProc decArr_b0 rfl rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval]) decArr_b1 (by simp [Lir.bindParams])]
    rfl
  have h1 : Lir.semStep raw
      { mem, ctx, stack := { fn := l.decProc, label := 1, pos := 0, env := (({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0 } :: caller :: rest } =
      .next { mem, ctx, stack := { fn := l.decProc, label := 6, pos := 0, env := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (va := v) (vb := 1) hr.decProc decArr_b1 rfl rfl
      (by simp only [Lir.Arg.eval, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval])]
    rw [cond_tnz_one, decide_eq_true hodd]
    simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (vals := [0]) (ρ' := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0)
      (by simp [Lir.evalArgs, Lir.Arg.eval]) decArr_b6 (by simp [Lir.bindParams])]
    rfl
  have h2 : Lir.semStep raw
      { mem, ctx, stack := { fn := l.decProc, label := 6, pos := 0, env := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0 } :: caller :: rest } =
      .next { mem, ctx, stack := { fn := l.decProc, label := 10, pos := 0, env := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (va := 0) (vb := 0) hr.decProc decArr_b6 rfl rfl
      (by simp [Lir.Arg.eval]) (by simp [Lir.Arg.eval])]
    have hcond : Lir.Cond.holds .eq .w64 0 0 = true := by decide
    rw [hcond]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (vals := []) (ρ' := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0)
      (by simp [Lir.evalArgs]) decArr_b10 (by simp [Lir.bindParams])]
    rfl
  have h3 : Lir.semStep raw
      { mem, ctx, stack := { fn := l.decProc, label := 10, pos := 0, env := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0 } :: caller :: rest } =
      .next { mem, ctx, stack := { caller with dsts := [] } :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_ret_caller (vals := []) hr.decProc decArr_b10 rfl rfl
      (by simp [Lir.evalArgs]) (by simp [hcDsts, Lir.bindParams])
  exact .free h0 (.free h1 (.free h2 (.single h3)))

/-- Matched step for an inlined `inc dst x` site. -/
private theorem step_inc_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg} {wLit : Lir.Word}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] l.incWrapper [.v x, .imm wLit])
    (hcls : classify l B.body[fr₁.pos] = some (.inc dst x))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  have hxLt : (x : Nat) < freshBase F := by
    have h1 := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
    exact Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) h1
  cases hx₁ : fr₁.env[x]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, hx₁])
  | some vx =>
    have hx₂ : fr₂.env[x]? = some vx := by rw [← hagree x hxLt]; exact hx₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, tail, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ := hcp.stmt_split hposLt hcls
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hjbBody hcpNext
    have hb0 : (inlineFunc l F).blocks[fr₂.label]? = some {
        params := params, body := acc.reverse.toArray,
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨fr₂.label + 5, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
      simpa using hpre 0 (by decide)
    have hb1 : (inlineFunc l F).blocks[fr₂.label + 1]? = some {
        body := #[.assign baseTmp (.load .w32 .zero (cellAddr x 4))],
        term := .br .ult .w32 (.v baseTmp) (.imm (UInt64.ofNat (Rt.Rc.maxCount - 1)))
          ⟨fr₂.label + 2, []⟩ ⟨fr₂.label + 3, []⟩, cold := B.cold } := hpre 1 (by decide)
    have hb2 : (inlineFunc l F).blocks[fr₂.label + 2]? = some {
        body := #[.assign (baseTmp + 1) (.bin .add .w32 (.v baseTmp) (.imm 1)),
                  .store .w32 (cellAddr x 4) (.v (baseTmp + 1))],
        term := .jump ⟨fr₂.label + 5, []⟩, cold := B.cold } := hpre 2 (by decide)
    have hb3 : (inlineFunc l F).blocks[fr₂.label + 3]? = some {
        body := #[],
        term := .br .eq .w32 (.v baseTmp) (.imm (UInt64.ofNat (Rt.Rc.maxCount - 1)))
          ⟨fr₂.label + 4, []⟩ ⟨fr₂.label + 5, []⟩, cold := true } := hpre 3 (by decide)
    have hb4 : (inlineFunc l F).blocks[fr₂.label + 4]? = some {
        body := #[], term := .fail .heap, cold := true } := hpre 4 (by decide)
    have hjbSz : 0 < jb.body.size := by
      have := congrArg List.length hjbBody; simp at this; omega
    have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
      have : jb.body.toList[0]? = some (.assign dst (.arg (.imm 1))) := by rw [hjbBody]; simp
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbSz] at this; exact Option.some.inj this
    -- raw step 1: call incWrapper
    let wEnv : Lir.Env := (({} : Lir.Env).insert 0 vx).insert 1 wLit
    let wFr0 : Lir.Frame := { fn := l.incWrapper, label := 0, pos := 0, env := wEnv }
    let wFr1 : Lir.Frame := { fn := l.incWrapper, label := 0, pos := 1, env := wEnv }
    let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval, hx₁]; rfl)
        (by simp [Lir.enter, hr.incWrap, incrementWrapper, Lir.bindParams, wFr0, wEnv])
    -- raw step 2: incWrapper calls incProc
    let pEnv : Lir.Env := ({} : Lir.Env).insert 0 vx
    let pFr0 : Lir.Frame := { fn := l.incProc, label := 0, pos := 0, env := pEnv }
    have hraw2 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := pFr0 :: wFr1 :: c₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hr.incWrap (incWrap_b0 l.incProc)
        (by simp [wFr0]) rfl (by simp only [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
        (by simp [Lir.enter, hr.incProc, Rt.Rc.Procs.inc, Lir.bindParams, pFr0, pEnv])
    have hrawDoneEnv : ∀ (e : Lir.Env) (mem' : X86.Memory),
        Sem.Star (Lir.semStep raw) { mem := mem', ctx, stack := { fn := l.incProc, label := 5, pos := 0, env := e } :: wFr1 :: c₁' :: rest₁ } 0
          { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } := by
      intro e mem'
      have hpRet : Lir.semStep raw { mem := mem', ctx, stack := { fn := l.incProc, label := 5, pos := 0, env := e } :: wFr1 :: c₁' :: rest₁ } =
          .next { mem := mem', ctx, stack := { wFr1 with dsts := [] } :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.incProc inc_b5 rfl rfl
          (by simp [Lir.evalArgs]; rfl) (by simp [wFr1, Lir.bindParams])
      have hwRet : Lir.semStep raw { mem := mem', ctx, stack := { wFr1 with dsts := [] } :: c₁' :: rest₁ } =
          .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.incWrap (incWrap_b0 l.incProc)
          (by simp [wFr1]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) (by simp [c₁', Lir.bindParams])
      exact .free hpRet (.single hwRet)
    by_cases hodd : (vx &&& 1) ≠ 0
    · -- Immediate: both skip
      have hp0 : Lir.semStep raw { mem, ctx, stack := pFr0 :: wFr1 :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { pFr0 with label := 5, pos := 0 } :: wFr1 :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.incProc inc_b0 rfl rfl
          (by simp [Lir.Arg.eval, pFr0, pEnv]; rfl) (by simp [Lir.Arg.eval]; rfl)]
        rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) inc_b5 (by simp [Lir.bindParams]; rfl)]
        simp [pFr0]
      have hinl0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hF' hb0 (by simp [hInPos]) rfl (by simp [Lir.Arg.eval, hx₂]; rfl) (by simp [Lir.Arg.eval]; rfl)]
        rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
        have hle : decide (fr₂.label + 5 ≤ fr₂.label) = false := decide_eq_false (by simp)
        simp [hle]
      have hinl1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0 } :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := fr₂.env.insert dst 1 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
      exact .sync hraw1 (.charge hraw2 (.free hp0 (hrawDoneEnv pEnv mem))) hinl0 (.single hinl1) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdst₂) hrest,
          fun _ _ h => by cases h; rfl⟩
    · -- Heap pointer: load 32-bit count at [vx + 4]
      have hp0 : Lir.semStep raw { mem, ctx, stack := pFr0 :: wFr1 :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { pFr0 with label := 1, pos := 0 } :: wFr1 :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.incProc inc_b0 rfl rfl
          (by simp [Lir.Arg.eval, pFr0, pEnv]; rfl) (by simp [Lir.Arg.eval]; rfl)]
        rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) inc_b1 (by simp [Lir.bindParams]; rfl)]
        simp [pFr0]
      have haddr : Lir.Addr.eval pEnv ctx (cellAddr 0 4) = some (vx + Lir.dispWord 4) :=
        addr_cell pEnv ctx 0 vx 4 (by simp [pEnv])
      cases hload : Lir.loadWord mem .w32 .zero (vx + Lir.dispWord 4) with
      | none =>
        have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 1, pos := 0 } :: wFr1 :: c₁' :: rest₁ } = .stuck :=
          step_stmt_none hr.incProc inc_b1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddr, hload])
        exact .rawStuckWithin (c₁ := 2) (by omega)
          (.charge hraw1 (.charge hraw2 (.free hp0 (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
      | some rc =>
        -- raw loads rc in block 1
        let pEnv1 := pEnv.insert 1 rc
        have hp1s : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 1, pos := 0 } :: wFr1 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { pFr0 with label := 1, pos := 1, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hr.incProc inc_b1
            (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddr, hload, pEnv1])
        -- inl steps: b0 -> b1, load rc into baseTmp
        let env₂1 := fr₂.env.insert baseTmp rc
        have hinl0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hF' hb0 (by simp [hInPos]) rfl (by simp [Lir.Arg.eval, hx₂]; rfl) (by simp [Lir.Arg.eval]; rfl)]
          rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb1 (by simp [Lir.bindParams]; rfl)]
          have hle : decide (fr₂.label + 1 ≤ fr₂.label) = false := decide_eq_false (by simp)
          simp [hle]
        have haddr₂ : Lir.Addr.eval fr₂.env ctx (cellAddr x 4) = some (vx + Lir.dispWord 4) :=
          addr_cell fr₂.env ctx x vx 4 hx₂
        have hinl1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr₂, hload, env₂1])
        have hrcBound := w32_truncate_lt rc
        by_cases hstatic : 2 ^ 31 ≤ (X86.Width.w32.truncate rc).toNat
        · -- Static cell (rc >= 2^31): raw block 1 -> block 5; inl b1 -> b3 -> join
          have hslt : Lir.Cond.holds .slt .w32 rc 0 = true := by
            rw [w32_signedValue_lt_zero]; exact decide_eq_true hstatic
          have hult : Lir.Cond.holds .ult .w32 rc (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by
            rw [w32_ult_maxMinus1]; exact decide_eq_false (by omega)
          have heqMax : Lir.Cond.holds .eq .w32 rc (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by
            rw [w32_eq_maxMinus1]; exact decide_eq_false (by omega)
          have hp1b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 1, pos := 1, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with label := 5, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { pFr0 with label := 1, pos := 1, env := pEnv1 }) hr.incProc inc_b1
              (by simp) rfl (by simp [Lir.Arg.eval, pEnv1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [hslt]; simp only [↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) inc_b5 (by simp [Lir.bindParams]; rfl)]
            simp [pFr0]
          have hinl2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env₂1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb3 (by simp [Lir.bindParams]; rfl)]
            have hle : decide (fr₂.label + 3 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
            simp [hle]
          have hinl3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env₂1 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 }) hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env₂1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [heqMax]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
            have hle : decide (fr₂.label + 5 ≤ fr₂.label + 3) = false := decide_eq_false (by simp)
            simp [hle]
          have hinl4 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env₂1 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := env₂1.insert dst 1 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
          exact .sync hraw1 (.charge hraw2 (.free hp0 (.free hp1s (.free hp1b (hrawDoneEnv pEnv1 mem)))))
            hinl0 (.free hinl1 (.free hinl2 (.free hinl3 (.single hinl4)))) (by simp)
            ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge hTmpGe rc).insert_same dst 1) hdst₂) hrest,
              fun _ _ h => by cases h; rfl⟩
        · -- Dynamic cell (rc < 2^31)
          have hslt : Lir.Cond.holds .slt .w32 rc 0 = false := by
            rw [w32_signedValue_lt_zero]; exact decide_eq_false hstatic
          have hp1b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 1, pos := 1, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { pFr0 with label := 1, pos := 1, env := pEnv1 }) hr.incProc inc_b1
              (by simp) rfl (by simp [Lir.Arg.eval, pEnv1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [hslt]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) inc_b2 (by simp [Lir.bindParams]; rfl)]
            simp [pFr0]
          by_cases hmax : (X86.Width.w32.truncate rc).toNat = 2 ^ 31 - 1
          · -- Overflow: both fail .heap
            have heqMax : Lir.Cond.holds .eq .w32 rc (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true := by
              rw [w32_eq_maxMinus1]; exact decide_eq_true hmax
            have hult : Lir.Cond.holds .ult .w32 rc (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by
              rw [w32_ult_maxMinus1]; exact decide_eq_false (by omega)
            have hp2 : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with label := 4, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { pFr0 with label := 2, pos := 0, env := pEnv1 }) hr.incProc inc_b2
                rfl rfl (by simp [Lir.Arg.eval, pEnv1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
              rw [heqMax]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) inc_b4 (by simp [Lir.bindParams]; rfl)]
              simp [pFr0]
            have hpFail : Sem.Final (Lir.semStep raw
                { mem, ctx, stack := { pFr0 with label := 4, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ })
                (.resource .heap) := by
              rw [Lir.semStep, Lir.step_fail hr.incProc inc_b4 rfl rfl]; exact .fail
            have hinl2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env₂1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
              rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb3 (by simp [Lir.bindParams]; rfl)]
              have hle : decide (fr₂.label + 3 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
              simp [hle]
            have hinl3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env₂1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 }) hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env₂1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
              rw [heqMax]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb4 (by simp [Lir.bindParams]; rfl)]
              have hle : decide (fr₂.label + 4 ≤ fr₂.label + 3) = false := decide_eq_false (by simp)
              simp [hle]
            have hinlFail : Sem.Final (Lir.semStep inl
                { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env₂1 } :: rest₂ })
                (.resource .heap) := by
              rw [Lir.semStep, Lir.step_fail (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := env₂1 }) hF' hb4 rfl rfl]; exact .fail
            exact .sameOom (c₁ := 2) (by omega)
              (.charge hraw1 (.charge hraw2 (.free hp0 (.free hp1s (.free hp1b (.free hp2 (.final hpFail)))))))
              (.free hinl0 (.free hinl1 (.free hinl2 (.free hinl3 (.final hinlFail)))))
          · -- Normal increment (rc < 2^31 - 1)
            have hult : Lir.Cond.holds .ult .w32 rc (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true := by
              rw [w32_ult_maxMinus1]; exact decide_eq_true (by omega)
            have heqMax : Lir.Cond.holds .eq .w32 rc (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by
              rw [w32_eq_maxMinus1]; exact decide_eq_false hmax
            let rc' := X86.Width.w32.truncate (rc + 1)
            have hp2 : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with label := 3, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { pFr0 with label := 2, pos := 0, env := pEnv1 }) hr.incProc inc_b2
                rfl rfl (by simp [Lir.Arg.eval, pEnv1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
              rw [heqMax]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) inc_b3 (by simp [Lir.bindParams]; rfl)]
              simp [pFr0]
            let pEnv2 := pEnv1.insert 2 rc'
            have hp3a : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 3, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with label := 3, pos := 1, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hr.incProc inc_b3
                (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, pEnv1, pEnv2, rc'])
            have haddrP2 : Lir.Addr.eval pEnv2 ctx (cellAddr 0 4) = some (vx + Lir.dispWord 4) :=
              addr_cell pEnv2 ctx 0 vx 4 (by simp only [pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
            cases hstore : mem.write? .w32 (vx + Lir.dispWord 4) rc' with
            | error _ =>
              have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 3, pos := 1, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } = .stuck :=
                step_stmt_none hr.incProc inc_b3 (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, haddrP2, Lir.Arg.eval, pEnv2, hstore])
              exact .rawStuckWithin (c₁ := 2) (by omega)
                (.charge hraw1 (.charge hraw2 (.free hp0 (.free hp1s (.free hp1b (.free hp2 (.free hp3a
                  (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))))
            | ok mem' =>
              have hp3b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 3, pos := 1, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } =
                  .next { mem := mem', ctx, stack := { pFr0 with label := 3, pos := 2, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hr.incProc inc_b3
                  (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrP2, Lir.Arg.eval, pEnv2, hstore])
              have hp3j : Lir.semStep raw { mem := mem', ctx, stack := { pFr0 with label := 3, pos := 2, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } =
                  .next { mem := mem', ctx, stack := { pFr0 with label := 5, pos := 0, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                rw [step_jump_ok (fr := { pFr0 with label := 3, pos := 2, env := pEnv2 }) hr.incProc inc_b3
                  (by simp) rfl (by simp [Lir.evalArgs]; rfl) inc_b5
                  (by simp [Lir.bindParams]; rfl)]
                simp [pFr0]
              -- inl: b1 -> b2, add 1, store, jump join, assign dst 1
              let env₂2 := env₂1.insert (baseTmp + 1) rc'
              have hxNe1 : baseTmp ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hxLt hTmpGe)
              have hxNe2 : baseTmp + 1 ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hxLt (Nat.le_trans hTmpGe (Nat.le_succ _)))
              have haddrI2 : Lir.Addr.eval env₂2 ctx (cellAddr x 4) = some (vx + Lir.dispWord 4) :=
                addr_cell env₂2 ctx x vx 4 (by simp [env₂2, env₂1, Lir.env_insert_ne _ _ hxNe2, Lir.env_insert_ne _ _ hxNe1, hx₂])
              have hinl2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env₂1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env₂1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                rw [hult]; simp only [↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb2 (by simp [Lir.bindParams]; rfl)]
                have hle : decide (fr₂.label + 2 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
                simp [hle]
              have hinl3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env₂1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env₂2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hb2 (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, env₂1, env₂2, rc'])
              have hinl3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env₂2 } :: rest₂ } =
                  .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env₂2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hb2 (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, haddrI2, Lir.Arg.eval, env₂2, hstore])
              have hinl3j : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env₂2 } :: rest₂ } =
                  .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env₂2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [step_jump_ok (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := env₂2 }) hF' hb2 (by simp) rfl (by simp [Lir.evalArgs]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
                have hle : decide (fr₂.label + 5 ≤ fr₂.label + 2) = false := decide_eq_false (by simp)
                simp [hle]
              have hinl4 : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env₂2 } :: rest₂ } =
                  .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := env₂2.insert dst 1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
              have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst 1) (env₂2.insert dst 1) :=
                ((hagree.insert_ge hTmpGe rc).insert_ge (by have := hTmpGe; omega) rc').insert_same dst 1
              exact .sync hraw1
                (.charge hraw2 (.free hp0 (.free hp1s (.free hp1b (.free hp2 (.free hp3a (.free hp3b (.free hp3j (hrawDoneEnv pEnv2 mem')))))))))
                hinl0 (.free hinl1 (.free hinl2 (.free hinl3a (.free hinl3b (.free hinl3j (.single hinl4))))))
                (by simp)
                ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

/-- Matched step for an inlined `dec dst x` site (against unified `Gen.decArr`). -/
private theorem step_dec_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] l.decWrapper [.v x])
    (hcls : classify l B.body[fr₁.pos] = some (.dec dst x))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  have hxLt : (x : Nat) < freshBase F := by
    have h1 := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
    exact Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) h1
  cases hx₁ : fr₁.env[x]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, hx₁])
  | some vx =>
    have hx₂ : fr₂.env[x]? = some vx := by rw [← hagree x hxLt]; exact hx₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, tail, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ := hcp.stmt_split hposLt hcls
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hjbBody hcpNext
    have hb0 : (inlineFunc l F).blocks[fr₂.label]? = some {
        params := params, body := acc.reverse.toArray,
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨fr₂.label + 5, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
      simpa using hpre 0 (by decide)
    have hb1 : (inlineFunc l F).blocks[fr₂.label + 1]? = some {
        body := #[.assign baseTmp (.load .w32 .zero (cellAddr x 4))],
        term := .br .eq .w32 (.v baseTmp) (.imm 0) ⟨fr₂.label + 2, []⟩ ⟨fr₂.label + 3, []⟩, cold := B.cold } :=
      hpre 1 (by decide)
    have hb2 : (inlineFunc l F).blocks[fr₂.label + 2]? = some {
        body := #[.call [] l.decProc [.v x]], term := .jump ⟨fr₂.label + 5, []⟩, cold := B.cold } :=
      hpre 2 (by decide)
    have hb3 : (inlineFunc l F).blocks[fr₂.label + 3]? = some {
        body := #[], term := .br .slt .w32 (.v baseTmp) (.imm 0) ⟨fr₂.label + 5, []⟩ ⟨fr₂.label + 4, []⟩, cold := B.cold } :=
      hpre 3 (by decide)
    have hb4 : (inlineFunc l F).blocks[fr₂.label + 4]? = some {
        body := #[.assign (baseTmp + 1) (.bin .sub .w32 (.v baseTmp) (.imm 1)),
                  .store .w32 (cellAddr x 4) (.v (baseTmp + 1))],
        term := .jump ⟨fr₂.label + 5, []⟩, cold := B.cold } := hpre 4 (by decide)
    have hjbSz : 0 < jb.body.size := by
      have := congrArg List.length hjbBody; simp at this; omega
    have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
      have : jb.body.toList[0]? = some (.assign dst (.arg (.imm 1))) := by rw [hjbBody]; simp
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbSz] at this; exact Option.some.inj this
    have hjb0? : jb.body[0]? = some (.assign dst (.arg (.imm 1))) := by
      rw [Array.getElem?_eq_getElem hjbSz, hjb0]
    -- raw step 1 & 2: call decWrapper, call Gen.decArr
    let wEnv : Lir.Env := ({} : Lir.Env).insert 0 vx
    let wFr0 : Lir.Frame := { fn := l.decWrapper, label := 0, pos := 0, env := wEnv }
    let wFr1 : Lir.Frame := { fn := l.decWrapper, label := 0, pos := 1, env := wEnv }
    let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    let pEnv0 : Lir.Env := ({} : Lir.Env).insert 0 vx
    let pFr0 : Lir.Frame := { fn := l.decProc, label := 0, pos := 0, env := pEnv0 }
    have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval, hx₁]; rfl)
        (by simp [Lir.enter, hr.decWrap, decrementWrapper, Lir.bindParams, wFr0, wEnv])
    have hraw2 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := pFr0 :: wFr1 :: c₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hr.decWrap (decWrap_b0 l.decProc)
        (by simp [wFr0]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv]; rfl)
        (by simp [Lir.enter, hr.decProc, Rt.Rc.Gen.decArr, Lir.bindParams, pFr0, pEnv0])
    have hrawExit6 : ∀ (e : Lir.Env) (mem' : X86.Memory),
        e[8]? = some 0 →
        Sem.Star (Lir.semStep raw) { mem := mem', ctx, stack := { fn := l.decProc, label := 6, pos := 0, env := e } :: wFr1 :: c₁' :: rest₁ } 0
          { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } := by
      intro e mem' he8
      have h6 : Lir.semStep raw { mem := mem', ctx, stack := { fn := l.decProc, label := 6, pos := 0, env := e } :: wFr1 :: c₁' :: rest₁ } =
          .next { mem := mem', ctx, stack := { fn := l.decProc, label := 10, pos := 0, env := e } :: wFr1 :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.decProc decArr_b6 rfl rfl
          (by simp [Lir.Arg.eval, he8]; rfl) (by simp [Lir.Arg.eval]; rfl)]
        have hcond : Lir.Cond.holds .eq .w64 0 0 = true := by decide
        rw [hcond]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) decArr_b10 (by simp [Lir.bindParams]; rfl)]
        rfl
      have h10 : Lir.semStep raw { mem := mem', ctx, stack := { fn := l.decProc, label := 10, pos := 0, env := e } :: wFr1 :: c₁' :: rest₁ } =
          .next { mem := mem', ctx, stack := { wFr1 with dsts := [] } :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.decProc decArr_b10 rfl rfl
          (by simp [Lir.evalArgs]; rfl) (by simp [wFr1, Lir.bindParams])
      have hw : Lir.semStep raw { mem := mem', ctx, stack := { wFr1 with dsts := [] } :: c₁' :: rest₁ } =
          .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.decWrap (decWrap_b0 l.decProc)
          (by simp [wFr1]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) (by simp [c₁', Lir.bindParams])
      exact .free h6 (.free h10 (.single hw))
    by_cases hodd : (vx &&& 1) ≠ 0
    · -- Immediate: both skip
      have hdec := decArr_imm_star hr (mem := mem) (ctx := ctx) (caller := wFr1) (rest := c₁' :: rest₁) hodd rfl
      have hw : Lir.semStep raw { mem, ctx, stack := { wFr1 with dsts := [] } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.decWrap (decWrap_b0 l.decProc)
          (by simp [wFr1]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) (by simp [c₁', Lir.bindParams])
      have hinl0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hF' hb0 (by simp [hInPos]) rfl (by simp [Lir.Arg.eval, hx₂]; rfl) (by simp [Lir.Arg.eval]; rfl)]
        rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
        have hle : decide (fr₂.label + 5 ≤ fr₂.label) = false := decide_eq_false (by simp)
        simp [hle]
      have hinl1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0 } :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := fr₂.env.insert dst 1 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
      exact .sync hraw1 (.charge hraw2 (hdec.trans (.single hw))) hinl0 (.single hinl1) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdst₂) hrest,
          fun _ _ h => by cases h; rfl⟩
    · -- Heap pointer
      let pEnv1 := (pEnv0.insert 1 vx).insert 2 0
      have hp0 : Lir.semStep raw { mem, ctx, stack := pFr0 :: wFr1 :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [step_jump_ok hr.decProc decArr_b0 rfl rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, pFr0, pEnv0]; rfl)
          decArr_b1 (by simp [Lir.bindParams]; rfl)]
        simp [pFr0, pEnv1]
      have hp1 : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.decProc decArr_b1 rfl rfl
          (by simp only [Lir.Arg.eval, pEnv1, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval]; rfl)]
        rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) decArr_b2 (by simp [Lir.bindParams]; rfl)]
        simp [pFr0]
      have haddrP : Lir.Addr.eval pEnv1 ctx (cellAddr 1 4) = some (vx + Lir.dispWord 4) :=
        addr_cell pEnv1 ctx 1 vx 4 (by simp only [pEnv1, Lir.env_insert_get]; rfl)
      cases hload : Lir.loadWord mem .w32 .zero (vx + Lir.dispWord 4) with
      | none =>
        have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } = .stuck :=
          step_stmt_none hr.decProc decArr_b2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrP, hload])
        exact .rawStuckWithin (c₁ := 2) (by omega)
          (.charge hraw1 (.charge hraw2 (.free hp0 (.free hp1 (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
      | some rc =>
        let pEnv2 := pEnv1.insert 3 rc
        let env₂1 := fr₂.env.insert baseTmp rc
        have hinl0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hF' hb0 (by simp [hInPos]) rfl (by simp [Lir.Arg.eval, hx₂]; rfl) (by simp [Lir.Arg.eval]; rfl)]
          rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb1 (by simp [Lir.bindParams]; rfl)]
          have hle : decide (fr₂.label + 1 ≤ fr₂.label) = false := decide_eq_false (by simp)
          simp [hle]
        have haddrI : Lir.Addr.eval fr₂.env ctx (cellAddr x 4) = some (vx + Lir.dispWord 4) :=
          addr_cell fr₂.env ctx x vx 4 hx₂
        have hinl1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrI, hload, env₂1])
        by_cases hzero : (X86.Width.w32.truncate rc).toNat = 0
        · -- rc == 0: inl calls l.decProc (`Gen.decArr`), matching raw's `pFr0`!
          have heq0 : Lir.Cond.holds .eq .w32 rc 0 = true := by
            rw [w32_eq_zero]; exact decide_eq_true hzero
          have hinl2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env₂1 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env₂1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [heq0]; simp only [↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb2 (by simp [Lir.bindParams]; rfl)]
            have hle : decide (fr₂.label + 2 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
            simp [hle]
          have hxNe : baseTmp ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hxLt hTmpGe)
          have hinlCall : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env₂1 } :: rest₂ } =
              .next { mem, ctx, stack := pFr0 :: { fr₂ with label := fr₂.label + 2, pos := 1, env := env₂1, dsts := [] } :: rest₂ } true := by
            apply Lir.semStep_next.mpr
            exact Lir.step_call (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := env₂1 }) hF' hb2 (by simp) rfl
              (by simp [Lir.evalArgs, Lir.Arg.eval, env₂1, Lir.env_insert_ne _ _ hxNe, hx₂]; rfl)
              (by dsimp only [inl]; simp [Lir.enter, inlineProgram_decProc l raw hr, Rt.Rc.Gen.decArr, Lir.bindParams, pFr0, pEnv0])
          exact .sync hraw1 (.single hraw2) hinl0 (.free hinl1 (.free hinl2 (.single hinlCall))) (by simp)
            ⟨rfl, rfl, .cons (.runtime (by dsimp only [pFr0, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
              (.consDecSlow ⟨rfl, rfl, rfl, rfl⟩ hlt hfn hF rfl rfl ⟨rfl, rfl⟩ hb2
                ⟨jb, hjbGet, hjbParams, hjbSz, hjb0?⟩ hcpNext (hagree.insert_ge hTmpGe rc) hrest),
              fun _ _ h => by cases h; rfl⟩
        · -- rc != 0: raw loads rc in block 2
          have heq0 : Lir.Cond.holds .eq .w32 rc 0 = false := by
            rw [w32_eq_zero]; exact decide_eq_false hzero
          have hp2s : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hr.decProc decArr_b2
              (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrP, hload, pEnv2])
          have hinl2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env₂1 }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env₂1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [heq0]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb3 (by simp [Lir.bindParams]; rfl)]
            have hle : decide (fr₂.label + 3 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
            simp [hle]
          by_cases hstatic : 2 ^ 31 ≤ (X86.Width.w32.truncate rc).toNat
          · -- Static: both skip to exit
            have hslt : Lir.Cond.holds .slt .w32 rc 0 = true := by
              rw [w32_signedValue_lt_zero]; exact decide_eq_true hstatic
            have hp2b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with label := 6, pos := 0, env := pEnv2.insert 8 0 } :: wFr1 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { pFr0 with label := 2, pos := 1, env := pEnv2 }) hr.decProc decArr_b2
                (by simp) rfl (by simp [Lir.Arg.eval, pEnv2]; rfl) (by simp [Lir.Arg.eval]; rfl)]
              rw [hslt]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv2, pEnv1, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                decArr_b6 (by simp [Lir.bindParams]; rfl)]
              simp [pFr0]
            have hinl3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env₂1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 }) hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env₂1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
              rw [hslt]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
              have hle : decide (fr₂.label + 5 ≤ fr₂.label + 3) = false := decide_eq_false (by simp)
              simp [hle]
            have hinl4 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env₂1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := env₂1.insert dst 1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
            exact .sync hraw1 (.charge hraw2 (.free hp0 (.free hp1 (.free hp2s (.free hp2b (hrawExit6 _ mem (by simp)))))))
              hinl0 (.free hinl1 (.free hinl2 (.free hinl3 (.single hinl4)))) (by simp)
              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge hTmpGe rc).insert_same dst 1) hdst₂) hrest,
                fun _ _ h => by cases h; rfl⟩
          · -- Shared (0 < rc < 2^31): decrement by 1 and store
            have hslt : Lir.Cond.holds .slt .w32 rc 0 = false := by
              rw [w32_signedValue_lt_zero]; exact decide_eq_false hstatic
            let rc' := X86.Width.w32.truncate (rc - 1)
            have hp2b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with label := 3, pos := 0, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { pFr0 with label := 2, pos := 1, env := pEnv2 }) hr.decProc decArr_b2
                (by simp) rfl (by simp [Lir.Arg.eval, pEnv2]; rfl) (by simp [Lir.Arg.eval]; rfl)]
              rw [hslt]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) decArr_b3 (by simp [Lir.bindParams]; rfl)]
              simp [pFr0]
            have hp3 : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 3, pos := 0, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with label := 4, pos := 0, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { pFr0 with label := 3, pos := 0, env := pEnv2 }) hr.decProc decArr_b3
                rfl rfl (by simp [Lir.Arg.eval, pEnv2]; rfl) (by simp [Lir.Arg.eval]; rfl)]
              rw [heq0]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) decArr_b4 (by simp [Lir.bindParams]; rfl)]
              simp [pFr0]
            let pEnv3 := pEnv2.insert 4 rc'
            have hp4a : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 4, pos := 0, env := pEnv2 } :: wFr1 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with label := 4, pos := 1, env := pEnv3 } :: wFr1 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hr.decProc decArr_b4
                (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, pEnv2, pEnv3, rc'])
            have haddrP3 : Lir.Addr.eval pEnv3 ctx (cellAddr 1 4) = some (vx + Lir.dispWord 4) :=
              addr_cell pEnv3 ctx 1 vx 4 (by simp only [pEnv3, pEnv2, pEnv1, Lir.env_insert_get]; rfl)
            cases hstore : mem.write? .w32 (vx + Lir.dispWord 4) rc' with
            | error _ =>
              have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 4, pos := 1, env := pEnv3 } :: wFr1 :: c₁' :: rest₁ } = .stuck :=
                step_stmt_none hr.decProc decArr_b4 (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, haddrP3, Lir.Arg.eval, pEnv3, hstore])
              exact .rawStuckWithin (c₁ := 2) (by omega)
                (.charge hraw1 (.charge hraw2 (.free hp0 (.free hp1 (.free hp2s (.free hp2b (.free hp3 (.free hp4a
                  (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))
            | ok mem' =>
              have hp4b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 4, pos := 1, env := pEnv3 } :: wFr1 :: c₁' :: rest₁ } =
                  .next { mem := mem', ctx, stack := { pFr0 with label := 4, pos := 2, env := pEnv3 } :: wFr1 :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hr.decProc decArr_b4
                  (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrP3, Lir.Arg.eval, pEnv3, hstore])
              have hp4j : Lir.semStep raw { mem := mem', ctx, stack := { pFr0 with label := 4, pos := 2, env := pEnv3 } :: wFr1 :: c₁' :: rest₁ } =
                  .next { mem := mem', ctx, stack := { pFr0 with label := 6, pos := 0, env := pEnv3.insert 8 0 } :: wFr1 :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                rw [step_jump_ok (fr := { pFr0 with label := 4, pos := 2, env := pEnv3 }) hr.decProc decArr_b4
                  (by simp) rfl (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv3, pEnv2, pEnv1, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                  decArr_b6 (by simp [Lir.bindParams]; rfl)]
                simp [pFr0]
              let env₂2 := env₂1.insert (baseTmp + 1) rc'
              have hxNe1 : baseTmp ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hxLt hTmpGe)
              have hxNe2 : baseTmp + 1 ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hxLt (Nat.le_trans hTmpGe (Nat.le_succ _)))
              have haddrI2 : Lir.Addr.eval env₂2 ctx (cellAddr x 4) = some (vx + Lir.dispWord 4) :=
                addr_cell env₂2 ctx x vx 4 (by simp [env₂2, env₂1, Lir.env_insert_ne _ _ hxNe2, Lir.env_insert_ne _ _ hxNe1, hx₂])
              have hinl3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env₂1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env₂1 }) hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env₂1]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                rw [hslt]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb4 (by simp [Lir.bindParams]; rfl)]
                have hle : decide (fr₂.label + 4 ≤ fr₂.label + 3) = false := decide_eq_false (by simp)
                simp [hle]
              have hinl4a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env₂1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 1, env := env₂2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hb4 (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, env₂1, env₂2, rc'])
              have hinl4b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 1, env := env₂2 } :: rest₂ } =
                  .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 2, env := env₂2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hb4 (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, haddrI2, Lir.Arg.eval, env₂2, hstore])
              have hinl4j : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 2, env := env₂2 } :: rest₂ } =
                  .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env₂2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [step_jump_ok (fr := { fr₂ with label := fr₂.label + 4, pos := 2, env := env₂2 }) hF' hb4 (by simp) rfl (by simp [Lir.evalArgs]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
                have hle : decide (fr₂.label + 5 ≤ fr₂.label + 4) = false := decide_eq_false (by simp)
                simp [hle]
              have hinl5 : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env₂2 } :: rest₂ } =
                  .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := env₂2.insert dst 1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
              have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst 1) (env₂2.insert dst 1) :=
                ((hagree.insert_ge hTmpGe rc).insert_ge (by have := hTmpGe; omega) rc').insert_same dst 1
              exact .sync hraw1
                (.charge hraw2 (.free hp0 (.free hp1 (.free hp2s (.free hp2b (.free hp3 (.free hp4a (.free hp4b (.free hp4j (hrawExit6 _ mem' (by simp)))))))))))
                hinl0 (.free hinl1 (.free hinl2 (.free hinl3 (.free hinl4a (.free hinl4b (.free hinl4j (.single hinl5)))))))
                (by simp)
                ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

/-- Matched step for an inlined `arrEmpty dst cap` site. -/
private theorem step_arrEmpty_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst : Lir.VReg} {cap : Lir.Arg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 0) [cap])
    (hcls : classify l B.body[fr₁.pos] = some (.arrEmpty dst cap))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  have hcapLt : argMax cap 0 < freshBase F := by
    have h1 := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
    exact Nat.lt_of_le_of_lt (by cases cap with | imm _ => exact Nat.zero_le _ | v y => exact mem_le_argsMax List.mem_cons_self) h1
  have hcapEq : cap.eval fr₁.env = cap.eval fr₂.env := hagree.arg_eval hcapLt
  cases hcap : cap.eval fr₁.env with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, hcap])
  | some vCap =>
    have hcap₂ : cap.eval fr₂.env = some vCap := hcapEq.symm.trans hcap
    obtain ⟨⟨baseTmp, blk, hTmpGe, hblk, hsz, hs0, hs1⟩, hcpNext⟩ := hcp.stmt_arrEmpty hposLt hcls
    have hs0' : blk.body[fr₂.pos] = .assign baseTmp (.arg cap) := by
      rw [Array.getElem?_eq_getElem (by omega)] at hs0; exact Option.some.inj hs0
    have hs1' : blk.body[fr₂.pos + 1] = .assign dst (.arg (.imm 1)) := by
      rw [Array.getElem?_eq_getElem hsz] at hs1; exact Option.some.inj hs1
    let wFr : Lir.Frame := { fn := arrOpWrapperId l 0, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 vCap }
    let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr :: c₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, hcap]; rfl)
        (by simp [Lir.enter, hr.wrapEmpty, wrapEmpty, Lir.bindParams, wFr])
    have hraw2 : Lir.semStep raw { mem, ctx, stack := wFr :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_ret_caller hr.wrapEmpty wrapEmpty_b0 rfl rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) (by simp [c₁', Lir.bindParams])
    have hinl1 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
        .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := fr₂.env.insert baseTmp vCap } :: rest₂ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hF' hblk (by omega) hs0' rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, hcap₂])
    have hinl2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := fr₂.env.insert baseTmp vCap } :: rest₂ } =
        .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := (fr₂.env.insert baseTmp vCap).insert dst 1 } :: rest₂ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hF' hblk hsz hs1' rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
    exact .sync hraw1 (.single hraw2) hinl1 (.single hinl2) (by simp)
      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge hTmpGe vCap).insert_same dst 1) hdst₂) hrest,
        fun _ _ h => by cases h; rfl⟩

/-- Matched step for an inlined `arrSize dst arr` site. -/
private theorem step_arrSize_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 2) [.v arr])
    (hcls : classify l B.body[fr₁.pos] = some (.arrSize dst arr))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  have harrLt : (arr : Nat) < freshBase F := by
    have h1 := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
    exact Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) h1
  cases harr₁ : fr₁.env[arr]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ := hcp.stmt_split hposLt hcls
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
    have hb0 : (inlineFunc l F).blocks[fr₂.label]? = some {
        params := params, body := acc.reverse.toArray,
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨fr₂.label + 2, [.imm 1]⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
      simpa using hpre 0 (by decide)
    have hb1 : (inlineFunc l F).blocks[fr₂.label + 1]? = some {
        body := #[.assign baseTmp (.load .w64 .zero (cellAddr arr 8)),
                  .assign (baseTmp + 1) (.bin .shl .w64 (.v baseTmp) (.imm 1)),
                  .assign (baseTmp + 2) (.bin .or .w64 (.v (baseTmp + 1)) (.imm 1))],
        term := .jump ⟨fr₂.label + 2, [.v (baseTmp + 2)]⟩, cold := B.cold } := hpre 1 (by decide)
    let wEnv : Lir.Env := ({} : Lir.Env).insert 0 vArr
    let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 2, label := 0, pos := 0, env := wEnv }
    let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval, harr₁]; rfl)
        (by simp [Lir.enter, hr.wrapSize, wrapSize, Lir.bindParams, wFr0, wEnv])
    by_cases hodd : (vArr &&& 1) ≠ 0
    · -- Empty array immediate: returns 1
      have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.wrapSize (wrapSize_b0 (wrapperFns l)) rfl rfl
          (by simp [Lir.Arg.eval, wFr0, wEnv]; rfl) (by simp [Lir.Arg.eval]; rfl)]
        rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (wrapSize_b1 (wrapperFns l)) (by simp [Lir.bindParams]; rfl)]
        simp [wFr0]
      have hw1 : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.wrapSize (wrapSize_b1 (wrapperFns l)) rfl rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) (by simp [c₁', Lir.bindParams])
      have hinl0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := fr₂.env.insert dst 1 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hF' hb0 (by simp [hInPos]) rfl (by simp [Lir.Arg.eval, harr₂]; rfl) (by simp [Lir.Arg.eval]; rfl)]
        rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
        have hle : decide (fr₂.label + 2 ≤ fr₂.label) = false := decide_eq_false (by simp)
        simp [hle]
      exact .sync hraw1 (.free hw0 (.single hw1)) hinl0 (.refl _) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdst₂) hrest,
          fun _ _ h => by cases h; rfl⟩
    · -- Non-empty array: load64 [vArr + 8], retag (sz <<< 1) ||| 1
      have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.wrapSize (wrapSize_b0 (wrapperFns l)) rfl rfl
          (by simp [Lir.Arg.eval, wFr0, wEnv]; rfl) (by simp [Lir.Arg.eval]; rfl)]
        rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (wrapSize_b2 (wrapperFns l)) (by simp [Lir.bindParams]; rfl)]
        simp [wFr0]
      let sFr0 : Lir.Frame := { fn := (wrapperFns l).size, label := 0, pos := 0, env := wEnv }
      let wFr2 : Lir.Frame := { wFr0 with label := 2, pos := 1, dsts := [1] }
      have hwCall : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := sFr0 :: wFr2 :: c₁' :: rest₁ } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call hr.wrapSize (wrapSize_b2 (wrapperFns l))
          (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv]; rfl)
          (by simp [Lir.enter, hr.opsSize, Ops.size, Lir.bindParams, sFr0, wEnv])
      have haddrS : Lir.Addr.eval wEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
        addr_cell wEnv ctx 0 vArr 8 (by simp [wEnv])
      cases hload : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
      | none =>
        have hstk : Lir.step raw { mem, ctx, stack := sFr0 :: wFr2 :: c₁' :: rest₁ } = .stuck :=
          step_stmt_none hr.opsSize opsSize_b0 (by simp [sFr0]) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, sFr0, haddrS, hload])
        exact .rawStuckWithin (c₁ := 2) (by omega)
          (.charge hraw1 (.free hw0 (.charge hwCall (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
      | some sz =>
        let sz1 : Lir.Word := sz <<< 1
        let szTag : Lir.Word := sz1 ||| 1
        have hsLoad : Lir.semStep raw { mem, ctx, stack := sFr0 :: wFr2 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { sFr0 with pos := 1, env := wEnv.insert 1 sz } :: wFr2 :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hr.opsSize opsSize_b0 (by simp [sFr0]) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrS, hload, sFr0])
        have hsRet : Lir.semStep raw { mem, ctx, stack := { sFr0 with pos := 1, env := wEnv.insert 1 sz } :: wFr2 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr2 with env := wEnv.insert 1 sz, dsts := [] } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_ret_caller hr.opsSize opsSize_b0 (by simp) rfl
            (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) (by simp [wFr2, wFr0, Lir.bindParams])
        have hwShl : Lir.semStep raw { mem, ctx, stack := { wFr2 with env := wEnv.insert 1 sz, dsts := [] } :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr2 with pos := 2, env := (wEnv.insert 1 sz).insert 2 sz1, dsts := [] } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hr.wrapSize (wrapSize_b2 (wrapperFns l))
            (by simp [wFr2]) rfl rfl (by simp [wFr2, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, sz1]; rfl)
        have hwOr : Lir.semStep raw { mem, ctx, stack := { wFr2 with pos := 2, env := (wEnv.insert 1 sz).insert 2 sz1, dsts := [] } :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr2 with pos := 3, env := ((wEnv.insert 1 sz).insert 2 sz1).insert 3 szTag, dsts := [] } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hr.wrapSize (wrapSize_b2 (wrapperFns l))
            (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, szTag])
        have hwRet : Lir.semStep raw { mem, ctx, stack := { wFr2 with pos := 3, env := ((wEnv.insert 1 sz).insert 2 sz1).insert 3 szTag, dsts := [] } :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst szTag, dsts := [] } :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_ret_caller hr.wrapSize (wrapSize_b2 (wrapperFns l))
            (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) (by simp [c₁', Lir.bindParams])
        -- inl steps
        let e1 := fr₂.env.insert baseTmp sz
        let e2 := e1.insert (baseTmp + 1) sz1
        let e3 := e2.insert (baseTmp + 2) szTag
        have haddrI : Lir.Addr.eval fr₂.env ctx (cellAddr arr 8) = some (vArr + Lir.dispWord 8) :=
          addr_cell fr₂.env ctx arr vArr 8 harr₂
        have hinl0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hF' hb0 (by simp [hInPos]) rfl (by simp [Lir.Arg.eval, harr₂]; rfl) (by simp [Lir.Arg.eval]; rfl)]
          rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb1 (by simp [Lir.bindParams]; rfl)]
          have hle : decide (fr₂.label + 1 ≤ fr₂.label) = false := decide_eq_false (by simp)
          simp [hle]
        have hinl1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrI, hload, e1])
        have hinl2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e1, e2, sz1]; rfl)
        have hinl3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e2, e3, szTag])
        have hinl4 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e3.insert dst szTag } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [step_jump_ok (fr := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 }) hF' hb1 (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, e3]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
          have hle : decide (fr₂.label + 2 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
          simp [hle]
        have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst szTag) (e3.insert dst szTag) :=
          (((hagree.insert_ge hTmpGe sz).insert_ge (by have := hTmpGe; omega) sz1).insert_ge
            (by have := hTmpGe; omega) szTag).insert_same dst szTag
        exact .sync hraw1 (.free hw0 (.charge hwCall (.free hsLoad (.free hsRet (.free hwShl (.free hwOr (.single hwRet)))))))
          hinl0 (.free hinl1 (.free hinl2 (.free hinl3 (.single hinl4)))) (by simp)
          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

/-- Matched step for an inlined bounds-checked `arrGet dst arr idx` site. -/
private theorem step_arrGet_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {idx : Lir.Arg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 3) [.v arr, idx])
    (hcls : classify l B.body[fr₁.pos] = some (.arrGet dst arr idx))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
  have harrLt : (arr : Nat) < freshBase F :=
    Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargsLt
  have hidxLt : argMax idx 0 < freshBase F :=
    Nat.lt_of_le_of_lt (by cases idx with | imm _ => exact Nat.zero_le _ | v y => exact mem_le_argsMax (List.mem_cons_of_mem _ List.mem_cons_self)) hargsLt
  cases harr₁ : fr₁.env[arr]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    cases hidx₁ : idx.eval fr₁.env with
    | none =>
      exact .rawStuck (by unfold Lir.step; simp only [hF, hcp.hB, hposLt, hstmt, ↓reduceDIte, Lir.evalArgs, List.mapM_cons, List.mapM_nil, Lir.Arg.eval_v, harr₁, hidx₁]; rfl)
    | some vIdx =>
      have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
      have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
      obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ := hcp.stmt_split hposLt hcls
      simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
      have hb0 : (inlineFunc l F).blocks[fr₂.label]? = some {
          params := params,
          body := (Lir.Stmt.assign baseTmp (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray,
          term := .br .tnz .w64 (.v arr) (.imm 1) ⟨fr₂.label + 3, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
        simpa using hpre 0 (by decide)
      have hb1 : (inlineFunc l F).blocks[fr₂.label + 1]? = some {
          body := #[.assign (baseTmp + 1) (.load .w64 .zero (cellAddr arr 8))],
          term := .br .ult .w64 (.v baseTmp) (.v (baseTmp + 1)) ⟨fr₂.label + 2, []⟩ ⟨fr₂.label + 3, []⟩, cold := B.cold } :=
        hpre 1 (by decide)
      have hb2 : (inlineFunc l F).blocks[fr₂.label + 2]? = some {
          body := #[.assign (baseTmp + 2) (.load .w64 .zero (elemAddr arr baseTmp))],
          term := .jump ⟨fr₂.label + 4, [.v (baseTmp + 2)]⟩, cold := B.cold } := hpre 2 (by decide)
      have hb3 : (inlineFunc l F).blocks[fr₂.label + 3]? = some {
          body := #[], term := .trap, cold := true } := hpre 3 (by decide)
      let iUntag : Lir.Word := vIdx >>> 1
      let e0 := fr₂.env.insert baseTmp iUntag
      have harrNe0 : baseTmp ≠ arr := Nat.ne_of_gt (Nat.lt_of_lt_of_le harrLt hTmpGe)
      have harrE0 : e0[arr]? = some vArr := by simp [e0, Lir.env_insert_ne _ _ harrNe0, harr₂]
      have hb0Pos : fr₂.pos < ((Lir.Stmt.assign baseTmp (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray).size := by
        simp [hInPos]
      have hb0Stmt : ((Lir.Stmt.assign baseTmp (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray)[fr₂.pos] =
          .assign baseTmp (.bin .shr .w64 idx (.imm 1)) := by
        simp [hInPos, List.reverse_cons]
      have hinl0a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hF' hb0 hb0Pos hb0Stmt rfl
          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, hidx₂, Lir.Arg.eval_imm, X86.Encode.truncate64, e0, iUntag]; rfl)
      let wEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vIdx
      let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 3, label := 0, pos := 0, env := wEnv }
      let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
      have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
          .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval_v, harr₁, hidx₁]; rfl)
          (by simp [Lir.enter, hr.wrapGet, wrapGet, Lir.bindParams, wFr0, wEnv])
      have hTrapInl : Sem.Final (Lir.semStep inl
          { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e0 } :: rest₂ }) .trap := by
        rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := e0 }) hF' hb3 rfl rfl]; exact .trap
      by_cases hodd : (vArr &&& 1) ≠ 0
      · -- Empty array -> both trap
        have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hr.wrapGet (wrapGet_b0 (wrapperFns l)) rfl rfl
            (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval]; rfl)]
          rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (wrapGet_b1 (wrapperFns l)) (by simp [Lir.bindParams]; rfl)]
          simp [wFr0]
        have hTrapRaw : Sem.Final (Lir.semStep raw
            { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: c₁' :: rest₁ }) .trap := by
          rw [Lir.semStep, Lir.step_trap hr.wrapGet (wrapGet_b1 (wrapperFns l)) rfl rfl]; exact .trap
        have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 (by simp [hInPos]) rfl (by simp [Lir.Arg.eval, harrE0]; rfl) (by simp [Lir.Arg.eval]; rfl)]
          rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb3 (by simp [Lir.bindParams]; rfl)]
          have hle : decide (fr₂.label + 3 ≤ fr₂.label) = false := decide_eq_false (by simp)
          simp [hle]
        exact .sameTrap (c₁ := 1) (by omega)
          (.charge hraw1 (.free hw0 (.final hTrapRaw)))
          (.free hinl0a (.free hinl0b (.final hTrapInl)))
      · -- Non-empty array
        have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hr.wrapGet (wrapGet_b0 (wrapperFns l)) rfl rfl
            (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval]; rfl)]
          rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (wrapGet_b2 (wrapperFns l)) (by simp [Lir.bindParams]; rfl)]
          simp [wFr0]
        let wEnv2 := wEnv.insert 2 iUntag
        have hwShr : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hr.wrapGet (wrapGet_b2 (wrapperFns l))
            (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, wFr0, wEnv, wEnv2, iUntag]; rfl)
        let gEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 iUntag
        let gFr0 : Lir.Frame := { fn := (wrapperFns l).get, label := 0, pos := 0, env := gEnv }
        let wFr2 : Lir.Frame := { wFr0 with label := 2, pos := 2, env := wEnv2, dsts := [3] }
        have hwCall : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := gFr0 :: wFr2 :: c₁' :: rest₁ } true := by
          apply Lir.semStep_next.mpr
          exact Lir.step_call hr.wrapGet (wrapGet_b2 (wrapperFns l))
            (by simp) rfl (by simp only [Lir.evalArgs, Lir.Arg.eval, wEnv2, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
            (by simp [Lir.enter, hr.opsGet, Ops.get, Lir.bindParams, gFr0, gEnv])
        have haddrG : Lir.Addr.eval gEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
          addr_cell gEnv ctx 0 vArr 8 (by simp only [gEnv, Lir.env_insert_get]; rfl)
        cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
        | none =>
          have hstk : Lir.step raw { mem, ctx, stack := gFr0 :: wFr2 :: c₁' :: rest₁ } = .stuck :=
            step_stmt_none hr.opsGet opsGet_b0 (by simp [gFr0]) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, gFr0, haddrG, hsz])
          exact .rawStuckWithin (c₁ := 2) (by omega)
            (.charge hraw1 (.free hw0 (.free hwShr (.charge hwCall (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
        | some sz =>
          let gEnv1 := gEnv.insert 2 sz
          have hg0s : Lir.semStep raw { mem, ctx, stack := gFr0 :: wFr2 :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { gFr0 with pos := 1, env := gEnv1 } :: wFr2 :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hr.opsGet opsGet_b0
              (by simp [gFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrG, hsz, gFr0, gEnv1])
          let e1 := e0.insert (baseTmp + 1) sz
          have haddrI : Lir.Addr.eval e0 ctx (cellAddr arr 8) = some (vArr + Lir.dispWord 8) :=
            addr_cell e0 ctx arr vArr 8 harrE0
          have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 (by simp [hInPos]) rfl (by simp [Lir.Arg.eval, harrE0]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb1 (by simp [Lir.bindParams]; rfl)]
            have hle : decide (fr₂.label + 1 ≤ fr₂.label) = false := decide_eq_false (by simp)
            simp [hle]
          have hinl1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrI, hsz, e1])
          by_cases hib : Lir.Cond.holds .ult .w64 iUntag sz = true
          · -- In bounds: load element at [vArr + iUntag * 8 + 24]
            have hg0b : Lir.semStep raw { mem, ctx, stack := { gFr0 with pos := 1, env := gEnv1 } :: wFr2 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { gFr0 with label := 1, pos := 0, env := gEnv1 } :: wFr2 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { gFr0 with pos := 1, env := gEnv1 }) hr.opsGet opsGet_b0
                (by simp) rfl (by simp only [Lir.Arg.eval, gEnv1, gEnv, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval, gEnv1]; rfl)]
              rw [hib]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) opsGet_b1 (by simp [Lir.bindParams]; rfl)]
              simp [gFr0]
            have haddrElemG : Lir.Addr.eval gEnv1 ctx (Ops.elemAt .boxed 0 1) = some (vArr + iUntag * 8 + 24) :=
              opsElemAt_eval gEnv1 ctx 0 1 vArr iUntag
                (by simp only [gEnv1, gEnv, Lir.env_insert_get]; rfl) (by simp only [gEnv1, gEnv, Lir.env_insert_get]; rfl)
            cases helem : Lir.loadWord mem .w64 .zero (vArr + iUntag * 8 + 24) with
            | none =>
              have hstk : Lir.step raw { mem, ctx, stack := { gFr0 with label := 1, pos := 0, env := gEnv1 } :: wFr2 :: c₁' :: rest₁ } = .stuck :=
                step_stmt_none hr.opsGet opsGet_b1 (by simp) rfl rfl
                  (by simp [ElemKind.width, Lir.Stmt.exec, Lir.Rhs.eval, haddrElemG, helem])
              exact .rawStuckWithin (c₁ := 2) (by omega)
                (.charge hraw1 (.free hw0 (.free hwShr (.charge hwCall (.free hg0s (.free hg0b
                  (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))
            | some vElem =>
              have hg1s : Lir.semStep raw { mem, ctx, stack := { gFr0 with label := 1, pos := 0, env := gEnv1 } :: wFr2 :: c₁' :: rest₁ } =
                  .next { mem, ctx, stack := { gFr0 with label := 1, pos := 1, env := gEnv1.insert 3 vElem } :: wFr2 :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hr.opsGet opsGet_b1
                  (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, ElemKind.width, haddrElemG, helem])
              have hg1r : Lir.semStep raw { mem, ctx, stack := { gFr0 with label := 1, pos := 1, env := gEnv1.insert 3 vElem } :: wFr2 :: c₁' :: rest₁ } =
                  .next { mem, ctx, stack := { wFr2 with env := wEnv2.insert 3 vElem, dsts := [] } :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_ret_caller hr.opsGet opsGet_b1
                  (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) (by simp [wFr2, Lir.bindParams])
              have hwRet : Lir.semStep raw { mem, ctx, stack := { wFr2 with env := wEnv2.insert 3 vElem, dsts := [] } :: c₁' :: rest₁ } =
                  .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vElem, dsts := [] } :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_ret_caller hr.wrapGet (wrapGet_b2 (wrapperFns l))
                  (by simp [wFr2]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; rfl) (by simp [c₁', Lir.bindParams])
              -- inl: b1 -> b2, load elem, jump join
              have hne01 : baseTmp + 1 ≠ baseTmp := by omega
              have harrNe1 : baseTmp + 1 ≠ arr := Nat.ne_of_gt (Nat.lt_of_lt_of_le harrLt (Nat.le_trans hTmpGe (Nat.le_succ _)))
              have he1_0 : e1[baseTmp]? = some iUntag := by
                rw [show e1 = e0.insert (baseTmp + 1) sz from rfl, Lir.env_insert_ne _ _ hne01]
                exact Lir.env_insert_self _ _ _
              have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl
                  (by simp [Lir.Arg.eval, he1_0]; rfl) (by simp [Lir.Arg.eval, e1]; rfl)]
                rw [hib]; simp only [↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb2 (by simp [Lir.bindParams]; rfl)]
                have hle : decide (fr₂.label + 2 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
                simp [hle]
              have haddrElemI : Lir.Addr.eval e1 ctx (elemAddr arr baseTmp) = some (vArr + iUntag * 8 + 24) :=
                elemAddr_eval e1 ctx arr baseTmp vArr iUntag
                  (by rw [show e1 = e0.insert (baseTmp + 1) sz from rfl, Lir.env_insert_ne _ _ harrNe1]; exact harrE0)
                  he1_0
              let e2 := e1.insert (baseTmp + 2) vElem
              have hinl2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hb2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElemI, helem, e2])
              have hinl2j : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e2.insert dst vElem } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [step_jump_ok (fr := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 }) hF' hb2 (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, e2]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
                have hle : decide (fr₂.label + 4 ≤ fr₂.label + 2) = false := decide_eq_false (by simp)
                simp [hle]
              have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst vElem) (e2.insert dst vElem) :=
                (((hagree.insert_ge hTmpGe iUntag).insert_ge (by have := hTmpGe; omega) sz).insert_ge
                  (by have := hTmpGe; omega) vElem).insert_same dst vElem
              exact .sync hraw1 (.free hw0 (.free hwShr (.charge hwCall (.free hg0s (.free hg0b (.free hg1s (.free hg1r (.single hwRet))))))))
                hinl0a (.free hinl0b (.free hinl1 (.free hinl1b (.free hinl2a (.single hinl2j))))) (by simp)
                ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
          · -- Out of bounds: both trap
            have hibF : Lir.Cond.holds .ult .w64 iUntag sz = false := Bool.eq_false_iff.mpr hib
            have hg0b : Lir.semStep raw { mem, ctx, stack := { gFr0 with pos := 1, env := gEnv1 } :: wFr2 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { gFr0 with label := 2, pos := 0, env := gEnv1 } :: wFr2 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { gFr0 with pos := 1, env := gEnv1 }) hr.opsGet opsGet_b0
                (by simp) rfl (by simp only [Lir.Arg.eval, gEnv1, gEnv, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval, gEnv1]; rfl)]
              rw [hibF]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) opsGet_b2 (by simp [Lir.bindParams]; rfl)]
              simp [gFr0]
            have hTrapRaw : Sem.Final (Lir.semStep raw
                { mem, ctx, stack := { gFr0 with label := 2, pos := 0, env := gEnv1 } :: wFr2 :: c₁' :: rest₁ }) .trap := by
              rw [Lir.semStep, Lir.step_trap hr.opsGet opsGet_b2 rfl rfl]; exact .trap
            have hne01 : baseTmp + 1 ≠ baseTmp := by omega
            have he1_0 : e1[baseTmp]? = some iUntag := by
              rw [show e1 = e0.insert (baseTmp + 1) sz from rfl, Lir.env_insert_ne _ _ hne01]
              exact Lir.env_insert_self _ _ _
            have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl
                (by simp [Lir.Arg.eval, he1_0]; rfl) (by simp [Lir.Arg.eval, e1]; rfl)]
              rw [hibF]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb3 (by simp [Lir.bindParams]; rfl)]
              have hle : decide (fr₂.label + 3 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
              simp [hle]
            have hTrapInl1 : Sem.Final (Lir.semStep inl
                { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e1 } :: rest₂ }) .trap := by
              rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := e1 }) hF' hb3 rfl rfl]; exact .trap
            exact .sameTrap (c₁ := 2) (by omega)
              (.charge hraw1 (.free hw0 (.free hwShr (.charge hwCall (.free hg0s (.free hg0b (.final hTrapRaw)))))))
              (.free hinl0a (.free hinl0b (.free hinl1 (.free hinl1b (.final hTrapInl1)))))

set_option maxHeartbeats 800000 in
/-- Matched step for an inlined unique in-place / COW fallback `arrSet dst arr idx val` site. -/
private theorem step_arrSet_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {idx val : Lir.Arg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 4) [.v arr, idx, val])
    (hcls : classify l B.body[fr₁.pos] = some (.arrSet dst arr idx val))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
  have harrLt : (arr : Nat) < freshBase F :=
    Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargsLt
  have hidxLt : argMax idx 0 < freshBase F :=
    Nat.lt_of_le_of_lt (by cases idx with | imm _ => exact Nat.zero_le _ | v y => exact mem_le_argsMax (List.mem_cons_of_mem _ List.mem_cons_self)) hargsLt
  have hvalLt : argMax val 0 < freshBase F :=
    Nat.lt_of_le_of_lt (by cases val with | imm _ => exact Nat.zero_le _ | v y => exact mem_le_argsMax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hargsLt
  cases harr₁ : fr₁.env[arr]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    cases hidx₁ : idx.eval fr₁.env with
    | none =>
      exact .rawStuck (by unfold Lir.step; simp only [hF, hcp.hB, hposLt, hstmt, ↓reduceDIte, Lir.evalArgs, List.mapM_cons, List.mapM_nil, Lir.Arg.eval_v, harr₁, hidx₁]; rfl)
    | some vIdx =>
      cases hval₁ : val.eval fr₁.env with
      | none =>
        exact .rawStuck (by unfold Lir.step; simp only [hF, hcp.hB, hposLt, hstmt, ↓reduceDIte, Lir.evalArgs, List.mapM_cons, List.mapM_nil, Lir.Arg.eval_v, harr₁, hidx₁, hval₁]; rfl)
      | some vVal =>
        have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
        have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
        have hval₂ : val.eval fr₂.env = some vVal := (hagree.arg_eval hvalLt).symm.trans hval₁
        obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ := hcp.stmt_split hposLt hcls
        simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
        let t0 := baseTmp
        let tVal := baseTmp + 1
        let t1 := baseTmp + 2
        let t2 := baseTmp + 3
        let tOld := baseTmp + 4
        let tRes := baseTmp + 5
        have hb0 : (inlineFunc l F).blocks[fr₂.label]? = some {
            params := params,
            body := (Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray,
            term := .br .tnz .w64 (.v arr) (.imm 1) ⟨fr₂.label + 6, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
          simpa [t0, tVal] using hpre 0 (by decide)
        have hb1 : (inlineFunc l F).blocks[fr₂.label + 1]? = some {
            body := #[.assign t1 (.load .w64 .zero (cellAddr arr 8))],
            term := .br .ult .w64 (.v t0) (.v t1) ⟨fr₂.label + 2, []⟩ ⟨fr₂.label + 6, []⟩, cold := B.cold } := by
          simpa [t0, t1] using hpre 1 (by decide)
        have hb2 : (inlineFunc l F).blocks[fr₂.label + 2]? = some {
            body := #[.assign t2 (.load .w32 .zero (cellAddr arr 4))],
            term := .br .eq .w32 (.v t2) (.imm 0) ⟨fr₂.label + 3, []⟩ ⟨fr₂.label + 5, []⟩, cold := B.cold } := by
          simpa [t2] using hpre 2 (by decide)
        have hb3 : (inlineFunc l F).blocks[fr₂.label + 3]? = some {
            body := #[.assign tOld (.load .w64 .zero (elemAddr arr t0)),
                      .store .w64 (elemAddr arr t0) (.v tVal)],
            term := .br .tnz .w64 (.v tOld) (.imm 1) ⟨fr₂.label + 7, [.v arr]⟩ ⟨fr₂.label + 4, []⟩, cold := B.cold } := by
          simpa [t0, tVal, tOld] using hpre 3 (by decide)
        have hb4 : (inlineFunc l F).blocks[fr₂.label + 4]? = some {
            body := #[.call [] l.decProc [.v tOld]],
            term := .jump ⟨fr₂.label + 7, [.v arr]⟩, cold := true } := by
          simpa [tOld] using hpre 4 (by decide)
        have hb5 : (inlineFunc l F).blocks[fr₂.label + 5]? = some {
            body := #[.call [tRes] (arrOpWrapperId l 4) [.v arr, idx, .v tVal]],
            term := .jump ⟨fr₂.label + 7, [.v tRes]⟩, cold := true } := by
          simpa [tVal, tRes] using hpre 5 (by decide)
        have hb6 : (inlineFunc l F).blocks[fr₂.label + 6]? = some {
            body := #[], term := .trap, cold := true } := hpre 6 (by decide)
        let iUntag : Lir.Word := vIdx >>> 1
        let e0a := fr₂.env.insert t0 iUntag
        let e0 := e0a.insert tVal vVal
        have hag0a : AgreeBelow (freshBase F) fr₁.env e0a := hagree.insert_ge hTmpGe iUntag
        have hag0 : AgreeBelow (freshBase F) fr₁.env e0 := hag0a.insert_ge (by have := hTmpGe; omega) vVal
        have hvalE0a : val.eval e0a = some vVal := (hag0a.arg_eval hvalLt).symm.trans hval₁
        have harrE0 : e0[arr]? = some vArr := by rw [← hag0 arr harrLt]; exact harr₁
        have hb0Sz : (Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray.size = fr₂.pos + 2 := by
          simp [hInPos]
        have hb0S0 : ((Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray)[fr₂.pos]'(by simp [hInPos]) =
            .assign t0 (.bin .shr .w64 idx (.imm 1)) := by
          simp [hInPos, List.reverse_cons, List.append_assoc]
        have hb0S1 : ((Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray)[fr₂.pos + 1]'(by simp [hInPos]) =
            .assign tVal (.arg val) := by
          simp [hInPos, List.reverse_cons, List.append_assoc, List.getElem_append_right]
        have hinl0a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0a } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb0 (by simp [hInPos]) hb0S0 rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, hidx₂, Lir.Arg.eval_imm, X86.Encode.truncate64, e0a, iUntag]; rfl)
        have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0a } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb0 (by simp [hInPos]) hb0S1 rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, hvalE0a, e0])
        let wEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 vIdx).insert 2 vVal
        let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 4, label := 0, pos := 0, env := wEnv }
        let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
        have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
            .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
          apply Lir.semStep_next.mpr
          exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval_v, harr₁, hidx₁, hval₁]; rfl)
            (by simp [Lir.enter, hr.wrapSet, wrapSet, Lir.bindParams, wFr0, wEnv])
        by_cases hodd : (vArr &&& 1) ≠ 0
        · -- Empty array -> both trap
          have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br hr.wrapSet (wrapSet_b0 (wrapperFns l)) rfl rfl
              (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (wrapSet_b1 (wrapperFns l)) (by simp [Lir.bindParams]; rfl)]
            simp [wFr0]
          have hTrapRaw : Sem.Final (Lir.semStep raw
              { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: c₁' :: rest₁ }) .trap := by
            rw [Lir.semStep, Lir.step_trap hr.wrapSet (wrapSet_b1 (wrapperFns l)) rfl rfl]; exact .trap
          have hinl0c : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := e0 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 2, env := e0 }) hF' hb0 hb0Sz.symm rfl (by simp [Lir.Arg.eval, harrE0]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb6 (by simp [Lir.bindParams]; rfl)]
            have hle : decide (fr₂.label + 6 ≤ fr₂.label) = false := decide_eq_false (by simp)
            simp [hle]
          have hTrapInl : Sem.Final (Lir.semStep inl
              { mem, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := e0 } :: rest₂ }) .trap := by
            rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := fr₂.label + 6, pos := 0, env := e0 }) hF' hb6 rfl rfl]; exact .trap
          exact .sameTrap (c₁ := 1) (by omega)
            (.charge hraw1 (.free hw0 (.final hTrapRaw)))
            (.free hinl0a (.free hinl0b (.free hinl0c (.final hTrapInl))))
        · -- Non-empty array
          have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br hr.wrapSet (wrapSet_b0 (wrapperFns l)) rfl rfl
              (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval]; rfl)]
            rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (wrapSet_b2 (wrapperFns l)) (by simp [Lir.bindParams]; rfl)]
            simp [wFr0]
          let wEnv2 := wEnv.insert 3 iUntag
          have hwEnv1 : wEnv[1]? = some vIdx := by simp only [wEnv, Lir.env_insert_get]; rfl
          have hwShr : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hr.wrapSet (wrapSet_b2 (wrapperFns l))
              (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, wFr0, hwEnv1, wEnv2, iUntag]; rfl)
          let sEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vVal
          let sFr0 : Lir.Frame := { fn := (wrapperFns l).set, label := 0, pos := 0, env := sEnv }
          let wFr2 : Lir.Frame := { wFr0 with label := 2, pos := 2, env := wEnv2, dsts := [4, 5] }
          have hwCall : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := sFr0 :: wFr2 :: c₁' :: rest₁ } true := by
            apply Lir.semStep_next.mpr
            exact Lir.step_call hr.wrapSet (wrapSet_b2 (wrapperFns l))
              (by simp) rfl (by simp only [Lir.evalArgs, Lir.Arg.eval, wEnv2, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
              (by simp [Lir.enter, hr.opsSet, Ops.set, Lir.bindParams, sFr0, sEnv])
          have haddrS : Lir.Addr.eval sEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
            addr_cell sEnv ctx 0 vArr 8 (by simp only [sEnv, Lir.env_insert_get]; rfl)
          cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
          | none =>
            have hstk : Lir.step raw { mem, ctx, stack := sFr0 :: wFr2 :: c₁' :: rest₁ } = .stuck :=
              step_stmt_none hr.opsSet (opsSet_b0 (opsFns l)) (by simp [sFr0]) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, sFr0, haddrS, hsz])
            exact .rawStuckWithin (c₁ := 2) (by omega)
              (.charge hraw1 (.free hw0 (.free hwShr (.charge hwCall (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
          | some sz =>
            let sEnv1 := sEnv.insert 3 sz
            have hs0s : Lir.semStep raw { mem, ctx, stack := sFr0 :: wFr2 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv1 } :: wFr2 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hr.opsSet (opsSet_b0 (opsFns l))
                (by simp [sFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrS, hsz, sFr0, sEnv1])
            let e1 := e0.insert t1 sz
            have hag1 : AgreeBelow (freshBase F) fr₁.env e1 := hag0.insert_ge (by have := hTmpGe; omega) sz
            have haddrI : Lir.Addr.eval e0 ctx (cellAddr arr 8) = some (vArr + Lir.dispWord 8) :=
              addr_cell e0 ctx arr vArr 8 harrE0
            have hinl0c : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 2, env := e0 }) hF' hb0 hb0Sz.symm rfl (by simp [Lir.Arg.eval, harrE0]; rfl) (by simp [Lir.Arg.eval]; rfl)]
              rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb1 (by simp [Lir.bindParams]; rfl)]
              have hle : decide (fr₂.label + 1 ≤ fr₂.label) = false := decide_eq_false (by simp)
              simp [hle]
            have hinl1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrI, hsz, e1])
            have ht0E1 : e1[t0]? = some iUntag := by
              rw [show e1 = e0.insert t1 sz from rfl, Lir.env_insert_ne _ _ (by omega),
                  show e0 = e0a.insert tVal vVal from rfl, Lir.env_insert_ne _ _ (by omega)]
              exact Lir.env_insert_self _ _ _
            by_cases hib : Lir.Cond.holds .ult .w64 iUntag sz = true
            · -- In bounds: load rc at [vArr + 4]
              have hs0b : Lir.semStep raw { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv1 } :: wFr2 :: c₁' :: rest₁ } =
                  .next { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: wFr2 :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { sFr0 with pos := 1, env := sEnv1 }) hr.opsSet (opsSet_b0 (opsFns l))
                  (by simp) rfl (by simp only [Lir.Arg.eval, sEnv1, sEnv, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval, sEnv1]; rfl)]
                rw [hib]; simp only [↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (opsSet_b1 (opsFns l)) (by simp [Lir.bindParams]; rfl)]
                simp [sFr0]
              have haddrRcS : Lir.Addr.eval sEnv1 ctx (cellAddr 0 4) = some (vArr + Lir.dispWord 4) :=
                addr_cell sEnv1 ctx 0 vArr 4 (by simp only [sEnv1, sEnv, Lir.env_insert_get]; rfl)
              cases hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) with
              | none =>
                have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: wFr2 :: c₁' :: rest₁ } = .stuck :=
                  step_stmt_none hr.opsSet (opsSet_b1 (opsFns l)) (by simp) rfl rfl
                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRcS, hrc])
                exact .rawStuckWithin (c₁ := 2) (by omega)
                  (.charge hraw1 (.free hw0 (.free hwShr (.charge hwCall (.free hs0s (.free hs0b
                    (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))
              | some rc =>
                let e2 := e1.insert t2 rc
                have hag2 : AgreeBelow (freshBase F) fr₁.env e2 := hag1.insert_ge (by have := hTmpGe; omega) rc
                have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
                have harrE2 : e2[arr]? = some vArr := by rw [← hag2 arr harrLt]; exact harr₁
                have haddrRcI : Lir.Addr.eval e1 ctx (cellAddr arr 4) = some (vArr + Lir.dispWord 4) :=
                  addr_cell e1 ctx arr vArr 4 harrE1
                have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E1]; rfl) (by simp [Lir.Arg.eval, e1]; rfl)]
                  rw [hib]; simp only [↓reduceIte]
                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb2 (by simp [Lir.bindParams]; rfl)]
                  have hle : decide (fr₂.label + 2 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
                  simp [hle]
                have hinl2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  exact Lir.step_stmt hF' hb2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRcI, hrc, e2])
                by_cases huniq : Lir.Cond.holds .eq .w32 rc 0 = true
                · -- Unique (rc == 0): in-place load old + store val
                  let sEnv2 := sEnv1.insert 4 rc
                  have hs1s : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: wFr2 :: c₁' :: rest₁ } =
                      .next { mem, ctx, stack := { sFr0 with label := 1, pos := 1, env := sEnv2 } :: wFr2 :: c₁' :: rest₁ } false := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_stmt hr.opsSet (opsSet_b1 (opsFns l))
                      (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRcS, hrc, sEnv2])
                  have hs1b : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 1, pos := 1, env := sEnv2 } :: wFr2 :: c₁' :: rest₁ } =
                      .next { mem, ctx, stack := { sFr0 with label := 2, pos := 0, env := sEnv2 } :: wFr2 :: c₁' :: rest₁ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_br (fr := { sFr0 with label := 1, pos := 1, env := sEnv2 }) hr.opsSet (opsSet_b1 (opsFns l))
                      (by simp) rfl (by simp [Lir.Arg.eval, sEnv2]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                    rw [huniq]; simp only [↓reduceIte]
                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (opsSet_b2 (opsFns l)) (by simp [Lir.bindParams]; rfl)]
                    simp [sFr0]
                  have haddrElemS : Lir.Addr.eval sEnv2 ctx (Ops.elemAt .boxed 0 1) = some (vArr + iUntag * 8 + 24) :=
                    opsElemAt_eval sEnv2 ctx 0 1 vArr iUntag
                      (by simp only [sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                      (by simp only [sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                  cases hold : Lir.loadWord mem .w64 .zero (vArr + iUntag * 8 + 24) with
                  | none =>
                    have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 2, pos := 0, env := sEnv2 } :: wFr2 :: c₁' :: rest₁ } = .stuck :=
                      step_stmt_none hr.opsSet (opsSet_b2 (opsFns l)) (by simp) rfl rfl
                        (by simp [ElemKind.width, Lir.Stmt.exec, Lir.Rhs.eval, haddrElemS, hold])
                    exact .rawStuckWithin (c₁ := 2) (by omega)
                      (.charge hraw1 (.free hw0 (.free hwShr (.charge hwCall (.free hs0s (.free hs0b (.free hs1s (.free hs1b
                        (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))
                  | some vOld =>
                    let sEnv3 := sEnv2.insert 5 vOld
                    have hs2a : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 2, pos := 0, env := sEnv2 } :: wFr2 :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { sFr0 with label := 2, pos := 1, env := sEnv3 } :: wFr2 :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      exact Lir.step_stmt hr.opsSet (opsSet_b2 (opsFns l))
                        (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, ElemKind.width, haddrElemS, hold, sEnv3])
                    have haddrElemS3 : Lir.Addr.eval sEnv3 ctx (Ops.elemAt .boxed 0 1) = some (vArr + iUntag * 8 + 24) :=
                      opsElemAt_eval sEnv3 ctx 0 1 vArr iUntag
                        (by simp only [sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                        (by simp only [sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                    have hsEnv3_2 : sEnv3[2]? = some vVal := by simp only [sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl
                    cases hst : mem.write? .w64 (vArr + iUntag * 8 + 24) vVal with
                    | error _ =>
                      have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 2, pos := 1, env := sEnv3 } :: wFr2 :: c₁' :: rest₁ } = .stuck :=
                        step_stmt_none hr.opsSet (opsSet_b2 (opsFns l)) (by simp) rfl rfl
                          (by simp [ElemKind.width, Lir.Stmt.exec, haddrElemS3, Lir.Arg.eval, hsEnv3_2, hst])
                      exact .rawStuckWithin (c₁ := 2) (by omega)
                        (.charge hraw1 (.free hw0 (.free hwShr (.charge hwCall (.free hs0s (.free hs0b (.free hs1s (.free hs1b (.free hs2a
                          (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))))))
                    | ok mem' =>
                      have hs2b : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 2, pos := 1, env := sEnv3 } :: wFr2 :: c₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := { sFr0 with label := 2, pos := 2, env := sEnv3 } :: wFr2 :: c₁' :: rest₁ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hr.opsSet (opsSet_b2 (opsFns l))
                          (by simp) rfl rfl (by simp [Lir.Stmt.exec, ElemKind.width, haddrElemS3, Lir.Arg.eval, hsEnv3_2, hst])
                      let wEnv3 := (wEnv2.insert 4 vArr).insert 5 vOld
                      let wFr3 : Lir.Frame := { wFr0 with label := 2, pos := 2, env := wEnv3, dsts := [] }
                      have hs2r : Lir.semStep raw { mem := mem', ctx, stack := { sFr0 with label := 2, pos := 2, env := sEnv3 } :: wFr2 :: c₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := wFr3 :: c₁' :: rest₁ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_ret_caller hr.opsSet (opsSet_b2 (opsFns l))
                          (by simp) rfl (by simp only [Ops.results, ElemKind.isBoxed, Lir.evalArgs, Lir.Arg.eval, sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                          (by simp [wFr2, Lir.bindParams, wFr3, wEnv3])
                      let dFr0 : Lir.Frame := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 vOld }
                      let wFr4 : Lir.Frame := { wFr0 with label := 2, pos := 3, env := wEnv3, dsts := [] }
                      have hwDec : Lir.semStep raw { mem := mem', ctx, stack := wFr3 :: c₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := dFr0 :: wFr4 :: c₁' :: rest₁ } true := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_call hr.wrapSet (wrapSet_b2 (wrapperFns l))
                          (by simp [wFr3]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, wFr3, wEnv3]; rfl)
                          (by simp [Lir.enter, wrapperFns, opsFns, hr.decProc, Rt.Rc.Gen.decArr, Lir.bindParams, dFr0])
                      -- inl: b2 -> b3, load old, store val
                      have hinl2b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e2 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 }) hF' hb2 (by simp) rfl (by simp [Lir.Arg.eval, e2]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                        rw [huniq]; simp only [↓reduceIte]
                        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb3 (by simp [Lir.bindParams]; rfl)]
                        have hle : decide (fr₂.label + 3 ≤ fr₂.label + 2) = false := decide_eq_false (by simp)
                        simp [hle]
                      have ht0E2 : e2[t0]? = some iUntag := by
                        rw [show e2 = e1.insert t2 rc from rfl, Lir.env_insert_ne _ _ (by omega)]; exact ht0E1
                      have haddrElemI2 : Lir.Addr.eval e2 ctx (elemAddr arr t0) = some (vArr + iUntag * 8 + 24) :=
                        elemAddr_eval e2 ctx arr t0 vArr iUntag harrE2 ht0E2
                      let e3 := e2.insert tOld vOld
                      have hag3 : AgreeBelow (freshBase F) fr₁.env e3 := hag2.insert_ge (by have := hTmpGe; omega) vOld
                      have harrE3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                      have ht0E3 : e3[t0]? = some iUntag := by
                        rw [show e3 = e2.insert tOld vOld from rfl, Lir.env_insert_ne _ _ (by omega)]; exact ht0E2
                      have htValE3 : e3[tVal]? = some vVal := by
                        rw [show e3 = e2.insert tOld vOld from rfl, Lir.env_insert_ne _ _ (by omega),
                            show e2 = e1.insert t2 rc from rfl, Lir.env_insert_ne _ _ (by omega),
                            show e1 = e0.insert t1 sz from rfl, Lir.env_insert_ne _ _ (by omega)]
                        exact Lir.env_insert_self _ _ _
                      have haddrElemI3 : Lir.Addr.eval e3 ctx (elemAddr arr t0) = some (vArr + iUntag * 8 + 24) :=
                        elemAddr_eval e3 ctx arr t0 vArr iUntag harrE3 ht0E3
                      have hinl3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e2 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e3 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hb3 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElemI2, hold, e3])
                      have hinl3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e3 } :: rest₂ } =
                          .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 2, env := e3 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hb3 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrElemI3, Lir.Arg.eval, htValE3, hst])
                      by_cases holdOdd : (vOld &&& 1) ≠ 0
                      · -- Overwritten element is immediate: raw runs decArr no-op; inl skips straight to join!
                        have hdec := decArr_imm_star hr (mem := mem') (ctx := ctx) (caller := wFr4) (rest := c₁' :: rest₁) holdOdd rfl
                        have hwRet : Lir.semStep raw { mem := mem', ctx, stack := { wFr4 with dsts := [] } :: c₁' :: rest₁ } =
                            .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_ret_caller hr.wrapSet (wrapSet_b2 (wrapperFns l))
                            (by simp [wFr4]) rfl (by simp only [Lir.evalArgs, Lir.Arg.eval, wFr4, wEnv3, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                            (by simp [c₁', Lir.bindParams])
                        have hinl3j : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 2, env := e3 } :: rest₂ } =
                            .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 7, pos := 0, env := e3.insert dst vArr } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 2, env := e3 }) hF' hb3 (by simp) rfl (by simp [Lir.Arg.eval, e3]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                          rw [cond_tnz_one, decide_eq_true holdOdd]; simp only [↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs, Lir.Arg.eval, harrE3]; rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; rfl)]
                          have hle : decide (fr₂.label + 7 ≤ fr₂.label + 3) = false := decide_eq_false (by simp)
                          simp [hle]
                        exact .sync hraw1
                          (.free hw0 (.free hwShr (.charge hwCall (.free hs0s (.free hs0b (.free hs1s (.free hs1b (.free hs2a (.free hs2b (.free hs2r
                            (.charge hwDec (hdec.trans (.single hwRet)))))))))))))
                          hinl0a (.free hinl0b (.free hinl0c (.free hinl1 (.free hinl1b (.free hinl2 (.free hinl2b (.free hinl3a (.free hinl3b (.single hinl3j)))))))))
                          (by simp)
                          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hag3.insert_same dst vArr) hdst₂) hrest,
                            fun _ _ h => by cases h; rfl⟩
                      · -- Overwritten element is heap pointer: both enter Gen.decArr [vOld]!
                        have hinl3b' : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 2, env := e3 } :: rest₂ } =
                            .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 2, env := e3 }) hF' hb3 (by simp) rfl (by simp [Lir.Arg.eval, e3]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                          rw [cond_tnz_one, decide_eq_false holdOdd]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb4 (by simp [Lir.bindParams]; rfl)]
                          have hle : decide (fr₂.label + 4 ≤ fr₂.label + 3) = false := decide_eq_false (by simp)
                          simp [hle]
                        have hinlDec : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 } :: rest₂ } =
                            .next { mem := mem', ctx, stack := dFr0 :: { fr₂ with label := fr₂.label + 4, pos := 1, env := e3, dsts := [] } :: rest₂ } true := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_call (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 }) hF' hb4 (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, e3]; rfl)
                            (by dsimp only [inl]; simp [Lir.enter, inlineProgram_decProc l raw hr, Rt.Rc.Gen.decArr, Lir.bindParams, dFr0])
                        exact .sync hraw1
                          (.free hw0 (.free hwShr (.charge hwCall (.free hs0s (.free hs0b (.free hs1s (.free hs1b (.free hs2a (.free hs2b (.free hs2r (.single hwDec)))))))))))
                          hinl0a (.free hinl0b (.free hinl0c (.free hinl1 (.free hinl1b (.free hinl2 (.free hinl2b (.free hinl3a (.free hinl3b (.free hinl3b' (.single hinlDec))))))))))
                          (by simp)
                          ⟨rfl, rfl, .cons (.runtime (by dsimp only [dFr0, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
                            (.consArrSetDec ⟨rfl, rfl, rfl, rfl, by simp only [wFr4, wEnv3, Lir.env_insert_get]; rfl⟩
                              hlt hfn hF rfl rfl ⟨rfl, rfl⟩ hb4 harrE3 ⟨jb, hjbGet, hjbParams⟩ hcpNext hag3 hrest),
                            fun _ _ h => by cases h; rfl⟩
                · -- Shared or static (rc != 0): inl takes cold fallback b5 calling wrapSet!
                  have huniqF : Lir.Cond.holds .eq .w32 rc 0 = false := Bool.eq_false_iff.mpr huniq
                  have hinl2b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } =
                      .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := e2 } :: rest₂ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 }) hF' hb2 (by simp) rfl (by simp [Lir.Arg.eval, e2]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                    rw [huniqF]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb5 (by simp [Lir.bindParams]; rfl)]
                    have hle : decide (fr₂.label + 5 ≤ fr₂.label + 2) = false := decide_eq_false (by simp)
                    simp [hle]
                  have hidxE2 : idx.eval e2 = some vIdx := (hag2.arg_eval hidxLt).symm.trans hidx₁
                  have htValE2 : e2[tVal]? = some vVal := by
                    rw [show e2 = e1.insert t2 rc from rfl, Lir.env_insert_ne _ _ (by omega),
                        show e1 = e0.insert t1 sz from rfl, Lir.env_insert_ne _ _ (by omega)]
                    exact Lir.env_insert_self _ _ _
                  have hinlCall : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := e2 } :: rest₂ } =
                      .next { mem, ctx, stack := wFr0 :: { fr₂ with label := fr₂.label + 5, pos := 1, env := e2, dsts := [tRes] } :: rest₂ } true := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_call (fr := { fr₂ with label := fr₂.label + 5, pos := 0, env := e2 }) hF' hb5 (by simp) rfl
                      (by simp [Lir.evalArgs, Lir.Arg.eval_v, harrE2, hidxE2, htValE2]; rfl)
                      (by dsimp only [inl]; simp [Lir.enter, inlineProgram_wrapSet l raw hr, wrapSet, Lir.bindParams, wFr0, wEnv])
                  exact .sync hraw1 (.refl _)
                    hinl0a (.free hinl0b (.free hinl0c (.free hinl1 (.free hinl1b (.free hinl2 (.free hinl2b (.single hinlCall)))))))
                    (by simp)
                    ⟨rfl, rfl, .cons (.runtime (by dsimp only [wFr0, arrOpWrapperId, arrBase, Layout.init, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
                      (.consColdRedirect hlt hfn hF rfl rfl (by have := hTmpGe; omega)
                        ⟨rfl, rfl⟩ (by simp) hb5 rfl rfl ⟨jb, hjbGet, hjbParams⟩ hcpNext hag2 hrest),
                      fun _ _ h => by cases h; rfl⟩
            · -- Out of bounds: both trap
              have hibF : Lir.Cond.holds .ult .w64 iUntag sz = false := Bool.eq_false_iff.mpr hib
              have hs0b : Lir.semStep raw { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv1 } :: wFr2 :: c₁' :: rest₁ } =
                  .next { mem, ctx, stack := { sFr0 with label := 5, pos := 0, env := sEnv1 } :: wFr2 :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { sFr0 with pos := 1, env := sEnv1 }) hr.opsSet (opsSet_b0 (opsFns l))
                  (by simp) rfl (by simp only [Lir.Arg.eval, sEnv1, sEnv, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval, sEnv1]; rfl)]
                rw [hibF]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (opsSet_b5 (opsFns l)) (by simp [Lir.bindParams]; rfl)]
                simp [sFr0]
              have hTrapRaw : Sem.Final (Lir.semStep raw
                  { mem, ctx, stack := { sFr0 with label := 5, pos := 0, env := sEnv1 } :: wFr2 :: c₁' :: rest₁ }) .trap := by
                rw [Lir.semStep, Lir.step_trap hr.opsSet (opsSet_b5 (opsFns l)) rfl rfl]; exact .trap
              have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := e1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E1]; rfl) (by simp [Lir.Arg.eval, e1]; rfl)]
                rw [hibF]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb6 (by simp [Lir.bindParams]; rfl)]
                have hle : decide (fr₂.label + 6 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
                simp [hle]
              have hTrapInl : Sem.Final (Lir.semStep inl
                  { mem, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := e1 } :: rest₂ }) .trap := by
                rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := fr₂.label + 6, pos := 0, env := e1 }) hF' hb6 rfl rfl]; exact .trap
              exact .sameTrap (c₁ := 2) (by omega)
                (.charge hraw1 (.free hw0 (.free hwShr (.charge hwCall (.free hs0s (.free hs0b (.final hTrapRaw)))))))
                (.free hinl0a (.free hinl0b (.free hinl0c (.free hinl1 (.free hinl1b (.final hTrapInl))))))

/-- Site simulation for inlined unique-in-capacity `arrPush` (`arrOpWrapperId l 5`). -/
private theorem step_arrPush_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {val : Lir.Arg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 5) [.v arr, val])
    (hcls : classify l B.body[fr₁.pos] = some (.arrPush dst arr val))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
  have harrLt : (arr : Nat) < freshBase F :=
    Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargsLt
  have hvalLt : argMax val 0 < freshBase F :=
    Nat.lt_of_le_of_lt (by cases val with | imm _ => exact Nat.zero_le _ | v y => exact mem_le_argsMax (List.mem_cons_of_mem _ List.mem_cons_self)) hargsLt
  cases harr₁ : fr₁.env[arr]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    cases hval₁ : val.eval fr₁.env with
    | none =>
      exact .rawStuck (by unfold Lir.step; simp only [hF, hcp.hB, hposLt, hstmt, ↓reduceDIte, Lir.evalArgs, List.mapM_cons, List.mapM_nil, Lir.Arg.eval_v, harr₁, hval₁]; rfl)
    | some vVal =>
      have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
      have hval₂ : val.eval fr₂.env = some vVal := (hagree.arg_eval hvalLt).symm.trans hval₁
      obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ := hcp.stmt_split hposLt hcls
      simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
      let tVal := baseTmp
      let tSz := baseTmp + 1
      let tCap := baseTmp + 2
      let tRc := baseTmp + 3
      let tNewSz := baseTmp + 4
      let tRes := baseTmp + 5
      have hb0 : (inlineFunc l F).blocks[fr₂.label]? = some {
          params := params,
          body := (Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray,
          term := .br .tnz .w64 (.v arr) (.imm 1) ⟨fr₂.label + 4, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
        simpa [tVal] using hpre 0 (by decide)
      have hb1 : (inlineFunc l F).blocks[fr₂.label + 1]? = some {
          body := #[.assign tSz (.load .w64 .zero (cellAddr arr 8)),
                    .assign tCap (.load .w64 .zero (cellAddr arr 16)),
                    .assign tRc (.load .w32 .zero (cellAddr arr 4))],
          term := .br .eq .w32 (.v tRc) (.imm 0) ⟨fr₂.label + 2, []⟩ ⟨fr₂.label + 4, []⟩, cold := B.cold } := by
        simpa [tSz, tCap, tRc] using hpre 1 (by decide)
      have hb2 : (inlineFunc l F).blocks[fr₂.label + 2]? = some {
          body := #[],
          term := .br .ult .w64 (.v tSz) (.v tCap) ⟨fr₂.label + 3, []⟩ ⟨fr₂.label + 4, []⟩, cold := B.cold } := by
        simpa [tSz, tCap] using hpre 2 (by decide)
      have hb3 : (inlineFunc l F).blocks[fr₂.label + 3]? = some {
          body := #[.store .w64 (elemAddr arr tSz) (.v tVal),
                    .assign tNewSz (.bin .add .w64 (.v tSz) (.imm 1)),
                    .store .w64 (cellAddr arr 8) (.v tNewSz)],
          term := .jump ⟨fr₂.label + 5, [.v arr]⟩, cold := B.cold } := by
        simpa [tVal, tSz, tNewSz] using hpre 3 (by decide)
      have hb4 : (inlineFunc l F).blocks[fr₂.label + 4]? = some {
          body := #[.call [tRes] (arrOpWrapperId l 5) [.v arr, .v tVal]],
          term := .jump ⟨fr₂.label + 5, [.v tRes]⟩, cold := true } := by
        simpa [tVal, tRes] using hpre 4 (by decide)
      let e0 := fr₂.env.insert tVal vVal
      have hag0 : AgreeBelow (freshBase F) fr₁.env e0 := hagree.insert_ge hTmpGe vVal
      have harrE0 : e0[arr]? = some vArr := by rw [← hag0 arr harrLt]; exact harr₁
      have htValE0 : e0[tVal]? = some vVal := Lir.env_insert_self _ _ _
      have hb0Sz : (Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray.size = fr₂.pos + 1 := by
        simp [hInPos]
      have hb0S0 : ((Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray)[fr₂.pos]'(by simp [hInPos]) =
          .assign tVal (.arg val) := by
        simp [hInPos, List.reverse_cons]
      have hinl0a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hF' hb0 (by simp [hInPos]) hb0S0 rfl
          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, hval₂, e0])
      let wEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vVal
      let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 5, label := 0, pos := 0, env := wEnv }
      let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
      have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
          .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval_v, harr₁, hval₁]; rfl)
          (by simp [Lir.enter, hr.wrapPush, wrapPush, Lir.bindParams, wFr0, wEnv])
      by_cases hodd : (vArr &&& 1) ≠ 0
      · -- Empty array immediate: inl jumps to cold b4 calling wrapPush!
        have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 hb0Sz.symm rfl (by simp [Lir.Arg.eval, harrE0]; rfl) (by simp [Lir.Arg.eval]; rfl)]
          rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb4 (by simp [Lir.bindParams]; rfl)]
          have hle : decide (fr₂.label + 4 ≤ fr₂.label) = false := decide_eq_false (by simp)
          simp [hle]
        have hinlCall : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := wFr0 :: { fr₂ with label := fr₂.label + 4, pos := 1, env := e0, dsts := [tRes] } :: rest₂ } true := by
          apply Lir.semStep_next.mpr
          exact Lir.step_call (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := e0 }) hF' hb4 (by simp) rfl
            (by simp [Lir.evalArgs, Lir.Arg.eval_v, harrE0, htValE0]; rfl)
            (by dsimp only [inl]; simp [Lir.enter, inlineProgram_wrapPush l raw hr, wrapPush, Lir.bindParams, wFr0, wEnv])
        exact .sync hraw1 (.refl _)
          hinl0a (.free hinl0b (.single hinlCall))
          (by simp)
          ⟨rfl, rfl, .cons (.runtime (by dsimp only [wFr0, arrOpWrapperId, arrBase, Layout.init, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
            (.consColdRedirect hlt hfn hF rfl rfl (by have := hTmpGe; omega)
              ⟨rfl, rfl⟩ (by simp) hb4 rfl rfl ⟨jb, hjbGet, hjbParams⟩ hcpNext hag0 hrest),
            fun _ _ h => by cases h; rfl⟩
      · -- Non-empty array: raw enters wrapPush b2 -> Ops.push b0
        have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hr.wrapPush (wrapPush_b0 (wrapperFns l)) rfl rfl
            (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; rfl) (by simp [Lir.Arg.eval]; rfl)]
          rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (wrapPush_b2 (wrapperFns l)) (by simp [Lir.bindParams]; rfl)]
          simp [wFr0]
        let pEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vVal
        let pFr0 : Lir.Frame := { fn := (wrapperFns l).push, label := 0, pos := 0, env := pEnv }
        let wFr2 : Lir.Frame := { wFr0 with label := 2, pos := 1, env := wEnv, dsts := [3] }
        have hwCall : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := pFr0 :: wFr2 :: c₁' :: rest₁ } true := by
          apply Lir.semStep_next.mpr
          exact Lir.step_call hr.wrapPush (wrapPush_b2 (wrapperFns l))
            (by simp) rfl (by simp only [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
            (by simp [Lir.enter, hr.opsPush, Ops.push, Lir.bindParams, pFr0, pEnv])
        have haddrSzS : Lir.Addr.eval pEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
          addr_cell pEnv ctx 0 vArr 8 (by simp only [pEnv, Lir.env_insert_get]; rfl)
        cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
        | none =>
          have hstk : Lir.step raw { mem, ctx, stack := pFr0 :: wFr2 :: c₁' :: rest₁ } = .stuck :=
            step_stmt_none hr.opsPush (opsPush_b0 (opsFns l)) (by simp [pFr0]) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddrSzS, hsz])
          exact .rawStuckWithin (c₁ := 2) (by omega)
            (.charge hraw1 (.free hw0 (.charge hwCall (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
        | some sz =>
          let pEnv1 := pEnv.insert 2 sz
          have hp0a : Lir.semStep raw { mem, ctx, stack := pFr0 :: wFr2 :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: wFr2 :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hr.opsPush (opsPush_b0 (opsFns l))
              (by simp [pFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrSzS, hsz, pFr0, pEnv1])
          have haddrCapS : Lir.Addr.eval pEnv1 ctx (cellAddr 0 16) = some (vArr + Lir.dispWord 16) :=
            addr_cell pEnv1 ctx 0 vArr 16 (by simp only [pEnv1, pEnv, Lir.env_insert_get]; rfl)
          cases hcap : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 16) with
          | none =>
            have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: wFr2 :: c₁' :: rest₁ } = .stuck :=
              step_stmt_none hr.opsPush (opsPush_b0 (opsFns l)) (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrCapS, hcap])
            exact .rawStuckWithin (c₁ := 2) (by omega)
              (.charge hraw1 (.free hw0 (.charge hwCall (.free hp0a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
          | some cap =>
            let pEnv2 := pEnv1.insert 3 cap
            have hp0b : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: wFr2 :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: wFr2 :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hr.opsPush (opsPush_b0 (opsFns l))
                (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrCapS, hcap, pEnv2])
            have haddrRcS : Lir.Addr.eval pEnv2 ctx (cellAddr 0 4) = some (vArr + Lir.dispWord 4) :=
              addr_cell pEnv2 ctx 0 vArr 4 (by simp only [pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
            cases hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) with
            | none =>
              have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: wFr2 :: c₁' :: rest₁ } = .stuck :=
                step_stmt_none hr.opsPush (opsPush_b0 (opsFns l)) (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRcS, hrc])
              exact .rawStuckWithin (c₁ := 2) (by omega)
                (.charge hraw1 (.free hw0 (.charge hwCall (.free hp0a (.free hp0b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))
            | some rc =>
              let e1 := e0.insert tSz sz
              let e2 := e1.insert tCap cap
              let e3 := e2.insert tRc rc
              have hag1 : AgreeBelow (freshBase F) fr₁.env e1 := hag0.insert_ge (by have := hTmpGe; omega) sz
              have hag2 : AgreeBelow (freshBase F) fr₁.env e2 := hag1.insert_ge (by have := hTmpGe; omega) cap
              have hag3 : AgreeBelow (freshBase F) fr₁.env e3 := hag2.insert_ge (by have := hTmpGe; omega) rc
              have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
              have harrE2 : e2[arr]? = some vArr := by rw [← hag2 arr harrLt]; exact harr₁
              have harrE3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
              have htValE3 : e3[tVal]? = some vVal := by
                rw [show e3 = e2.insert tRc rc from rfl, Lir.env_insert_ne _ _ (by omega),
                    show e2 = e1.insert tCap cap from rfl, Lir.env_insert_ne _ _ (by omega),
                    show e1 = e0.insert tSz sz from rfl, Lir.env_insert_ne _ _ (by omega)]
                exact htValE0
              have htSzE3 : e3[tSz]? = some sz := by
                rw [show e3 = e2.insert tRc rc from rfl, Lir.env_insert_ne _ _ (by omega),
                    show e2 = e1.insert tCap cap from rfl, Lir.env_insert_ne _ _ (by omega)]
                exact Lir.env_insert_self _ _ _
              have htCapE3 : e3[tCap]? = some cap := by
                rw [show e3 = e2.insert tRc rc from rfl, Lir.env_insert_ne _ _ (by omega)]
                exact Lir.env_insert_self _ _ _
              have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 hb0Sz.symm rfl (by simp [Lir.Arg.eval, harrE0]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb1 (by simp [Lir.bindParams]; rfl)]
                have hle : decide (fr₂.label + 1 ≤ fr₂.label) = false := decide_eq_false (by simp)
                simp [hle]
              have haddrSzI : Lir.Addr.eval e0 ctx (cellAddr arr 8) = some (vArr + Lir.dispWord 8) :=
                addr_cell e0 ctx arr vArr 8 harrE0
              have haddrCapI : Lir.Addr.eval e1 ctx (cellAddr arr 16) = some (vArr + Lir.dispWord 16) :=
                addr_cell e1 ctx arr vArr 16 harrE1
              have haddrRcI : Lir.Addr.eval e2 ctx (cellAddr arr 4) = some (vArr + Lir.dispWord 4) :=
                addr_cell e2 ctx arr vArr 4 harrE2
              have hinl1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrSzI, hsz, e1])
              have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrCapI, hcap, e2])
              have hinl1c : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRcI, hrc, e3])
              by_cases huniq : Lir.Cond.holds .eq .w32 rc 0 = true
              · -- Unique (rc == 0): check sz <u cap
                have hinl1br : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e3 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, e3]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                  rw [huniq]; simp only [↓reduceIte]
                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb2 (by simp [Lir.bindParams]; rfl)]
                  have hle : decide (fr₂.label + 2 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
                  simp [hle]
                by_cases hroom : Lir.Cond.holds .ult .w64 sz cap = true
                · -- FAST PATH: unique and sz < cap -> in-place store elem + sz := sz + 1!
                  let pEnv3 := pEnv2.insert 4 rc
                  have hp0c : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: wFr2 :: c₁' :: rest₁ } =
                      .next { mem, ctx, stack := { pFr0 with pos := 3, env := pEnv3 } :: wFr2 :: c₁' :: rest₁ } false := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_stmt hr.opsPush (opsPush_b0 (opsFns l))
                      (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRcS, hrc, pEnv3])
                  have hp0br : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 3, env := pEnv3 } :: wFr2 :: c₁' :: rest₁ } =
                      .next { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv3 } :: wFr2 :: c₁' :: rest₁ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_br (fr := { pFr0 with pos := 3, env := pEnv3 }) hr.opsPush (opsPush_b0 (opsFns l))
                      (by simp) rfl (by simp [Lir.Arg.eval, pEnv3]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                    rw [huniq]; simp only [↓reduceIte]
                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (opsPush_b1 (opsFns l)) (by simp [Lir.bindParams]; rfl)]
                    simp [pFr0]
                  have hp1br : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv3 } :: wFr2 :: c₁' :: rest₁ } =
                      .next { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv3 } :: wFr2 :: c₁' :: rest₁ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_br (fr := { pFr0 with label := 1, pos := 0, env := pEnv3 }) hr.opsPush (opsPush_b1 (opsFns l))
                      rfl rfl (by simp only [Lir.Arg.eval, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
                      (by simp only [Lir.Arg.eval, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)]
                    rw [hroom]; simp only [↓reduceIte]
                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) (opsPush_b2 (opsFns l)) (by simp [Lir.bindParams]; rfl)]
                    simp [pFr0]
                  have haddrElemS : Lir.Addr.eval pEnv3 ctx (Ops.elemAt .boxed 0 2) = some (vArr + sz * 8 + 24) :=
                    opsElemAt_eval pEnv3 ctx 0 2 vArr sz
                      (by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
                      (by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
                  have hpEnv3_1 : pEnv3[1]? = some vVal := by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl
                  cases hst1 : mem.write? .w64 (vArr + sz * 8 + 24) vVal with
                  | error _ =>
                    have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv3 } :: wFr2 :: c₁' :: rest₁ } = .stuck :=
                      step_stmt_none hr.opsPush (opsPush_b2 (opsFns l)) (by simp) rfl rfl
                        (by simp [ElemKind.width, Lir.Stmt.exec, haddrElemS, Lir.Arg.eval, hpEnv3_1, hst1])
                    exact .rawStuckWithin (c₁ := 2) (by omega)
                      (.charge hraw1 (.free hw0 (.charge hwCall (.free hp0a (.free hp0b (.free hp0c (.free hp0br (.free hp1br
                        (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))
                  | ok mem1 =>
                    have hp2a : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv3 } :: wFr2 :: c₁' :: rest₁ } =
                        .next { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv3 } :: wFr2 :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      exact Lir.step_stmt hr.opsPush (opsPush_b2 (opsFns l))
                        (by simp) rfl rfl (by simp [Lir.Stmt.exec, ElemKind.width, haddrElemS, Lir.Arg.eval, hpEnv3_1, hst1])
                    let newSz : Lir.Word := sz + 1
                    let pEnv4 := pEnv3.insert 5 newSz
                    have hpEnv3_2 : pEnv3[2]? = some sz := by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl
                    have hp2b : Lir.semStep raw { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv3 } :: wFr2 :: c₁' :: rest₁ } =
                        .next { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 2, env := pEnv4 } :: wFr2 :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      exact Lir.step_stmt hr.opsPush (opsPush_b2 (opsFns l))
                        (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hpEnv3_2, pEnv4, newSz])
                    have haddrSzS4 : Lir.Addr.eval pEnv4 ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
                      addr_cell pEnv4 ctx 0 vArr 8 (by simp only [pEnv4, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
                    cases hst2 : mem1.write? .w64 (vArr + Lir.dispWord 8) newSz with
                    | error _ =>
                      have hstk : Lir.step raw { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 2, env := pEnv4 } :: wFr2 :: c₁' :: rest₁ } = .stuck :=
                        step_stmt_none hr.opsPush (opsPush_b2 (opsFns l)) (by simp) rfl rfl
                          (by simp [Lir.Stmt.exec, haddrSzS4, Lir.Arg.eval, pEnv4, hst2])
                      exact .rawStuckWithin (c₁ := 2) (by omega)
                        (.charge hraw1 (.free hw0 (.charge hwCall (.free hp0a (.free hp0b (.free hp0c (.free hp0br (.free hp1br
                          (.free hp2a (.free hp2b (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))))
                    | ok mem2 =>
                      have hp2c : Lir.semStep raw { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 2, env := pEnv4 } :: wFr2 :: c₁' :: rest₁ } =
                          .next { mem := mem2, ctx, stack := { pFr0 with label := 2, pos := 3, env := pEnv4 } :: wFr2 :: c₁' :: rest₁ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hr.opsPush (opsPush_b2 (opsFns l))
                          (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrSzS4, Lir.Arg.eval, pEnv4, hst2])
                      let wEnv3 := wEnv.insert 3 vArr
                      let wFr3 : Lir.Frame := { wFr0 with label := 2, pos := 1, env := wEnv3, dsts := [] }
                      have hp2r : Lir.semStep raw { mem := mem2, ctx, stack := { pFr0 with label := 2, pos := 3, env := pEnv4 } :: wFr2 :: c₁' :: rest₁ } =
                          .next { mem := mem2, ctx, stack := wFr3 :: c₁' :: rest₁ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_ret_caller hr.opsPush (opsPush_b2 (opsFns l))
                          (by simp) rfl (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv4, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                          (by simp [wFr2, Lir.bindParams, wFr3, wEnv3])
                      have hwRet : Lir.semStep raw { mem := mem2, ctx, stack := wFr3 :: c₁' :: rest₁ } =
                          .next { mem := mem2, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_ret_caller hr.wrapPush (wrapPush_b2 (wrapperFns l))
                          (by simp [wFr3]) rfl (by simp only [Lir.evalArgs, Lir.Arg.eval, wFr3, wEnv3, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                          (by simp [c₁', Lir.bindParams])
                      -- inl: b2 -> b3, store elem, newSz := sz + 1, store sz, jump joinLbl [vArr]
                      have hinl2br : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e3 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e3 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := e3 }) hF' hb2 rfl rfl (by simp [Lir.Arg.eval, htSzE3]; rfl) (by simp [Lir.Arg.eval, htCapE3]; rfl)]
                        rw [hroom]; simp only [↓reduceIte]
                        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb3 (by simp [Lir.bindParams]; rfl)]
                        have hle : decide (fr₂.label + 3 ≤ fr₂.label + 2) = false := decide_eq_false (by simp)
                        simp [hle]
                      have haddrElemI3 : Lir.Addr.eval e3 ctx (elemAddr arr tSz) = some (vArr + sz * 8 + 24) :=
                        elemAddr_eval e3 ctx arr tSz vArr sz harrE3 htSzE3
                      have hinl3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e3 } :: rest₂ } =
                          .next { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e3 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hb3 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrElemI3, Lir.Arg.eval, htValE3, hst1])
                      let e4 := e3.insert tNewSz newSz
                      have hag4 : AgreeBelow (freshBase F) fr₁.env e4 := hag3.insert_ge (by have := hTmpGe; omega) newSz
                      have harrE4 : e4[arr]? = some vArr := by rw [← hag4 arr harrLt]; exact harr₁
                      have hinl3b : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e3 } :: rest₂ } =
                          .next { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 2, env := e4 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hb3 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htSzE3, e4, newSz])
                      have haddrSzI4 : Lir.Addr.eval e4 ctx (cellAddr arr 8) = some (vArr + Lir.dispWord 8) :=
                        addr_cell e4 ctx arr vArr 8 harrE4
                      have hinl3c : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 2, env := e4 } :: rest₂ } =
                          .next { mem := mem2, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 3, env := e4 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hb3 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrSzI4, Lir.Arg.eval, e4, hst2])
                      have hinl3j : Lir.semStep inl { mem := mem2, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 3, env := e4 } :: rest₂ } =
                          .next { mem := mem2, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := e4.insert dst vArr } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        change Lir.step inl _ = _
                        rw [step_jump_ok (fr := { fr₂ with label := fr₂.label + 3, pos := 3, env := e4 }) (vals := [vArr]) (ρ' := e4.insert dst vArr) hF' hb3 (by simp) rfl
                          (by simp [Lir.evalArgs, Lir.Arg.eval, harrE4]) hjbGet (by simp [hjbParams, Lir.bindParams])]
                        have hle : decide (fr₂.label + 5 ≤ fr₂.label + 3) = false := decide_eq_false (by simp)
                        rw [hle]
                      exact .sync hraw1
                        (.free hw0 (.charge hwCall (.free hp0a (.free hp0b (.free hp0c (.free hp0br (.free hp1br
                          (.free hp2a (.free hp2b (.free hp2c (.free hp2r (.single hwRet))))))))))))
                        hinl0a (.free hinl0b (.free hinl1a (.free hinl1b (.free hinl1c (.free hinl1br
                          (.free hinl2br (.free hinl3a (.free hinl3b (.free hinl3c (.single hinl3j))))))))))
                        (by simp)
                        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hag4.insert_same dst vArr) hdst₂) hrest,
                          fun _ _ h => by cases h; rfl⟩
                · -- Unique but full (sz >= cap): inl takes cold fallback b4 calling wrapPush!
                  have hroomF : Lir.Cond.holds .ult .w64 sz cap = false := Bool.eq_false_iff.mpr hroom
                  have hinl2br : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e3 } :: rest₂ } =
                      .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 } :: rest₂ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := e3 }) hF' hb2 rfl rfl (by simp [Lir.Arg.eval, htSzE3]; rfl) (by simp [Lir.Arg.eval, htCapE3]; rfl)]
                    rw [hroomF]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb4 (by simp [Lir.bindParams]; rfl)]
                    have hle : decide (fr₂.label + 4 ≤ fr₂.label + 2) = false := decide_eq_false (by simp)
                    simp [hle]
                  have hinlCall : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 } :: rest₂ } =
                      .next { mem, ctx, stack := wFr0 :: { fr₂ with label := fr₂.label + 4, pos := 1, env := e3, dsts := [tRes] } :: rest₂ } true := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_call (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 }) hF' hb4 (by simp) rfl
                      (by simp [Lir.evalArgs, Lir.Arg.eval_v, harrE3, htValE3]; rfl)
                      (by dsimp only [inl]; simp [Lir.enter, inlineProgram_wrapPush l raw hr, wrapPush, Lir.bindParams, wFr0, wEnv])
                  exact .sync hraw1 (.refl _)
                    hinl0a (.free hinl0b (.free hinl1a (.free hinl1b (.free hinl1c (.free hinl1br (.free hinl2br (.single hinlCall)))))))
                    (by simp)
                    ⟨rfl, rfl, .cons (.runtime (by dsimp only [wFr0, arrOpWrapperId, arrBase, Layout.init, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
                      (.consColdRedirect hlt hfn hF rfl rfl (by have := hTmpGe; omega)
                        ⟨rfl, rfl⟩ (by simp) hb4 rfl rfl ⟨jb, hjbGet, hjbParams⟩ hcpNext hag3 hrest),
                      fun _ _ h => by cases h; rfl⟩
              · -- Shared or static (rc != 0): inl takes cold fallback b4 calling wrapPush!
                have huniqF : Lir.Cond.holds .eq .w32 rc 0 = false := Bool.eq_false_iff.mpr huniq
                have hinl1br : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, e3]; rfl) (by simp [Lir.Arg.eval]; rfl)]
                  rw [huniqF]; simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; rfl) hb4 (by simp [Lir.bindParams]; rfl)]
                  have hle : decide (fr₂.label + 4 ≤ fr₂.label + 1) = false := decide_eq_false (by simp)
                  simp [hle]
                have hinlCall : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 } :: rest₂ } =
                    .next { mem, ctx, stack := wFr0 :: { fr₂ with label := fr₂.label + 4, pos := 1, env := e3, dsts := [tRes] } :: rest₂ } true := by
                  apply Lir.semStep_next.mpr
                  exact Lir.step_call (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 }) hF' hb4 (by simp) rfl
                    (by simp [Lir.evalArgs, Lir.Arg.eval_v, harrE3, htValE3]; rfl)
                    (by dsimp only [inl]; simp [Lir.enter, inlineProgram_wrapPush l raw hr, wrapPush, Lir.bindParams, wFr0, wEnv])
                exact .sync hraw1 (.refl _)
                  hinl0a (.free hinl0b (.free hinl1a (.free hinl1b (.free hinl1c (.free hinl1br (.single hinlCall))))))
                  (by simp)
                  ⟨rfl, rfl, .cons (.runtime (by dsimp only [wFr0, arrOpWrapperId, arrBase, Layout.init, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
                    (.consColdRedirect hlt hfn hF rfl rfl (by have := hTmpGe; omega)
                      ⟨rfl, rfl⟩ (by simp) hb4 rfl rfl ⟨jb, hjbGet, hjbParams⟩ hcpNext hag3 hrest),
                    fun _ _ h => by cases h; rfl⟩

/-! ## Section 7: Whole-Program Step Matching (`step_match`) -/

private theorem takeEdge_match {l : Layout} {raw : Lir.Program} {F : Lir.Func} {B : Lir.Block}
    {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame} {mem : X86.Memory} {ctx : Lir.Word}
    {env₁ env₂ : Lir.Env} {e : Lir.Edge}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hB : F.blocks[fr₁.label]? = some B)
    (hlblEnd : fr₂.label = newLabel l F fr₁.label + blockExtra l B)
    (hagree : AgreeBelow (freshBase F) env₁ env₂)
    (hdsts : fr₂.dsts = fr₁.dsts) (hdst0 : fr₁.dsts = [])
    (heLt : edgeMax e 0 < freshBase F)
    (hstep₁ : Lir.step raw { mem, ctx, stack := fr₁ :: rest₁ } =
      Lir.takeEdge F { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ env₁ e)
    (hstep₂ : Lir.step (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
      Lir.takeEdge (inlineFunc l F) { mem, ctx, stack := fr₂ :: rest₂ } fr₂ rest₂ env₂
        (relabelEdge (newLabel l F) e))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  have hargsEq : Lir.evalArgs env₁ e.args = Lir.evalArgs env₂ e.args := hagree.evalArgs_eq heLt
  cases hargs : Lir.evalArgs env₁ e.args with
  | none => exact .rawStuck (by rw [hstep₁]; unfold Lir.takeEdge; simp [hargs])
  | some vs =>
    cases hT : F.blocks[e.target]? with
    | none => exact .rawStuck (by rw [hstep₁]; unfold Lir.takeEdge; simp [hargs, hT])
    | some T =>
      cases hbp₁ : Lir.bindParams env₁ T.params vs with
      | none => exact .rawStuck (by rw [hstep₁]; unfold Lir.takeEdge; simp [hargs, hT, hbp₁])
      | some env₁' =>
        obtain ⟨env₂', hbp₂, hag'⟩ := (AgreeBelow.bindParams_agree T.params vs hagree).1 env₁' hbp₁
        obtain ⟨T', hT', hT'p⟩ := ChunkPos.entry_params l F hT
        have hchg : decide (newLabel l F e.target ≤ fr₂.label) = decide (e.target ≤ fr₁.label) := by
          rw [hlblEnd]; exact newLabel_end_le_iff l F hB
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
            .next { mem, ctx, stack := { fr₁ with label := e.target, pos := 0, env := env₁' } :: rest₁ }
              (decide (e.target ≤ fr₁.label)) :=
          Lir.semStep_next.mpr (by rw [hstep₁]; exact Lir.takeEdge_ok hargs hT hbp₁)
        have hs₂ : Lir.semStep (inlineProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := newLabel l F e.target, pos := 0, env := env₂' } :: rest₂ }
              (decide (e.target ≤ fr₁.label)) := by
          apply Lir.semStep_next.mpr
          rw [hstep₂, ← hchg]
          exact Lir.takeEdge_ok (s := { mem, ctx, stack := fr₂ :: rest₂ }) (vals := vs)
            (by simp [relabelEdge, ← hargsEq, hargs]) hT' (by rw [hT'p]; exact hbp₂)
        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
          ⟨rfl, rfl, .cons (.source hlt hfn hF (ChunkPos.entry l F hT) hag' hdsts) hrest,
            fun _ _ h => by cases h; exact hdst0⟩

/-- Every step from a related state pair matches (`MatchedStep`). -/
theorem step_match {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {s₁ s₂ : Lir.State} (hrel : StateRel l raw s₁ s₂) :
    MatchedStep l raw s₁ s₂ := by
  let inl := inlineProgram l raw
  obtain ⟨mem₁, ctx₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, stack₂⟩ := s₂
  obtain ⟨hmem, hctx, hstack, htop⟩ := hrel
  dsimp only at hmem hctx hstack htop
  subst hmem; subst hctx
  cases hstack with
  | nil =>
    exact .rawStuck (by simp [Lir.step])
  | consDecSlow hwrap =>
    have h0 := htop _ _ rfl
    -- impossible? Wait: wrapFr.dsts = [] is valid, let's handle or note it never happens at top unless decProc returned!
    -- Wait: when decProc returns, `finish_ret_step` already popped `wrapFr` in the SAME `MatchedStep`!
    -- Still, `consDecSlow` CAN be on top if we didn't restrict; let's handle it directly!
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst x inLbl hlt hfn hF hdsts₁ hdsts₂ hfree hfreeBlk hjoinBlk hcpNext hagree hrest'
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, _⟩
    rcases hfree with ⟨hfLbl, hfPos⟩
    obtain ⟨jb, hjbGet, hjbParams, hjbSz, hjbStmt⟩ := hjoinBlk
    have hF' : inl.funcs[c₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
    have hrawRet : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := wrapFr :: c₁ :: rs₁ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₁ with env := c₁.env.insert dst 1, dsts := [] } :: rs₁ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_ret_caller (vals := [1]) (by rw [hwFn]; exact hr.decWrap)
        (by rw [hwLbl]; exact decWrap_b0 l.decProc)
        (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]) (by simp [hdsts₁, Lir.bindParams])
    have hinlJmp : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := c₂ :: rs₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := inLbl + 5, pos := 0 } :: rs₂ } false := by
      apply Lir.semStep_next.mpr
      change Lir.step inl _ = _
      rw [step_jump_ok (vals := []) (ρ' := c₂.env) hF' (by rw [hfLbl]; exact hfreeBlk) (by simp [hfPos]) rfl
        (by simp [Lir.evalArgs]) hjbGet (by simp [hjbParams, Lir.bindParams])]
      rw [hfLbl]
      have hle : decide (inLbl + 5 ≤ inLbl + 2) = false := decide_eq_false (by simp)
      rw [hle]
    have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
      rw [Array.getElem?_eq_getElem hjbSz] at hjbStmt; exact Option.some.inj hjbStmt
    have hinlAsgn : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := inLbl + 5, pos := 0 } :: rs₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := inLbl + 5, pos := 1, env := c₂.env.insert dst 1 } :: rs₂ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
    exact .sync hrawRet (.refl _) hinlJmp (.single hinlAsgn) (by decide)
      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdsts₂) hrest', fun _ _ h => by cases h; rfl⟩
  | consArrSetDec hwrap hlt hfn hF hdsts₁ hdsts₂ hdecPos hdecBlk harr hjoinBlk hcpNext hagree hrest' =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst arr tOld vArr inLbl
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, _, hw4⟩
    rcases hdecPos with ⟨hdLbl, hdPos⟩
    obtain ⟨jb, hjbGet, hjbParams⟩ := hjoinBlk
    have hF' : inl.funcs[c₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
    have hrawRet : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := wrapFr :: c₁ :: rs₁ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₁ with env := c₁.env.insert dst vArr, dsts := [] } :: rs₁ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_ret_caller (vals := [vArr]) (by rw [hwFn]; exact hr.wrapSet)
        (by rw [hwLbl]; exact wrapSet_b2 (wrapperFns l))
        (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, hw4]) (by simp [hdsts₁, Lir.bindParams])
    have hinlJmp : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := c₂ :: rs₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := inLbl + 7, pos := 0, env := c₂.env.insert dst vArr } :: rs₂ } false := by
      apply Lir.semStep_next.mpr
      change Lir.step inl _ = _
      rw [step_jump_ok (vals := [vArr]) (ρ' := c₂.env.insert dst vArr) hF' (by rw [hdLbl]; exact hdecBlk) (by simp [hdPos]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, harr]) hjbGet (by simp [hjbParams, Lir.bindParams])]
      rw [hdLbl]
      have hle : decide (inLbl + 7 ≤ inLbl + 4) = false := decide_eq_false (by simp)
      rw [hle]
    exact .sync hrawRet (.refl _) hinlJmp (.refl _) (by decide)
      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst vArr) hdsts₂) hrest', fun _ _ h => by cases h; rfl⟩
  | consColdRedirect hlt hfn hF hdsts₁ =>
    -- Impossible at top of stack since topDsts says c₁.dsts = [] while hdsts₁ says c₁.dsts = [dst]!
    have h0 := htop _ _ rfl
    rw [hdsts₁] at h0; cases h0
  | cons hfr hrest =>
    rename_i fr₁ fr₂ rest₁ rest₂
    have hdst0 : fr₁.dsts = [] := htop fr₁ rest₁ rfl
    cases hfr with
    | runtime hge =>
      have hget := inlineProgram_get_ge l raw hge
      cases hF : raw.funcs[fr₁.fn]? with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF])
      | some F =>
        have hF' : inl.funcs[fr₁.fn]? = some F := by rw [hget, hF]
        cases hB : F.blocks[fr₁.label]? with
        | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB])
        | some B =>
          by_cases hpos : fr₁.pos < B.body.size
          · have stepLocal : B.body[fr₁.pos].isCall = false →
                MatchedStep l raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                  { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } := by
              intro hnc
              cases hexec : B.body[fr₁.pos].exec fr₁.env mem₁ ctx₁ with
              | none =>
                exact .rawStuck (by
                  unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte]
                  cases hst : B.body[fr₁.pos] with
                  | call => simp [hst, Lir.Stmt.isCall] at hnc
                  | assign _ _ => simp [← hst, hexec]
                  | limb _ _ _ => simp [← hst, hexec]
                  | store _ _ _ => simp [← hst, hexec])
              | some pair =>
                have hs₁ : Lir.semStep raw _ = .next { mem := pair.2, ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := pair.1 } :: rest₁ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF hB hpos rfl hnc hexec)
                have hs₂ : Lir.semStep inl _ = .next { mem := pair.2, ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := pair.1 } :: rest₂ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF' hB hpos rfl hnc hexec)
                exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
                  ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; exact hdst0⟩
            cases hst : B.body[fr₁.pos] with
            | assign _ _ => exact stepLocal (by simp [hst, Lir.Stmt.isCall])
            | limb _ _ _ => exact stepLocal (by simp [hst, Lir.Stmt.isCall])
            | store _ _ _ => exact stepLocal (by simp [hst, Lir.Stmt.isCall])
            | call rs g as =>
              cases hargs : Lir.evalArgs fr₁.env as with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hst, hargs])
              | some vs =>
                obtain ⟨heFwd, heNone⟩ := enter_rel l raw (g := g) (vs := vs)
                cases hent : Lir.enter raw g vs with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hst, hargs, hent])
                | some callee₁ =>
                  obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
                  have hs₁ := Lir.semStep_next.mpr (Lir.step_call (mem := mem₁) (ctx := ctx₁) (rest := rest₁) hF hB hpos hst hargs hent)
                  have hs₂ := Lir.semStep_next.mpr (Lir.step_call (mem := mem₁) (ctx := ctx₁) (rest := rest₂) hF' hB hpos hst hargs hent₂)
                  exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
                    ⟨rfl, rfl, .cons hfrC (.cons (.runtime hge) hrest), fun _ _ h => by cases h; exact hdstC⟩
          · cases ht : B.term with
            | jump e =>
              cases hargs : Lir.evalArgs fr₁.env e.args with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, Lir.takeEdge, hargs])
              | some vs =>
                cases hT : F.blocks[e.target]? with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, Lir.takeEdge, hargs, hT])
                | some T =>
                  cases hbp : Lir.bindParams fr₁.env T.params vs with
                  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, Lir.takeEdge, hargs, hT, hbp])
                  | some env' =>
                    have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := env' } :: rest₁ } (decide (e.target ≤ fr₁.label)) := by
                      apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF, hB, hpos, ht, Lir.takeEdge, hargs, hT, hbp]
                    have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } = .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := env' } :: rest₂ } (decide (e.target ≤ fr₁.label)) := by
                      apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF', hB, hpos, ht, Lir.takeEdge, hargs, hT, hbp]
                    exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
                      ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; exact hdst0⟩
            | br c w a b' t f =>
              cases ha : a.eval fr₁.env with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha])
              | some va =>
                cases hb : b'.eval fr₁.env with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb])
                | some vb =>
                  let e := if c.holds w va vb then t else f
                  cases hargs : Lir.evalArgs fr₁.env e.args with
                  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, Lir.takeEdge, e, hargs])
                  | some vs =>
                    cases hT : F.blocks[e.target]? with
                    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, Lir.takeEdge, e, hargs, hT])
                    | some T =>
                      cases hbp : Lir.bindParams fr₁.env T.params vs with
                      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, Lir.takeEdge, e, hargs, hT, hbp])
                      | some env' =>
                        have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := env' } :: rest₁ } (decide (e.target ≤ fr₁.label)) := by
                          apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, Lir.takeEdge, e, hargs, hT, hbp]
                        have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } = .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := env' } :: rest₂ } (decide (e.target ≤ fr₁.label)) := by
                          apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF', hB, hpos, ht, ha, hb, Lir.takeEdge, e, hargs, hT, hbp]
                        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
                          ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; exact hdst0⟩
            | brOvf op x a b' ok ovf =>
              cases ha : a.eval fr₁.env with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha])
              | some va =>
                cases hb : b'.eval fr₁.env with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb])
                | some vb =>
                  let res := op.eval va vb
                  let e := if res.2 then ovf else ok
                  let env0 := fr₁.env.insert x res.1
                  cases hargs : Lir.evalArgs env0 e.args with
                  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, Lir.takeEdge, res, e, env0, hargs])
                  | some vs =>
                    cases hT : F.blocks[e.target]? with
                    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, Lir.takeEdge, res, e, env0, hargs, hT])
                    | some T =>
                      cases hbp : Lir.bindParams env0 T.params vs with
                      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, Lir.takeEdge, res, e, env0, hargs, hT, hbp])
                      | some env' =>
                        have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := env' } :: rest₁ } (decide (e.target ≤ fr₁.label)) := by
                          apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, Lir.takeEdge, res, e, env0, hargs, hT, hbp]
                        have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } = .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := env' } :: rest₂ } (decide (e.target ≤ fr₁.label)) := by
                          apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF', hB, hpos, ht, ha, hb, Lir.takeEdge, res, e, env0, hargs, hT, hbp]
                        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
                          ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; exact hdst0⟩
            | ret as =>
              cases hargs : Lir.evalArgs fr₁.env as with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs])
              | some vs =>
                exact finish_ret_step (hr := hr) (vs := vs)
                  (by unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte, ht, hargs]; rfl)
                  (by change Lir.step inl _ = _; unfold Lir.step; simp only [hF', hB, hpos, ↓reduceDIte, ht, hargs]; rfl) hrest
            | tail g as =>
              cases hargs : Lir.evalArgs fr₁.env as with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs])
              | some vs =>
                obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
                cases hent : Lir.enter raw g vs with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs, hent])
                | some callee₁ =>
                  obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
                  have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: rest₁ } true := by
                    apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF, hB, hpos, ht, hargs, hent]
                  have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } = .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: rest₂ } true := by
                    apply Lir.semStep_next.mpr; unfold Lir.step; simp only [hF', hB, hpos, ↓reduceDIte, ht, hargs, Option.bind_eq_bind, Option.bind_some]; dsimp only [inl]; rw [hent₂]
                  exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
                    ⟨rfl, rfl, .cons hfrC hrest, fun _ _ h => by cases h; exact hdstC⟩
            | fail r =>
              refine .sameFinal (r := .resource r) ?_ ?_
              · rw [Lir.semStep]; unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte, ht]; exact .fail
              · change Sem.Final (Lir.semStep inl _) _; rw [Lir.semStep]; unfold Lir.step; simp only [hF', hB, hpos, ↓reduceDIte, ht]; exact .fail
            | trap =>
              refine .sameFinal (r := .trap) ?_ ?_
              · rw [Lir.semStep]; unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte, ht]; exact .trap
              · change Sem.Final (Lir.semStep inl _) _; rw [Lir.semStep]; unfold Lir.step; simp only [hF', hB, hpos, ↓reduceDIte, ht]; exact .trap
    | emptySource hlt hF hnone =>
      exact .rawStuck (by unfold Lir.step; simp [hF, hnone])
    | source hlt hfn hF hcp hagree hdsts =>
      rename_i F B
      have hF' : inl.funcs[fr₂.fn]? = some (inlineFunc l F) := by rw [hfn, inlineProgram_get_lt l raw hlt, hF]; rfl
      by_cases hpos : fr₁.pos < B.body.size
      · cases hcls : classify l B.body[fr₁.pos] with
        | none =>
          obtain ⟨⟨blk, hblk, hinPosLt, hstmt2⟩, hcpNext⟩ := hcp.stmt_none hpos hcls
          have hstmt2' : blk.body[fr₂.pos] = B.body[fr₁.pos] := by
            rw [Array.getElem?_eq_getElem hinPosLt] at hstmt2; exact Option.some.inj hstmt2
          have hstmtLt : stmtMax B.body[fr₁.pos] 0 < freshBase F := by
            have := stmt_le_maxVReg hcp.hB (Array.mem_toList_iff.mpr (Array.getElem_mem hpos))
            unfold freshBase; omega
          have stepLocalSrc : B.body[fr₁.pos].isCall = false →
              MatchedStep l raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } := by
            intro hnc
            cases hexec₁ : B.body[fr₁.pos].exec fr₁.env mem₁ ctx₁ with
            | none =>
              exact .rawStuck (by
                unfold Lir.step; simp only [hF, hcp.hB, hpos, ↓reduceDIte]
                cases hst : B.body[fr₁.pos] with
                | call => simp [hst, Lir.Stmt.isCall] at hnc
                | assign _ _ => simp [← hst, hexec₁]
                | limb _ _ _ => simp [← hst, hexec₁]
                | store _ _ _ => simp [← hst, hexec₁])
            | some pair =>
              obtain ⟨env₂', hexec₂, hag'⟩ := (hagree.stmt_exec hstmtLt mem₁ ctx₁).1 pair.1 pair.2 hexec₁
              have hs₁ : Lir.semStep raw _ = .next { mem := pair.2, ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := pair.1 } :: rest₁ } false :=
                Lir.semStep_next.mpr (Lir.step_stmt hF hcp.hB hpos rfl hnc hexec₁)
              have hs₂ : Lir.semStep inl _ = .next { mem := pair.2, ctx := ctx₁, stack := { fr₂ with pos := fr₂.pos + 1, env := env₂' } :: rest₂ } false :=
                Lir.semStep_next.mpr (Lir.step_stmt hF' hblk hinPosLt hstmt2' hnc hexec₂)
              exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
                ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdsts) hrest, fun _ _ h => by cases h; exact hdst0⟩
          cases hst : B.body[fr₁.pos] with
          | assign _ _ => exact stepLocalSrc (by simp [hst, Lir.Stmt.isCall])
          | limb _ _ _ => exact stepLocalSrc (by simp [hst, Lir.Stmt.isCall])
          | store _ _ _ => exact stepLocalSrc (by simp [hst, Lir.Stmt.isCall])
          | call rs g as =>
            have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hst]; exact Array.getElem_mem hpos))
            have hargsEq : Lir.evalArgs fr₁.env as = Lir.evalArgs fr₂.env as := hagree.evalArgs_eq hargsLt
            cases hargs : Lir.evalArgs fr₁.env as with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, hst, hargs])
            | some vs =>
              obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
              cases hent : Lir.enter raw g vs with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, hst, hargs, hent])
              | some callee₁ =>
                obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
                have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                    .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: { fr₁ with pos := fr₁.pos + 1, dsts := rs } :: rest₁ } true :=
                  Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hpos hst hargs hent)
                have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } =
                    .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: { fr₂ with pos := fr₂.pos + 1, dsts := rs } :: rest₂ } true :=
                  Lir.semStep_next.mpr (Lir.step_call hF' hblk hinPosLt (hstmt2'.trans hst) (hargsEq.symm.trans hargs) hent₂)
                exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
                  ⟨rfl, rfl, .cons hfrC (.cons (.source hlt hfn hF hcpNext hagree rfl) hrest),
                    fun _ _ h => by cases h; exact hdstC⟩
        | some site =>
          have hinv := classify_eq_some hcls
          have hdst₂ : fr₂.dsts = [] := hdsts.trans hdst0
          cases site with
          | inc dst x =>
            obtain ⟨wLit, hstmt⟩ := hinv
            exact step_inc_site hr hlt hfn hF hcp hagree hdst₂ hpos hstmt hcls hrest
          | dec dst x =>
            exact step_dec_site hr hlt hfn hF hcp hagree hdst₂ hpos hinv hcls hrest
          | arrEmpty dst cap =>
            exact step_arrEmpty_site hr hlt hfn hF hcp hagree hdst₂ hpos hinv hcls hrest
          | arrSize dst arr =>
            exact step_arrSize_site hr hlt hfn hF hcp hagree hdst₂ hpos hinv hcls hrest
          | arrGet dst arr idx =>
            exact step_arrGet_site hr hlt hfn hF hcp hagree hdst₂ hpos hinv hcls hrest
          | arrSet dst arr idx val =>
            exact step_arrSet_site hr hlt hfn hF hcp hagree hdst₂ hpos hinv hcls hrest
          | arrPush dst arr val =>
            exact step_arrPush_site hr hlt hfn hF hcp hagree hdst₂ hpos hinv hcls hrest
      · -- Block terminator
        have hposGe : B.body.size ≤ fr₁.pos := Nat.le_of_not_lt hpos
        obtain ⟨blk, hblk, hlblEnd, hinPosEq, htermEq⟩ := hcp.end_block hposGe
        have hinPosGe : ¬ (fr₂.pos < blk.body.size) := by omega
        have htermLt : termMax B.term 0 < freshBase F := by
          have := term_le_maxVReg hcp.hB; unfold freshBase; omega
        cases ht : B.term with
        | jump e =>
          rw [ht] at htermLt
          exact takeEdge_match hlt hfn hF hcp.hB hlblEnd hagree hdsts hdst0 htermLt
            (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht])
            (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]) hrest
        | br c w a b' t f =>
          rw [ht] at htermLt
          have haLt : argMax a 0 < freshBase F :=
            Nat.lt_of_le_of_lt (le_argMax a 0 |> fun _ =>
              Nat.le_trans (Nat.le_refl _) (Nat.le_trans (le_argMax b' _) (Nat.le_trans (le_edgeMax t _) (le_edgeMax f _)))) htermLt
          have hbLt : argMax b' 0 < freshBase F := by
            have h1 := le_edgeMax f (edgeMax t (argMax b' (argMax a 0)))
            have h2 := le_edgeMax t (argMax b' (argMax a 0))
            have h3 : argMax b' 0 ≤ argMax b' (argMax a 0) := by cases b' <;> simp [argMax] <;> omega
            exact Nat.lt_of_le_of_lt (Nat.le_trans h3 (Nat.le_trans h2 h1)) htermLt
          have haEq : a.eval fr₁.env = a.eval fr₂.env := hagree.arg_eval haLt
          have hbEq : b'.eval fr₁.env = b'.eval fr₂.env := hagree.arg_eval hbLt
          cases ha : a.eval fr₁.env with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha])
          | some va =>
            cases hb : b'.eval fr₁.env with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb])
            | some vb =>
              have htLt : edgeMax t 0 < freshBase F :=
                (edge_lt_of_chain (Nat.lt_of_le_of_lt (le_edgeMax f _) htermLt)).1
              have hfLt : edgeMax f 0 < freshBase F := (edge_lt_of_chain htermLt).1
              by_cases hc : c.holds w va vb = true
              · exact takeEdge_match hlt hfn hF hcp.hB hlblEnd hagree hdsts hdst0 htLt
                  (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb, hc])
                  (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [← haEq, ha, ← hbEq, hb, hc]) hrest
              · have hcF : c.holds w va vb = false := Bool.eq_false_iff.mpr hc
                exact takeEdge_match hlt hfn hF hcp.hB hlblEnd hagree hdsts hdst0 hfLt
                  (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb, hcF])
                  (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [← haEq, ha, ← hbEq, hb, hcF]) hrest
        | brOvf op x a b' ok ovf =>
          rw [ht] at htermLt
          have haLt : argMax a 0 < freshBase F := by
            have h1 : argMax a 0 ≤ argMax a (max 0 x) := by cases a <;> simp [argMax] <;> omega
            exact Nat.lt_of_le_of_lt (Nat.le_trans h1
              (Nat.le_trans (le_argMax b' _) (Nat.le_trans (le_edgeMax ok _) (le_edgeMax ovf _)))) htermLt
          have hbLt : argMax b' 0 < freshBase F := by
            have h1 : argMax b' 0 ≤ argMax b' (argMax a (max 0 x)) := by cases b' <;> simp [argMax] <;> omega
            exact Nat.lt_of_le_of_lt (Nat.le_trans h1
              (Nat.le_trans (le_edgeMax ok _) (le_edgeMax ovf _))) htermLt
          have haEq : a.eval fr₁.env = a.eval fr₂.env := hagree.arg_eval haLt
          have hbEq : b'.eval fr₁.env = b'.eval fr₂.env := hagree.arg_eval hbLt
          cases ha : a.eval fr₁.env with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha])
          | some va =>
            cases hb : b'.eval fr₁.env with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb])
            | some vb =>
              have hokLt : edgeMax ok 0 < freshBase F :=
                (edge_lt_of_chain (Nat.lt_of_le_of_lt (le_edgeMax ovf _) htermLt)).1
              have hovfLt : edgeMax ovf 0 < freshBase F := (edge_lt_of_chain htermLt).1
              cases hres : op.eval va vb with
              | mk val ovfFlag =>
                cases ovfFlag with
                | true =>
                  exact takeEdge_match hlt hfn hF hcp.hB hlblEnd (hagree.insert_same x val) hdsts hdst0 hovfLt
                    (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb, hres])
                    (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [← haEq, ha, ← hbEq, hb, hres]) hrest
                | false =>
                  exact takeEdge_match hlt hfn hF hcp.hB hlblEnd (hagree.insert_same x val) hdsts hdst0 hokLt
                    (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb, hres])
                    (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [← haEq, ha, ← hbEq, hb, hres]) hrest
        | ret as =>
          rw [ht] at htermLt
          have hargsEq : Lir.evalArgs fr₁.env as = Lir.evalArgs fr₂.env as := hagree.evalArgs_eq htermLt
          cases hargs : Lir.evalArgs fr₁.env as with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs])
          | some vs =>
            exact finish_ret_step (hr := hr) (vs := vs)
              (by unfold Lir.step; simp only [hF, hcp.hB, hpos, ↓reduceDIte, ht, hargs]; rfl)
              (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp only [← hargsEq, hargs]; rfl) hrest
        | tail g as =>
          rw [ht] at htermLt
          have hargsEq : Lir.evalArgs fr₁.env as = Lir.evalArgs fr₂.env as := hagree.evalArgs_eq htermLt
          cases hargs : Lir.evalArgs fr₁.env as with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs])
          | some vs =>
            obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
            cases hent : Lir.enter raw g vs with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs, hent])
            | some callee₁ =>
              obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
              have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                  .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: rest₁ } true := by
                apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs, hent]
              have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } =
                  .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: rest₂ } true := by
                apply Lir.semStep_next.mpr; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [← hargsEq, hargs]; dsimp only [inl]; rw [hent₂]
              exact .sync hs₁ (.refl _) hs₂ (.refl _) (by omega)
                ⟨rfl, rfl, .cons hfrC hrest, fun _ _ h => by cases h; exact hdstC⟩
        | fail r =>
          refine .sameFinal (r := .resource r) ?_ ?_
          · rw [Lir.semStep]; unfold Lir.step; simp [hF, hcp.hB, hpos, ht]; exact .fail
          · rw [Lir.semStep, Lir.step_fail hF' hblk hinPosEq (by rw [htermEq, ht]; rfl)]; exact .fail
        | trap =>
          refine .sameFinal (r := .trap) ?_ ?_
          · rw [Lir.semStep]; unfold Lir.step; simp [hF, hcp.hB, hpos, ht]; exact .trap
          · rw [Lir.semStep, Lir.step_trap hF' hblk hinPosEq (by rw [htermEq, ht]; rfl)]; exact .trap

/-! ## Section 8: Forward/Backward Clocked Runs & Top-Level `inlineProgram_sim` -/

theorem forward_run {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw) :
    ∀ fuel k s₁ s₂ r, StateRel l raw s₁ s₂ →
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
    | @sameOom c₁ _ hoom₁ hoom₂ =>
      have h2 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) (.resource .heap) := hoom₁.mono (by simp) (Nat.le_max_right k c₁)
      have h1 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) r := hr1.mono hnt (Nat.le_max_left k c₁)
      have heq := h1.det h2; subst heq
      exact ⟨0, .resource .heap, hoom₂, .resource .heap⟩
    | @sameTrap c₁ _ htrap₁ htrap₂ =>
      have h2 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) .trap := htrap₁.mono (by simp) (Nat.le_max_right k c₁)
      have h1 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) r := hr1.mono hnt (Nat.le_max_left k c₁)
      have heq := h1.det h2; subst heq
      exact ⟨0, .trap, htrap₂, .trap⟩
    | sync hs₁ hstar₁ hs₂ hstar₂ _ hrel' =>
      obtain ⟨fuel', k', hflt, _, hrun'⟩ := runClocked_star_inv_lt hs₁ hstar₁ hrun hnt
      obtain ⟨k₂, r₂, hreach₂, href⟩ := ih fuel' hflt k' _ _ r hrel' hrun' hnt hns
      exact ⟨_, r₂, reaches_of_star_reaches (Sem.Star.head hs₂ hstar₂) hreach₂, href⟩

theorem backward_run {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw) :
    ∀ fuel k s₁ s₂ r, StateRel l raw s₁ s₂ →
      Sem.runClocked (Lir.semStep (inlineProgram l raw)) fuel k s₂ = r →
      r ≠ .timeout → (∀ fail, r ≠ .resource fail) →
      ∃ r₁, r₁ ≠ .timeout ∧ Sem.Reaches (Lir.semStep raw) s₁ (k + 3 * fuel) r₁ := by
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
    | sameOom hc hoom₁ hoom₂ =>
      have h2 := hoom₂.mono (by simp) (Nat.zero_le k)
      exact absurd (hr2.det h2) (hnr .heap)
    | sameTrap hc htrap₁ htrap₂ =>
      exact ⟨.trap, by simp, htrap₁.mono (by simp) (by omega)⟩
    | @sync s₁' s₂' s₁'' s₂'' b₁ b₂ c₁ c₂ hs₁ hstar₁ hs₂ hstar₂ hchg hrel' =>
      obtain ⟨fuel', k', hflt, hkEq, hrun'⟩ := runClocked_star_inv_lt hs₂ hstar₂ hrun hnt
      obtain ⟨r₁, hr₁nt, hreach₁⟩ := ih fuel' hflt k' s₁'' s₂'' r hrel' hrun' hnt hnr
      have htotal := reaches_of_star_reaches (Sem.Star.head hs₁ hstar₁) hreach₁
      exact ⟨r₁, hr₁nt, htotal.mono hr₁nt (by cases b₁ <;> cases b₂ <;> simp_all <;> omega)⟩

/-- **Top-level LIR-to-LIR simulation for `ArrayInline.inlineProgram`:**
for any raw certified RC array LIR program satisfying `ArrRuntimeFuncs l raw`,
`ArrayInline.inlineProgram l raw` simulates `raw` with exact result equality (`Eq`). -/
theorem inlineProgram_sim {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Sem.Sim Eq (fun k => k + 3 * Lir.fuelFor (inlineProgram l raw) k)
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
    have hinit₁ : Lir.State.initial raw args mem ctx = some s₁ := by
      simp [Lir.State.initial, hent, s₁]
    have hinit₂ : Lir.State.initial inl args mem ctx = some s₂ := by
      simp [Lir.State.initial, hmain, inl, hent₂, s₂]
    have hruns₁ := Lir.runs_eval hinit₁
    have hruns₂ := Lir.runs_eval hinit₂
    have hrel : StateRel l raw s₁ s₂ :=
      ⟨rfl, rfl, .cons hfr .nil, fun _ _ h => by cases h; exact hdst₁⟩
    exact {
      forward := fun k hk => by
        by_cases hst : Lir.eval raw k args mem ctx = .stuck
        · exact ⟨0, hst ▸ .stuck⟩
        · have hrun : Sem.runClocked (Lir.semStep raw) (Lir.fuelFor raw k) k s₁ =
              Lir.eval raw k args mem ctx := by
            rw [Lir.eval_eq, hinit₁]
          obtain ⟨k', r₂, hreach₂, href⟩ := forward_run hr (Lir.fuelFor raw k) k s₁ s₂ _ hrel hrun hk hst
          exact ⟨k', hruns₂.eq hreach₂ ▸ href⟩
      timeout := fun k hk => by
        by_cases hto : Lir.eval inl k args mem ctx = .timeout
        · exact .inl hto
        · by_cases hres : ∃ fail, Lir.eval inl k args mem ctx = .resource fail
          · exact .inr hres
          · have hres' : ∀ fail, Lir.eval inl k args mem ctx ≠ .resource fail :=
              fun fail h => hres ⟨fail, h⟩
            have hrun₂ : Sem.runClocked (Lir.semStep inl) (Lir.fuelFor inl k) k s₂ =
                Lir.eval inl k args mem ctx := by
              rw [Lir.eval_eq, hinit₂]
            obtain ⟨r₁, hr₁nt, hreach₁⟩ := backward_run hr (Lir.fuelFor inl k) k s₁ s₂ _ hrel hrun₂ hto hres'
            have hto₁ : Sem.Reaches (Lir.semStep raw) s₁ (k + 3 * Lir.fuelFor inl k) .timeout :=
              hk ▸ hruns₁ (k + 3 * Lir.fuelFor inl k)
            exact absurd (hreach₁.det hto₁) hr₁nt }

/-- Target-indexed clock map for `ArrayInline.inlineProgram` + `splitCriticalEdges`. -/
def arrInlineClock (p : Lir.Program) (k : Nat) : Nat := k + 3 * Lir.fuelFor p k

/-- Entry clock map composing `Nat.succ` with `arrInlineClock`. -/
def arrInlineEntryClock (p : Lir.Program) (k : Nat) : Nat := Nat.succ (arrInlineClock p k)

/-- `rawPublicArrProgram` satisfies `ArrRuntimeFuncs l` whenever `funcs.length = l.sourceCount`. -/
theorem rawPublicArrProgram_arrRuntimeFuncs {l : Layout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    ArrRuntimeFuncs l (IxCC.Cfg.Rc.Proof.Array.rawPublicArrProgram l funcs main ll) := by
  have hbase := fun k hk => IxCC.Cfg.Rc.Proof.Array.arrRaw_arrayProc (l := l) (funcs := funcs) hlen main k hk ll
  refine ⟨
    IxCC.Cfg.Rc.Proof.Array.arrRaw_inc_wrapper hlen main ll,
    IxCC.Cfg.Rc.Proof.Array.arrRaw_dec_wrapper hlen main ll,
    IxCC.Cfg.Rc.Proof.Array.arrRaw_inc_proc hlen main ll,
    IxCC.Cfg.Rc.Proof.Array.arrRaw_dec_proc hlen main ll,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [arrOpWrapperId, ArrayNative.arrayProcs, arrBaseProcs, arrWrapperFuncs] using hbase 15 (by omega)
  · simpa [arrOpWrapperId, ArrayNative.arrayProcs, arrBaseProcs, arrWrapperFuncs] using hbase 17 (by omega)
  · simpa [arrOpWrapperId, ArrayNative.arrayProcs, arrBaseProcs, arrWrapperFuncs] using hbase 18 (by omega)
  · simpa [arrOpWrapperId, ArrayNative.arrayProcs, arrBaseProcs, arrWrapperFuncs] using hbase 19 (by omega)
  · simpa [arrOpWrapperId, ArrayNative.arrayProcs, arrBaseProcs, arrWrapperFuncs] using hbase 20 (by omega)
  · simpa [wrapperFns, ArrayNative.arrayProcs, arrBaseProcs] using hbase 5 (by omega)
  · simpa [wrapperFns, ArrayNative.arrayProcs, arrBaseProcs] using hbase 6 (by omega)
  · simpa [wrapperFns, ArrayNative.arrayProcs, arrBaseProcs] using hbase 7 (by omega)
  · simpa [wrapperFns, ArrayNative.arrayProcs, arrBaseProcs] using hbase 8 (by omega)
  · simp [IxCC.Cfg.Rc.Proof.Array.rawPublicArrProgram, ArrayNative.rawProgram, hlen]

/-- `inlineFunc` preserves `params` and calling convention `conv` verbatim. -/
theorem inlineFunc_params_conv (l : Layout) (F : Lir.Func) :
    (inlineFunc l F).params = F.params ∧ (inlineFunc l F).conv = F.conv :=
  ⟨rfl, rfl⟩

/-- Clock-weakened form of `inlineProgram_sim` for any upper bound `f`. -/
theorem inlineProgram_sim_clock {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word)
    {f : Nat → Nat} (hf : ∀ k, k + 3 * Lir.fuelFor (inlineProgram l raw) k ≤ f k) :
    Sem.Sim Eq f
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineProgram l raw) k args mem ctx) :=
  let hsim := inlineProgram_sim hr args mem ctx
  { forward := hsim.forward
    timeout := fun k hk => by
      apply hsim.timeout k
      by_cases h0 : Lir.eval raw (k + 3 * Lir.fuelFor (inlineProgram l raw) k) args mem ctx = .timeout
      · exact h0
      · have heq := Lir.eval_mono raw args mem ctx (hf k) h0
        dsimp only at heq
        rw [hk] at heq
        exact absurd heq.symm h0 }

/-- Pushing `Public.dropWrapper` commutes with `inlineProgram l` whenever `l.sourceCount ≤ p.funcs.size`. -/
theorem inlineProgram_push_ge (l : Layout) (p : Lir.Program) (f : Lir.Func)
    (hle : l.sourceCount ≤ p.funcs.size) :
    inlineProgram l { p with funcs := p.funcs.push f } =
      { inlineProgram l p with funcs := (inlineProgram l p).funcs.push f } := by
  unfold inlineProgram
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_mapIdx]
    by_cases hlt : i < p.funcs.size
    · rw [Array.getElem_push_lt hlt, Array.getElem_push_lt (by simpa using hlt)]
      simp only [Array.getElem_mapIdx]
    · have hiEq : i = p.funcs.size := by simp at hi1; omega
      subst hiEq
      have hsz : (p.funcs.mapIdx fun i F => if i < l.sourceCount then inlineFunc l F else F).size = p.funcs.size :=
        Array.size_mapIdx
      rw [Array.getElem_push_eq]
      simp only [Array.getElem_push, hsz, Nat.lt_irrefl, ↓reduceDIte, Nat.not_lt.mpr hle, ↓reduceIte]

/-- Accepted `ArrayPublic.lower` (`= ArrayInline.lowerPublic`) program with `main := root`
equals `(inlineProgram (layoutOf P) (rawPublicArrProgram (layoutOf P) funcs root ll)).splitCriticalEdges`. -/
theorem arr_inlined_program_eq {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P = .ok pairs)
    (hfn : Rt.Lower.functions (IxCC.Cfg.Rc.Proof.Array.arrTablesOf P pairs)
      (IxCC.Cfg.Rc.Native.Spec.consumed P pairs) (IxCC.Cfg.Rc.Native.Spec.rootsOf config P)
      (List.range P.base.size) = .ok funcs) (root : Nat) :
    { lowered.runtime.program with main := root } =
      (inlineProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P)
        (IxCC.Cfg.Rc.Proof.Array.rawPublicArrProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P) funcs root ll)).splitCriticalEdges := by
  obtain ⟨original, native, rfl, _⟩ := IxCC.Cfg.Rc.Proof.Array.arrayPublic_lower_parts accepted
  obtain ⟨main', pairs', funcs', _, _, _, _, _, _, _, _, _, hca', hfn', hlen, hprog, _⟩ :=
    IxCC.Cfg.Rc.Proof.Array.arrayInline_lowerNative_parts native
  rw [hca] at hca'; cases hca'
  rw [hfn] at hfn'; cases hfn'
  have hle : (IxCC.Cfg.Rc.Native.Spec.layoutOf P).sourceCount ≤
      (ArrayNative.rawProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P) funcs root ll).funcs.size := by
    simp only [IxCC.Cfg.Rc.Native.Spec.layoutOf, ArrayNative.rawProgram, List.size_toArray,
      List.length_append]
    omega
  have hpush := inlineProgram_push_ge (IxCC.Cfg.Rc.Native.Spec.layoutOf P)
    (ArrayNative.rawProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P) funcs root ll)
    (Public.dropWrapper (IxCC.Cfg.Rc.Native.Spec.layoutOf P).decProc) hle
  have hdropSplit : (Public.dropWrapper (IxCC.Cfg.Rc.Native.Spec.layoutOf P).decProc).splitCriticalEdges =
      Public.dropWrapper (IxCC.Cfg.Rc.Native.Spec.layoutOf P).decProc :=
    Public.Spec.drop_split (IxCC.Cfg.Rc.Native.Spec.layoutOf P).decProc
  have hrawMain : inlineProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P)
      (ArrayNative.rawProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P) funcs root ll) =
      { inlineProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P)
          (ArrayNative.rawProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P) funcs main' ll) with main := root } := rfl
  simp only [IxCC.Cfg.Rc.Proof.Array.rawPublicArrProgram]
  rw [hpush, hrawMain]
  simp only [Public.Spec.assemble, hprog, Lir.Program.splitCriticalEdges_eq, Array.map_push, hdropSplit]

/-- **End-to-end LIR stage simulation from `arrSourceStage` to accepted `ArrayPublic.lower`**
(`ArrayInline.lowerPublic`): composes source pruning, source critical-edge splitting,
`ArrayInline.inlineProgram_sim`, and whole-program critical-edge splitting under
`arrInlineClock lowered.runtime.program`. -/
theorem arr_inlined_eval_sim {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P = .ok pairs)
    (hfn : Rt.Lower.functions (IxCC.Cfg.Rc.Proof.Array.arrTablesOf P pairs)
      (IxCC.Cfg.Rc.Native.Spec.consumed P pairs) (IxCC.Cfg.Rc.Native.Spec.rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word) :
    Sem.Sim Eq (arrInlineClock lowered.runtime.program)
      (fun clock => Lir.eval (IxCC.Cfg.Rc.Proof.Array.arrSourceStage P
        (IxCC.Cfg.Rc.Proof.Array.arrRawSource config P pairs) root ll) clock words memory context)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory context) := by
  have hlen : funcs.length = (IxCC.Cfg.Rc.Native.Spec.layoutOf P).sourceCount := by
    simpa [IxCC.Cfg.Rc.Native.Spec.layoutOf] using (Rt.Proof.functions_spec hfn).1
  let raw := IxCC.Cfg.Rc.Proof.Array.rawPublicArrProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P) funcs root ll
  let inl := inlineProgram (IxCC.Cfg.Rc.Native.Spec.layoutOf P) raw
  have hsplit : { lowered.runtime.program with main := root } = inl.splitCriticalEdges :=
    arr_inlined_program_eq accepted hca hfn root
  have hr : ArrRuntimeFuncs (IxCC.Cfg.Rc.Native.Spec.layoutOf P) raw :=
    rawPublicArrProgram_arrRuntimeFuncs hlen root ll
  have hfuel : ∀ k, k + 3 * Lir.fuelFor inl k ≤ arrInlineClock lowered.runtime.program k := fun k => by
    have hle : Lir.fuelFor inl k ≤ Lir.fuelFor lowered.runtime.program k := by
      have h1 := IxCC.Cfg.Rc.Inline.fuelFor_le_split inl k
      rw [← hsplit] at h1
      exact h1
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 hle) k
  have hsimInl := inlineProgram_sim_clock hr words memory context hfuel
  have simOfTransfer : ∀ {A B : Lir.Program},
      (∀ clock, Lir.eval A clock words memory context ≠ .stuck →
        Lir.eval B clock words memory context = Lir.eval A clock words memory context) →
      Sem.Sim Eq id
        (fun clock => Lir.eval A clock words memory context)
        (fun clock => Lir.eval B clock words memory context) := fun htr =>
    { forward := fun clock regular =>
        ⟨clock, by
          cases hA : Lir.eval _ clock words memory context with
          | stuck => exact .stuck
          | ok v =>
            rw [htr clock (by rw [hA]; intro h; cases h), hA]
            exact .ok rfl
          | resource r =>
            rw [htr clock (by rw [hA]; intro h; cases h), hA]
            exact .resource r
          | trap =>
            rw [htr clock (by rw [hA]; intro h; cases h), hA]
            exact .trap
          | timeout => exact absurd hA regular⟩
      timeout := fun clock timedOut => by
        dsimp only [id] at timedOut
        exact .inl ((htr clock (by rw [timedOut]; intro h; cases h)).trans timedOut) }
  have hsimSplit : Sem.Sim Eq id
      (fun clock => Lir.eval inl clock words memory context)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory context) := by
    rw [hsplit]
    exact simOfTransfer fun clock hne =>
      IxCC.Cfg.Rc.Native.Spec.program_eval_transfer
        (Public.Spec.program_split inl) clock words memory context hne
  have hsimRaw : Sem.Sim Eq id
      (fun clock => Lir.eval (IxCC.Cfg.Rc.Proof.Array.arrSourceStage P
        (IxCC.Cfg.Rc.Proof.Array.arrRawSource config P pairs) root ll) clock words memory context)
      (fun clock => Lir.eval raw clock words memory context) :=
    simOfTransfer fun clock hne =>
      IxCC.Cfg.Rc.Proof.Array.arr_raw_eval_transfer hfn root words memory context clock hne
  have h12 := (Sem.Sim.comp (Lir.eval_mono inl words memory context) hsimRaw hsimInl).mono
    (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)
  exact (Sem.Sim.comp (Lir.eval_mono { lowered.runtime.program with main := root } words memory context) h12 hsimSplit).mono
    (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)

end IxCC.Cfg.Rc.ArrayInline
