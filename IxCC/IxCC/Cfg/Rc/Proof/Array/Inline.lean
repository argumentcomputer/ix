import IxCC.Cfg.Rc.ArrayInline
import IxCC.Cfg.Rc.Proof.Inline
import IxCC.Cfg.Rc.Proof.Array.Activation

/-! # Semantic Preservation of Certified RC Array Inline Fast Paths (`Cfg.Rc.ArrayInline`)

Proves `ArrayInline.inlineProgram_sim`: for any raw certified RC array LIR program whose
runtime wrappers and procedures match `ArrRuntimeFuncs l raw`, `ArrayInline.inlineProgram l raw`
simulates `raw` with exact result equality (`Eq`) and clock map
`fun k => k + 4 * Lir.fuelFor (ArrayInline.inlineProgram l raw) k`.

Covers all inlined fast-path site kinds and fused pairs over arbitrary memory, register
environments, and untrusted element-kind hints (zero heap invariants required):
1. `inc` (`l.incWrapper`) — immediate skip + inline `rc += 1` + cold overflow/static check.
2. `dec` (`l.decWrapper`) — immediate skip + single signed `rc ≤ 0` branch + cold `Gen.decArr`.
3. `alloc` (`l.allocWrapper i`) — free-list pop fast path + cold bump-pointer fallback + header/fields.
4. `arrEmpty` (`arrOpWrapperId l 0`) — evaluates `cap` and returns `1`.
5. `arrSize` (`arrOpWrapperId l 2`) — empty immediate `1` or retagged `load64 [arr + 8]`.
6. `arrGet` (`arrOpWrapperId l 3`) — empty/OOB trap + hint-ordered tag dispatch + cold wrapper fallback.
7. `arrGetInc` (`arrGet` + `inc` pair) — packed `.w8`/`.w32` skip redundant `inc` entirely; `.boxed`
   runs inline `inc`; mismatch falls back to cold `wrapGet` + `incWrapper`.
8. `arrSet` (`arrOpWrapperId l 4`) — empty/OOB trap + hint-ordered tag dispatch + unique in-place store
   + cold COW/promote fallback to `wrapSet`.
9. `arrPush` (`arrOpWrapperId l 5`) — hint-ordered tag dispatch + unique-in-capacity append +
   cold grow/promote fallback to `wrapPush`.

Also composes `inlineProgram_sim` with `Cfg.Rc.Proof.Array.Sound` to establish end-to-end
FIR → `ArrayInline.lowerPublic` LIR and x86-64 object soundness (`arr_inlined_program_eq`,
`arr_inlined_eval_sim`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.ArrayInline

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative
open IxCC.Cfg.Rc.Inline (cellAddr ctxAddr mkFieldStores argsContainVReg
  relabelEdge relabelTerm freshBase AgreeBelow
  stmt_le_maxVReg term_le_maxVReg call_args_lt_freshBase
  argMax argsMax stmtMax termMax edgeMax le_argMax le_argsMax le_stmtMax le_termMax le_edgeMax
  vreg_le_argMax mem_le_argsMax mem_le_maxList
  w32_truncate_lt w32_signedValue_lt_zero w32_signedValue_le_zero w32_eq_maxMinus1 w32_ult_maxMinus1 w32_eq_zero
  addr_cell addr_ctx runClocked_star_inv_lt reaches_of_star_reaches fuelFor_le_split
  evalIncSite evalDecSite evalAllocReserve writeFieldsMem
  exec_mkFieldStores exec_allocWrapper_stores bindParams_range_lookup
  evalArgs_length evalArgs_insert_not_mem argsContainVReg_false mkFieldStores_length)
open IxCC.Cfg.Rc.Inline.AgreeBelow (edge_lt_of_chain)
open IxCC.Rt.Rc.Array

private theorem w32_sle_zero_iff (w : Lir.Word) :
    Lir.Cond.holds .sle .w32 w 0 = true ↔
      (X86.Width.w32.truncate w).toNat = 0 ∨ 2 ^ 31 ≤ (X86.Width.w32.truncate w).toNat := by
  rw [w32_signedValue_le_zero, decide_eq_true_eq]

private theorem w32_not_sle_zero_imp_ne_zero {w : Lir.Word}
    (h : Lir.Cond.holds .sle .w32 w 0 = false) :
    (X86.Width.w32.truncate w).toNat ≠ 0 := by
  intro hz
  have := (w32_sle_zero_iff w).mpr (Or.inl hz)
  rw [h] at this; cases this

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
  allocWrap : ∀ i c, l.ctors[i]? = some c →
    p.funcs[l.allocWrapper i]? = some (allocationWrapper (l.allocProc i) c.arity)
  allocProc : ∀ i c, l.ctors[i]? = some c →
    p.funcs[l.allocProc i]? = some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag))
  wrapEmpty : p.funcs[arrOpWrapperId l 0]? = some wrapEmpty
  wrapSize : p.funcs[arrOpWrapperId l 2]? = some (wrapSize (wrapperFns l))
  wrapGet : p.funcs[arrOpWrapperId l 3]? = some (wrapGetAdaptive (adaptiveFns l))
  wrapSet : p.funcs[arrOpWrapperId l 4]? = some (wrapSetAdaptive (adaptiveFns l))
  wrapPush : p.funcs[arrOpWrapperId l 5]? = some (wrapPushAdaptive (adaptiveFns l))
  opsSize : p.funcs[(wrapperFns l).size]? = some Ops.size
  opsGet : p.funcs[(wrapperFns l).get]? = some (Ops.get .boxed)
  opsSet : p.funcs[(wrapperFns l).set]? = some (Ops.set (opsFns l) .boxed)
  opsPush : p.funcs[(wrapperFns l).push]? = some (Ops.push (opsFns l) .boxed)
  opsGetU8 : p.funcs[(u8KindFns l).get]? = some (Ops.get (.packed .w8))
  opsSetU8 : p.funcs[(u8KindFns l).set]? = some (Ops.set (u8OpsFns l) (.packed .w8))
  opsPushU8 : p.funcs[(u8KindFns l).push]? = some (Ops.push (u8OpsFns l) (.packed .w8))
  opsGetU32 : p.funcs[(u32KindFns l).get]? = some (Ops.get (.packed .w32))
  opsSetU32 : p.funcs[(u32KindFns l).set]? = some (Ops.set (u32OpsFns l) (.packed .w32))
  opsPushU32 : p.funcs[(u32KindFns l).push]? = some (Ops.push (u32OpsFns l) (.packed .w32))
  sourceBound : l.sourceCount ≤ p.funcs.size

theorem inlineProgramWith_get_lt (l : Layout) (hints : Lir.FunId → FuncHints) (p : Lir.Program)
    {f : Lir.FunId} (hf : f < l.sourceCount) :
    (inlineProgramWith l hints p).funcs[f]? = (p.funcs[f]?).map (inlineFuncWith l (hints f)) := by
  simp only [inlineProgramWith, Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [hf]

theorem inlineProgramWith_get_ge (l : Layout) (hints : Lir.FunId → FuncHints) (p : Lir.Program)
    {f : Lir.FunId} (hf : l.sourceCount ≤ f) :
    (inlineProgramWith l hints p).funcs[f]? = p.funcs[f]? := by
  simp only [inlineProgramWith, Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [Nat.not_lt.mpr hf]

theorem inlineProgram_get_lt (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : f < l.sourceCount) :
    (inlineProgram l p).funcs[f]? =
      (p.funcs[f]?).map (inlineFuncWith l (inferProgramHints l p.funcs f)) :=
  inlineProgramWith_get_lt l (inferProgramHints l p.funcs) p hf

theorem inlineProgram_get_ge (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : l.sourceCount ≤ f) :
    (inlineProgram l p).funcs[f]? = p.funcs[f]? :=
  inlineProgramWith_get_ge l (inferProgramHints l p.funcs) p hf

theorem inlineProgramWith_decProc (l : Layout) (hints : Lir.FunId → FuncHints) (p : Lir.Program)
    (hr : ArrRuntimeFuncs l p) :
    (inlineProgramWith l hints p).funcs[l.decProc]? = some Rt.Rc.Gen.decArr := by
  rw [inlineProgramWith_get_ge l hints p (by simp [Layout.decProc, Layout.incProc]; omega)]
  exact hr.decProc

theorem inlineProgramWith_incWrap (l : Layout) (hints : Lir.FunId → FuncHints) (p : Lir.Program)
    (hr : ArrRuntimeFuncs l p) :
    (inlineProgramWith l hints p).funcs[l.incWrapper]? = some (incrementWrapper l.incProc) := by
  rw [inlineProgramWith_get_ge l hints p (by simp [Layout.incWrapper])]
  exact hr.incWrap

theorem inlineProgramWith_incProc (l : Layout) (hints : Lir.FunId → FuncHints) (p : Lir.Program)
    (hr : ArrRuntimeFuncs l p) :
    (inlineProgramWith l hints p).funcs[l.incProc]? = some Rt.Rc.Procs.inc := by
  rw [inlineProgramWith_get_ge l hints p (by simp [Layout.incProc]; omega)]
  exact hr.incProc

theorem inlineProgramWith_wrapGet (l : Layout) (hints : Lir.FunId → FuncHints) (p : Lir.Program)
    (hr : ArrRuntimeFuncs l p) :
    (inlineProgramWith l hints p).funcs[arrOpWrapperId l 3]? = some (wrapGetAdaptive (adaptiveFns l)) := by
  rw [inlineProgramWith_get_ge l hints p (by simp [arrOpWrapperId, arrBase, Layout.init, Layout.incProc]; omega)]
  exact hr.wrapGet

theorem inlineProgramWith_wrapSet (l : Layout) (hints : Lir.FunId → FuncHints) (p : Lir.Program)
    (hr : ArrRuntimeFuncs l p) :
    (inlineProgramWith l hints p).funcs[arrOpWrapperId l 4]? = some (wrapSetAdaptive (adaptiveFns l)) := by
  rw [inlineProgramWith_get_ge l hints p (by simp [arrOpWrapperId, arrBase, Layout.init, Layout.incProc]; omega)]
  exact hr.wrapSet

theorem inlineProgramWith_wrapPush (l : Layout) (hints : Lir.FunId → FuncHints) (p : Lir.Program)
    (hr : ArrRuntimeFuncs l p) :
    (inlineProgramWith l hints p).funcs[arrOpWrapperId l 5]? = some (wrapPushAdaptive (adaptiveFns l)) := by
  rw [inlineProgramWith_get_ge l hints p (by simp [arrOpWrapperId, arrBase, Layout.init, Layout.incProc]; omega)]
  exact hr.wrapPush

theorem inferProgramHints_push_ge (l : Layout) (funcs : Array Lir.Func) (f : Lir.Func)
    (hle : l.sourceCount ≤ funcs.size) :
    inferProgramHints l (funcs.push f) = inferProgramHints l funcs := by
  unfold inferProgramHints
  have hex : (funcs.push f).extract 0 l.sourceCount = funcs.extract 0 l.sourceCount := by
    apply Array.ext
    · simp; omega
    · intro i hi1 hi2
      simp only [Array.getElem_extract, Nat.zero_add]
      have hilt : i < funcs.size := by simp at hi1; omega
      rw [Array.getElem_push_lt hilt]
  rw [hex]

/-! ## Section 2: `classify` and `classifyPair` Inversion Lemmas -/

private theorem classify_eq_some {l : Layout} {h : FuncHints} {s : Lir.Stmt} {site : ArrSite}
    (hc : classify l h s = some site) :
    match site with
    | .inc dst x => ∃ wLit, s = .call [dst] l.incWrapper [.v x, .imm wLit]
    | .dec dst x => s = .call [dst] l.decWrapper [.v x]
    | .alloc dst idx lay cls args =>
      ∃ c, l.ctors[idx]? = some c ∧ lay = Rt.Rc.CellLayout.ofFields c.arity c.tag ∧
        lay.cls? = some cls ∧ args.length = c.arity ∧ lay.ok = true ∧
        argsContainVReg dst args = false ∧ s = .call [dst] (l.allocWrapper idx) args
    | .arrEmpty dst cap => s = .call [dst] (arrOpWrapperId l 0) [cap]
    | .arrSize dst arr => s = .call [dst] (arrOpWrapperId l 2) [.v arr]
    | .arrGet dst arr idx _ _ => s = .call [dst] (arrOpWrapperId l 3) [.v arr, idx]
    | .arrSet dst arr idx val _ _ => s = .call [dst] (arrOpWrapperId l 4) [.v arr, idx, val]
    | .arrPush dst arr val _ _ => s = .call [dst] (arrOpWrapperId l 5) [.v arr, val] := by
  unfold classify at hc
  cases s with
  | assign _ _ => cases hc
  | limb _ _ _ => cases hc
  | store _ _ _ => cases hc
  | call rs f as =>
    cases rs with
    | nil => cases hc
    | cons d rs' =>
      cases rs' with
      | cons _ _ => cases hc
      | nil =>
        by_cases h1 : (f == l.incWrapper) = true
        · simp only [h1, ↓reduceIte] at hc
          have hf := beq_iff_eq.mp h1
          cases as with
          | nil => cases hc
          | cons a1 as1 =>
            cases a1 with
            | imm _ => cases hc
            | v x =>
              cases as1 with
              | nil => cases hc
              | cons a2 as2 =>
                cases a2 with
                | v _ => cases hc
                | imm w =>
                  cases as2 with
                  | cons _ _ => cases hc
                  | nil => cases hc; exact ⟨w, by subst hf; rfl⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases h2 : (f == l.decWrapper) = true
          · simp only [h2, ↓reduceIte] at hc
            have hf := beq_iff_eq.mp h2
            cases as with
            | nil => cases hc
            | cons a1 as1 =>
              cases a1 with
              | imm _ => cases hc
              | v x =>
                cases as1 with
                | cons _ _ => cases hc
                | nil => cases hc; subst hf; rfl
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hc
            by_cases ha : (decide (l.allocWrapper 0 ≤ f) && decide (f < l.allocWrapper l.ctors.length)) = true
            · simp only [ha, ↓reduceIte] at hc
              have ⟨hle, _⟩ : l.allocWrapper 0 ≤ f ∧ f < l.allocWrapper l.ctors.length := by
                simpa [Bool.and_eq_true, decide_eq_true_eq] using ha
              let idx := f - l.allocWrapper 0
              have hfEq : f = l.allocWrapper idx := by
                dsimp only [idx, Layout.allocWrapper, Lir.FunId] at hle ⊢; omega
              cases hct : l.ctors[idx]? with
              | none => simp [idx, hct] at hc
              | some c =>
                simp only [idx, hct] at hc
                cases hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? with
                | none => simp [hcls] at hc
                | some cls =>
                  simp only [hcls] at hc
                  by_cases hcond : ((as.length == c.arity) &&
                      (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok && !argsContainVReg d as) = true
                  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hc
                    subst hc
                    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                    exact ⟨c, hct, rfl, hcls, hcond.1.1, hcond.1.2, hcond.2, congrArg (Lir.Stmt.call [d] · as) hfEq⟩
                  · simp [hcond] at hc
            · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases h3 : (f == arrOpWrapperId l 0) = true
              · simp only [h3, ↓reduceIte] at hc
                have hf := beq_iff_eq.mp h3
                cases as with
                | nil => cases hc
                | cons cap as1 =>
                  cases as1 with
                  | cons _ _ => cases hc
                  | nil => cases hc; subst hf; rfl
              · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hc
                by_cases h4 : (f == arrOpWrapperId l 2) = true
                · simp only [h4, ↓reduceIte] at hc
                  have hf := beq_iff_eq.mp h4
                  cases as with
                  | nil => cases hc
                  | cons a1 as1 =>
                    cases a1 with
                    | imm _ => cases hc
                    | v arr =>
                      cases as1 with
                      | cons _ _ => cases hc
                      | nil => cases hc; subst hf; rfl
                · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hc
                  by_cases h5 : (f == arrOpWrapperId l 3) = true
                  · simp only [h5, ↓reduceIte] at hc
                    have hf := beq_iff_eq.mp h5
                    cases as with
                    | nil => cases hc
                    | cons a1 as1 =>
                      cases a1 with
                      | imm _ => cases hc
                      | v arr =>
                        cases as1 with
                        | nil => cases hc
                        | cons idx as2 =>
                          cases as2 with
                          | cons _ _ => cases hc
                          | nil => cases hc; subst hf; rfl
                  · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hc
                    by_cases h6 : (f == arrOpWrapperId l 4) = true
                    · simp only [h6, ↓reduceIte] at hc
                      have hf := beq_iff_eq.mp h6
                      cases as with
                      | nil => cases hc
                      | cons a1 as1 =>
                        cases a1 with
                        | imm _ => cases hc
                        | v arr =>
                          cases as1 with
                          | nil => cases hc
                          | cons idx as2 =>
                            cases as2 with
                            | nil => cases hc
                            | cons val as3 =>
                              cases as3 with
                              | cons _ _ => cases hc
                              | nil => cases hc; subst hf; rfl
                    · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hc
                      by_cases h7 : (f == arrOpWrapperId l 5) = true
                      · simp only [h7, ↓reduceIte] at hc
                        have hf := beq_iff_eq.mp h7
                        cases as with
                        | nil => cases hc
                        | cons a1 as1 =>
                          cases a1 with
                          | imm _ => cases hc
                          | v arr =>
                            cases as1 with
                            | nil => cases hc
                            | cons val as2 =>
                              cases as2 with
                              | cons _ _ => cases hc
                              | nil => cases hc; subst hf; rfl
                      · simp only [h7, Bool.false_eq_true, ↓reduceIte] at hc; cases hc

private theorem classifyPair_eq_some {l : Layout} {h : FuncHints} {s1 s2 : Lir.Stmt} {fp : ArrPair}
    (hc : classifyPair l h s1 s2 = some fp) :
    match fp with
    | .arrGetInc dst incDst arr idx _ _ =>
      ∃ wLit, s1 = .call [dst] (arrOpWrapperId l 3) [.v arr, idx] ∧
        s2 = .call [incDst] l.incWrapper [.v dst, .imm wLit] ∧
        incDst ≠ dst := by
  unfold classifyPair at hc
  cases h1 : classify l h s1 with
  | none => simp [h1] at hc
  | some site1 =>
    cases h2 : classify l h s2 with
    | none => simp [h1, h2] at hc
    | some site2 =>
      simp only [h1, h2] at hc
      cases site1 <;> try cases hc
      cases site2 <;> try cases hc
      rename_i dst arr idx k0 ks incDst x
      by_cases hcond : ((x == dst) && (incDst != dst)) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hc
        subst hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        have hi1 := classify_eq_some h1
        have hi2 := classify_eq_some h2
        obtain ⟨wLit, hs2⟩ := hi2
        rw [hcond.1] at hs2
        exact ⟨wLit, hi1, hs2, hcond.2⟩
      · simp [hcond] at hc

/-! ## Section 3: Dispatch Lengths, Layout, `newLabel`, and `ChunkPos` Lemmas -/

theorem mkGetKindBlocks_length (arr t0 tTag : Lir.VReg) (cold : Bool) (pre : Array Lir.Stmt)
    (cur tmp : Nat) (nextLbl joinLbl : Lir.Label) (k : ArrKind) :
    (mkGetKindBlocks arr t0 tTag cold pre cur tmp nextLbl joinLbl k).length = 2 := by
  cases k <;> rfl

theorem mkGetDispatch_length (arr t0 tTag : Lir.VReg) (cold : Bool) (joinLbl : Lir.Label)
    (pre : Array Lir.Stmt) (cur tmp : Nat) (ks : List ArrKind) :
    (mkGetDispatch arr t0 tTag cold joinLbl pre cur tmp ks).length = 2 * ks.length := by
  induction ks generalizing pre cur tmp with
  | nil => rfl
  | cons k rest ih =>
    simp only [mkGetDispatch, List.length_append, mkGetKindBlocks_length, ih, List.length_cons]
    omega

theorem mkGetIncKindBlocks_length (arr t0 tTag : Lir.VReg) (cold : Bool) (pre : Array Lir.Stmt)
    (cur tmp : Nat) (nextLbl joinLbl : Lir.Label) (k : ArrKind) :
    (mkGetIncKindBlocks arr t0 tTag cold pre cur tmp nextLbl joinLbl k).length = getIncKindBlocks k := by
  cases k <;> rfl

theorem mkGetIncDispatch_length (arr t0 tTag : Lir.VReg) (cold : Bool) (joinLbl : Lir.Label)
    (pre : Array Lir.Stmt) (cur tmp : Nat) (ks : List ArrKind) :
    (mkGetIncDispatch arr t0 tTag cold joinLbl pre cur tmp ks).length = getIncDispatchBlocks ks := by
  induction ks generalizing pre cur tmp with
  | nil => rfl
  | cons k rest ih =>
    simp only [mkGetIncDispatch, getIncDispatchBlocks, List.length_append,
      mkGetIncKindBlocks_length, ih]

theorem mkSetKindBlocks_length (l : Layout) (arr t0 tVal tTag : Lir.VReg) (cold : Bool)
    (pre : Array Lir.Stmt) (cur tmp : Nat) (nextLbl slowLbl joinLbl : Lir.Label) (k : ArrKind) :
    (mkSetKindBlocks l arr t0 tVal tTag cold pre cur tmp nextLbl slowLbl joinLbl k).length = 4 := by
  cases k <;> rfl

theorem mkSetDispatch_length (l : Layout) (arr t0 tVal tTag : Lir.VReg) (cold : Bool)
    (slowLbl joinLbl : Lir.Label) (pre : Array Lir.Stmt) (cur tmp : Nat) (ks : List ArrKind) :
    (mkSetDispatch l arr t0 tVal tTag cold slowLbl joinLbl pre cur tmp ks).length = 4 * ks.length := by
  induction ks generalizing pre cur tmp with
  | nil => rfl
  | cons k rest ih =>
    simp only [mkSetDispatch, List.length_append, mkSetKindBlocks_length, ih, List.length_cons]
    omega

theorem mkPushKindBlocks_length (arr tVal tTag : Lir.VReg) (cold : Bool) (pre : Array Lir.Stmt)
    (cur tmp : Nat) (nextLbl slowLbl joinLbl : Lir.Label) (k : ArrKind) :
    (mkPushKindBlocks arr tVal tTag cold pre cur tmp nextLbl slowLbl joinLbl k).length = pushKindBlocks k := by
  cases k <;> rfl

theorem mkPushDispatch_length (arr tVal tTag : Lir.VReg) (cold : Bool)
    (slowLbl joinLbl : Lir.Label) (pre : Array Lir.Stmt) (cur tmp : Nat) (ks : List ArrKind) :
    (mkPushDispatch arr tVal tTag cold slowLbl joinLbl pre cur tmp ks).length = pushDispatchBlocks ks := by
  induction ks generalizing pre cur tmp with
  | nil => rfl
  | cons k rest ih =>
    simp only [mkPushDispatch, pushDispatchBlocks, List.length_append,
      mkPushKindBlocks_length, ih]

theorem stepSingle_props (l : Layout) (h : FuncHints) (cold : Bool) (s : Lir.Stmt)
    (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    let res := stepSingle l h cold s cur nextTmp params acc
    res.1.length = stmtExtra l h s ∧
    (res.2.1 : Nat) = cur + stmtExtra l h s ∧
    (res.2.2.1 : Nat) = nextTmp + stmtTemps l h s := by
  unfold stepSingle stmtExtra stmtTemps
  cases hc : classify l h s with
  | none => simp
  | some site =>
    cases site with
    | inc _ _ => simp [siteExtra, siteTemps]
    | dec _ _ => simp [siteExtra, siteTemps]
    | alloc _ _ _ _ _ => simp [siteExtra, siteTemps]
    | arrEmpty _ _ => simp [siteExtra, siteTemps]
    | arrSize _ _ => simp [siteExtra, siteTemps]
    | arrGet dst arr idx k0 ks =>
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [siteExtra, siteTemps, List.length_append, List.length_cons, List.length_nil, mkGetDispatch_length, Lir.Label, Lir.VReg]; omega)
    | arrSet dst arr idx val k0 ks =>
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [siteExtra, siteTemps, List.length_append, List.length_cons, List.length_nil, mkSetDispatch_length, Lir.Label, Lir.VReg]; omega)
    | arrPush dst arr val k0 ks =>
      refine ⟨?_, ?_, ?_⟩ <;> (simp only [siteExtra, siteTemps, List.length_append, List.length_cons, List.length_nil, mkPushDispatch_length, Lir.Label, Lir.VReg]; omega)

theorem stepPair_props (l : Layout) (cold : Bool) (fp : ArrPair)
    (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    let res := stepPair l cold fp cur nextTmp params acc
    res.1.length = pairExtra fp ∧
    (res.2.1 : Nat) = cur + pairExtra fp ∧
    (res.2.2.1 : Nat) = nextTmp + pairTemps fp := by
  cases fp with
  | arrGetInc dst incDst arr idx k0 ks =>
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [stepPair, pairExtra, pairTemps, List.length_append, List.length_cons, List.length_nil, mkGetIncDispatch_length, Lir.Label, Lir.VReg]; omega)

theorem expandStmts_cons_single (l : Layout) (h : FuncHints) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) (s : Lir.Stmt) (rest : List Lir.Stmt)
    (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt)
    (hnp : ∀ s2 rest2, rest = s2 :: rest2 → classifyPair l h s s2 = none) :
    expandStmts l h rel term cold (s :: rest) cur nextTmp params acc =
      let r := stepSingle l h cold s cur nextTmp params acc
      let t := expandStmts l h rel term cold rest r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (r.1 ++ t.1, t.2) := by
  cases rest with
  | nil => rfl
  | cons s2 rest2 =>
    have hnone := hnp s2 rest2 rfl
    simp [expandStmts, hnone]

theorem stmtsExtra_cons_nonPair (l : Layout) (h : FuncHints) (s : Lir.Stmt) (rest : List Lir.Stmt)
    (hnp : ∀ s2 rest2, rest = s2 :: rest2 → classifyPair l h s s2 = none) :
    stmtsExtra l h (s :: rest) = stmtExtra l h s + stmtsExtra l h rest := by
  cases rest with
  | nil => simp [stmtsExtra]
  | cons s2 rest2 =>
    have hnone := hnp s2 rest2 rfl
    simp [stmtsExtra, hnone]

theorem expandStmts_length (l : Layout) (h : FuncHints) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) (stmts : List Lir.Stmt) :
    ∀ (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt),
      (expandStmts l h rel term cold stmts cur nextTmp params acc).1.length =
        1 + stmtsExtra l h stmts := by
  match stmts with
  | [] => intro _ _ _ _; simp [expandStmts, stmtsExtra]
  | [s] =>
    intro cur nextTmp params acc
    simp only [expandStmts, stmtsExtra]
    have hp := stepSingle_props l h cold s cur nextTmp params acc
    dsimp only at hp
    generalize hstep : stepSingle l h cold s cur nextTmp params acc = res at hp ⊢
    rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
    simp [hp.1]
    omega
  | s1 :: s2 :: rest =>
    intro cur nextTmp params acc
    simp only [expandStmts, stmtsExtra]
    cases hcp : classifyPair l h s1 s2 with
    | some fp =>
      simp only
      have hp := stepPair_props l cold fp cur nextTmp params acc
      dsimp only at hp
      generalize hstep : stepPair l cold fp cur nextTmp params acc = res at hp ⊢
      rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
      have hih := expandStmts_length l h rel term cold rest cur' nextTmp' params' acc'
      simp only [List.length_append, hih, hp.1]; omega
    | none =>
      simp only
      have hp := stepSingle_props l h cold s1 cur nextTmp params acc
      dsimp only at hp
      generalize hstep : stepSingle l h cold s1 cur nextTmp params acc = res at hp ⊢
      rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
      have hih := expandStmts_length l h rel term cold (s2 :: rest) cur' nextTmp' params' acc'
      simp only [List.length_append, hih, hp.1]; omega
termination_by stmts.length

theorem expandBlock_length (l : Layout) (h : FuncHints) (rel : Lir.Label → Lir.Label)
    (cur nextTmp : Nat) (b : Lir.Block) :
    (expandBlock l h rel cur nextTmp b).1.length = 1 + blockExtra l h b :=
  expandStmts_length l h rel b.term b.cold b.body.toList cur nextTmp b.params []

theorem expandStmts_nextTmp_ge (l : Layout) (h : FuncHints) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) (stmts : List Lir.Stmt) :
    ∀ (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt),
      nextTmp ≤ (expandStmts l h rel term cold stmts cur nextTmp params acc).2 := by
  match stmts with
  | [] => intro _ _ _ _; simp [expandStmts]
  | [s] =>
    intro cur nextTmp params acc
    simp only [expandStmts]
    have hp := stepSingle_props l h cold s cur nextTmp params acc
    dsimp only at hp
    generalize hstep : stepSingle l h cold s cur nextTmp params acc = res at hp ⊢
    rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
    rcases hp with ⟨_, _, htmp⟩
    dsimp only [Lir.VReg] at htmp ⊢
    omega
  | s1 :: s2 :: rest =>
    intro cur nextTmp params acc
    simp only [expandStmts]
    cases hcp : classifyPair l h s1 s2 with
    | some fp =>
      simp only
      have hp := stepPair_props l cold fp cur nextTmp params acc
      dsimp only at hp
      generalize hstep : stepPair l cold fp cur nextTmp params acc = res at hp ⊢
      rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
      rcases hp with ⟨_, _, htmp⟩
      have hih := expandStmts_nextTmp_ge l h rel term cold rest cur' nextTmp' params' acc'
      dsimp only [Lir.VReg] at htmp hih ⊢; omega
    | none =>
      simp only
      have hp := stepSingle_props l h cold s1 cur nextTmp params acc
      dsimp only at hp
      generalize hstep : stepSingle l h cold s1 cur nextTmp params acc = res at hp ⊢
      rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
      rcases hp with ⟨_, _, htmp⟩
      have hih := expandStmts_nextTmp_ge l h rel term cold (s2 :: rest) cur' nextTmp' params' acc'
      dsimp only [Lir.VReg] at htmp hih ⊢; omega
termination_by stmts.length

theorem expandBlock_nextTmp_ge (l : Layout) (h : FuncHints) (rel : Lir.Label → Lir.Label)
    (cur nextTmp : Nat) (b : Lir.Block) :
    nextTmp ≤ (expandBlock l h rel cur nextTmp b).2 :=
  expandStmts_nextTmp_ge l h rel b.term b.cold b.body.toList cur nextTmp b.params []

theorem expandBlocks_length (l : Layout) (h : FuncHints) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp : Nat),
      (expandBlocks l h rel bs cur nextTmp).length =
        bs.length + (bs.map (blockExtra l h)).sum
  | [], _, _ => by simp [expandBlocks]
  | b :: bs, cur, nextTmp => by
    simp only [expandBlocks, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    have h1 := expandBlock_length l h rel cur nextTmp b
    have h2 := expandBlocks_length l h rel bs (cur + 1 + blockExtra l h b) (expandBlock l h rel cur nextTmp b).2
    omega

private theorem list_sum_take_succ (xs : List Nat) {i x : Nat} (hi : xs[i]? = some x) :
    (xs.take (i + 1)).sum = (xs.take i).sum + x := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi; simp
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [List.take_succ_cons, List.sum_cons, ih hi]
      omega

private theorem list_sum_take_mono (xs : List Nat) {i j : Nat} (h : i ≤ j) :
    (xs.take i).sum ≤ (xs.take j).sum := by
  induction xs generalizing i j with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.take_succ_cons, List.sum_cons]
        have := ih (Nat.le_of_succ_le_succ h)
        omega

theorem newLabel_zero (l : Layout) (h : FuncHints) (F : Lir.Func) : newLabel l h F 0 = 0 := by
  simp [newLabel]

theorem newLabel_succ (l : Layout) (h : FuncHints) (F : Lir.Func) {i : Nat} {B : Lir.Block}
    (hB : F.blocks[i]? = some B) :
    newLabel l h F (i + 1) = newLabel l h F i + 1 + blockExtra l h B := by
  unfold newLabel
  have hm : (F.blocks.toList.map (blockExtra l h))[i]? = some (blockExtra l h B) := by
    rw [List.getElem?_map, Array.getElem?_toList, hB]; rfl
  rw [list_sum_take_succ _ hm]
  omega

theorem newLabel_mono (l : Layout) (h : FuncHints) (F : Lir.Func) {i j : Nat} (hij : i ≤ j) :
    newLabel l h F i ≤ newLabel l h F j := by
  unfold newLabel
  have := list_sum_take_mono (F.blocks.toList.map (blockExtra l h)) hij
  omega

theorem newLabel_end_le_iff (l : Layout) (h : FuncHints) (F : Lir.Func) {b t : Nat} {B : Lir.Block}
    (hB : F.blocks[b]? = some B) :
    decide (newLabel l h F t ≤ newLabel l h F b + blockExtra l h B) = decide (t ≤ b) := by
  by_cases htb : t ≤ b
  · have h1 := newLabel_mono l h F htb
    rw [decide_eq_true htb, decide_eq_true (by omega)]
  · have hbt : b + 1 ≤ t := by omega
    have h1 := newLabel_mono l h F hbt
    rw [newLabel_succ l h F hB] at h1
    rw [decide_eq_false htb, decide_eq_false (by omega)]

theorem expandBlocks_at (l : Layout) (h : FuncHints) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp b : Nat) (B : Lir.Block),
      bs[b]? = some B →
      ∃ baseTmp, nextTmp ≤ baseTmp ∧
        let lbl := cur + b + ((bs.map (blockExtra l h)).take b).sum
        ∀ k, k < 1 + blockExtra l h B →
          (expandBlocks l h rel bs cur nextTmp)[b + ((bs.map (blockExtra l h)).take b).sum + k]? =
            (expandBlock l h rel lbl baseTmp B).1[k]?
  | [], _, _, _, _, hb => by simp at hb
  | b0 :: bs, cur, nextTmp, 0, B, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    refine ⟨nextTmp, Nat.le_refl _, fun k hk => ?_⟩
    simp only [expandBlocks, List.take_zero, List.sum_nil, Nat.add_zero, Nat.zero_add]
    rw [List.getElem?_append_left (by rw [expandBlock_length]; exact hk)]
  | b0 :: bs, cur, nextTmp, b' + 1, B, hb => by
    simp only [List.getElem?_cons_succ] at hb
    have hlen0 := expandBlock_length l h rel cur nextTmp b0
    have htmp0 := expandBlock_nextTmp_ge l h rel cur nextTmp b0
    obtain ⟨baseTmp, htmp1, hget⟩ :=
      expandBlocks_at l h rel bs (cur + 1 + blockExtra l h b0)
        (expandBlock l h rel cur nextTmp b0).2 b' B hb
    refine ⟨baseTmp, Nat.le_trans htmp0 htmp1, fun k hk => ?_⟩
    simp only [expandBlocks, List.map_cons, List.take_succ_cons, List.sum_cons]
    have hidx : (b' + 1) + (blockExtra l h b0 + ((bs.map (blockExtra l h)).take b').sum) + k =
        (expandBlock l h rel cur nextTmp b0).1.length +
          (b' + ((bs.map (blockExtra l h)).take b').sum + k) := by
      rw [hlen0]; omega
    rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hlbl : cur + (b' + 1) + (blockExtra l h b0 + ((bs.map (blockExtra l h)).take b').sum) =
        cur + 1 + blockExtra l h b0 + b' + ((bs.map (blockExtra l h)).take b').sum := by omega
    rw [hlbl]
    exact hget k hk

theorem expandStmts_head_prefix (l : Layout) (h : FuncHints) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) (stmts : List Lir.Stmt) :
    ∀ (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt),
      ∃ blk tail,
        (expandStmts l h rel term cold stmts cur nextTmp params acc).1[0]? = some blk ∧
        blk.params = params ∧
        blk.body.toList = acc.reverse ++ tail := by
  match stmts with
  | [] =>
    intro cur nextTmp params acc
    exact ⟨_, [], rfl, rfl, by simp⟩
  | [s] =>
    intro cur nextTmp params acc
    simp only [expandStmts]
    cases hc : classify l h s with
    | none =>
      simp only [stepSingle, hc, List.nil_append]
      obtain ⟨blk, tail, h0, hp, hb⟩ :=
        expandStmts_head_prefix l h rel term cold [] cur nextTmp params (s :: acc)
      exact ⟨blk, s :: tail, h0, hp, by rw [hb]; simp [List.reverse_cons]⟩
    | some site =>
      cases site with
      | arrEmpty dst cap =>
        simp only [stepSingle, hc, List.nil_append]
        obtain ⟨blk, tail, h0, hp, hb⟩ :=
          expandStmts_head_prefix l h rel term cold [] cur (nextTmp + 1) params
            (.assign dst (.arg (.imm 1)) :: .assign nextTmp (.arg cap) :: acc)
        exact ⟨blk, .assign nextTmp (.arg cap) :: .assign dst (.arg (.imm 1)) :: tail, h0, hp,
          by rw [hb]; simp [List.reverse_cons, List.append_assoc]⟩
      | inc dst x =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [], rfl, rfl, by simp⟩
      | dec dst x =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [], rfl, rfl, by simp⟩
      | alloc dst _ lay cls args =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.load .w64 .zero (ctxAddr (Int.ofNat (8 * cls))))],
          rfl, rfl, by simp [List.reverse_cons]⟩
      | arrSize dst arr =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [], rfl, rfl, by simp⟩
      | arrGet dst arr idx k0 ks =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.bin .shr .w64 idx (.imm 1))],
          rfl, rfl, by simp [List.reverse_cons]⟩
      | arrSet dst arr idx val k0 ks =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.bin .shr .w64 idx (.imm 1)), .assign (nextTmp + 1) (.arg val)],
          rfl, rfl, by simp [List.reverse_cons, List.append_assoc]⟩
      | arrPush dst arr val k0 ks =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.arg val)], rfl, rfl, by simp [List.reverse_cons]⟩
  | s1 :: s2 :: rest =>
    intro cur nextTmp params acc
    simp only [expandStmts]
    cases hcp : classifyPair l h s1 s2 with
    | some fp =>
      cases fp with
      | arrGetInc dst incDst arr idx k0 ks =>
        simp only [stepPair, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.bin .shr .w64 idx (.imm 1))],
          rfl, rfl, by simp [List.reverse_cons]⟩
    | none =>
      simp only
      cases hc : classify l h s1 with
      | none =>
        simp only [stepSingle, hc, List.nil_append]
        obtain ⟨blk, tail, h0, hp, hb⟩ :=
          expandStmts_head_prefix l h rel term cold (s2 :: rest) cur nextTmp params (s1 :: acc)
        exact ⟨blk, s1 :: tail, h0, hp, by rw [hb]; simp [List.reverse_cons]⟩
      | some site =>
        cases site with
        | arrEmpty dst cap =>
          simp only [stepSingle, hc, List.nil_append]
          obtain ⟨blk, tail, h0, hp, hb⟩ :=
            expandStmts_head_prefix l h rel term cold (s2 :: rest) cur (nextTmp + 1) params
              (.assign dst (.arg (.imm 1)) :: .assign nextTmp (.arg cap) :: acc)
          exact ⟨blk, .assign nextTmp (.arg cap) :: .assign dst (.arg (.imm 1)) :: tail, h0, hp,
            by rw [hb]; simp [List.reverse_cons, List.append_assoc]⟩
        | inc dst x =>
          simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [], rfl, rfl, by simp⟩
        | dec dst x =>
          simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [], rfl, rfl, by simp⟩
        | alloc dst _ lay cls args =>
          simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [.assign nextTmp (.load .w64 .zero (ctxAddr (Int.ofNat (8 * cls))))],
            rfl, rfl, by simp [List.reverse_cons]⟩
        | arrSize dst arr =>
          simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [], rfl, rfl, by simp⟩
        | arrGet dst arr idx k0 ks =>
          simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [.assign nextTmp (.bin .shr .w64 idx (.imm 1))],
            rfl, rfl, by simp [List.reverse_cons]⟩
        | arrSet dst arr idx val k0 ks =>
          simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [.assign nextTmp (.bin .shr .w64 idx (.imm 1)), .assign (nextTmp + 1) (.arg val)],
            rfl, rfl, by simp [List.reverse_cons, List.append_assoc]⟩
        | arrPush dst arr val k0 ks =>
          simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [.assign nextTmp (.arg val)], rfl, rfl, by simp [List.reverse_cons]⟩
termination_by stmts.length

/-- Concrete witness behind `ChunkPos`. -/
structure ChunkPosAt (l : Layout) (h : FuncHints) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat)
    (baseTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) : Prop where
  hB : F.blocks[b]? = some B
  hPosLe : rawPos ≤ B.body.size
  hTmpGe : freshBase F ≤ baseTmp
  hInPos : inPos = acc.length
  hInRange : newLabel l h F b ≤ inLbl ∧
    inLbl + stmtsExtra l h (B.body.toList.drop rawPos) = newLabel l h F b + blockExtra l h B
  hSlice : ∀ k, k < 1 + stmtsExtra l h (B.body.toList.drop rawPos) →
    (inlineFuncWith l h F).blocks[inLbl + k]? =
      (expandStmts l h (newLabel l h F) B.term B.cold (B.body.toList.drop rawPos)
        inLbl baseTmp params acc).1[k]?

/-- Cursor relating raw position `(b, rawPos)` in `F` to expanded position `(inLbl, inPos)`
in `inlineFuncWith l h F`. -/
def ChunkPos (l : Layout) (h : FuncHints) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat) : Prop :=
  ∃ baseTmp params acc, ChunkPosAt l h F b B rawPos inLbl inPos baseTmp params acc

theorem ChunkPos.hB {l : Layout} {h : FuncHints} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (hcp : ChunkPos l h F b B rawPos inLbl inPos) :
    F.blocks[b]? = some B :=
  let ⟨_, _, _, h⟩ := hcp; h.hB

theorem ChunkPos.entry (l : Layout) (h : FuncHints) (F : Lir.Func) {b : Lir.Label} {B : Lir.Block}
    (hB : F.blocks[b]? = some B) :
    ChunkPos l h F b B 0 (newLabel l h F b) 0 := by
  have hBList : F.blocks.toList[b]? = some B := by rw [Array.getElem?_toList]; exact hB
  obtain ⟨baseTmp, htmp, hget⟩ :=
    expandBlocks_at l h (newLabel l h F) F.blocks.toList 0 (freshBase F) b B hBList
  refine ⟨baseTmp, B.params, [], ⟨hB, Nat.zero_le _, htmp, rfl, ⟨Nat.le_refl _, by simp [blockExtra]⟩, ?_⟩⟩
  intro k hk
  simp only [List.drop_zero, inlineFuncWith, List.getElem?_toArray]
  have h0 := hget k (by simpa [blockExtra] using hk)
  simpa [newLabel, expandBlock] using h0

theorem ChunkPos.entry_params (l : Layout) (h : FuncHints) (F : Lir.Func) {b : Lir.Label} {B : Lir.Block}
    (hB : F.blocks[b]? = some B) :
    ∃ blk, (inlineFuncWith l h F).blocks[newLabel l h F b]? = some blk ∧ blk.params = B.params := by
  have hBList : F.blocks.toList[b]? = some B := by rw [Array.getElem?_toList]; exact hB
  obtain ⟨baseTmp, _, hget⟩ :=
    expandBlocks_at l h (newLabel l h F) F.blocks.toList 0 (freshBase F) b B hBList
  have h0 : (inlineFuncWith l h F).blocks[newLabel l h F b]? =
      (expandStmts l h (newLabel l h F) B.term B.cold B.body.toList (newLabel l h F b) baseTmp B.params []).1[0]? := by
    have h1 := hget 0 (by omega)
    simpa [inlineFuncWith, List.getElem?_toArray, newLabel, expandBlock] using h1
  obtain ⟨blk, _, hb0, hp, _⟩ := expandStmts_head_prefix l h (newLabel l h F) B.term B.cold
    B.body.toList (newLabel l h F b) baseTmp B.params []
  rw [h0, hb0]
  exact ⟨blk, rfl, hp⟩

theorem ChunkPos.end_block {l : Layout} {h : FuncHints} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (hcp : ChunkPos l h F b B rawPos inLbl inPos)
    (hend : B.body.size ≤ rawPos) :
    ∃ blk,
      (inlineFuncWith l h F).blocks[inLbl]? = some blk ∧
      inLbl = newLabel l h F b + blockExtra l h B ∧
      inPos = blk.body.size ∧
      blk.term = relabelTerm (newLabel l h F) B.term := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  have hdrop : B.body.toList.drop rawPos = [] :=
    List.drop_eq_nil_of_le (by simpa using hend)
  have h0 := hcp.hSlice 0 (by simp [hdrop, stmtsExtra])
  rw [Nat.add_zero, hdrop] at h0
  simp only [expandStmts, List.getElem?_cons_zero] at h0
  have hlbl : inLbl = newLabel l h F b + blockExtra l h B := by
    have := hcp.hInRange.2; rw [hdrop] at this; simpa [stmtsExtra] using this
  exact ⟨_, h0, hlbl, by simp [hcp.hInPos], rfl⟩

private theorem drop_cons_of_lt {α : Type} {xs : Array α} {i : Nat} (hi : i < xs.size) :
    xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  rfl

private theorem drop_cons2_of_lt {α : Type} {xs : Array α} {i : Nat} (hi : i + 1 < xs.size) :
    xs.toList.drop i = xs[i] :: xs[i + 1] :: xs.toList.drop (i + 2) := by
  rw [drop_cons_of_lt (by omega), drop_cons_of_lt hi]

theorem ChunkPos.stmt_none {l : Layout} {h : FuncHints} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (hcp : ChunkPos l h F b B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hnone : classify l h B.body[rawPos] = none)
    (hnp : ∀ s2 rest2, B.body.toList.drop (rawPos + 1) = s2 :: rest2 →
      classifyPair l h B.body[rawPos] s2 = none) :
    (∃ blk, (inlineFuncWith l h F).blocks[inLbl]? = some blk ∧
      inPos < blk.body.size ∧ blk.body[inPos]? = some B.body[rawPos]) ∧
    ChunkPos l h F b B (rawPos + 1) inLbl (inPos + 1) := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  have hdrop := drop_cons_of_lt hlt
  have hexp := expandStmts_cons_single l h (newLabel l h F) B.term B.cold
    B.body[rawPos] (B.body.toList.drop (rawPos + 1)) inLbl baseTmp params acc hnp
  have hext := stmtsExtra_cons_nonPair l h B.body[rawPos] (B.body.toList.drop (rawPos + 1)) hnp
  have h0 := hcp.hSlice 0 (by omega)
  rw [Nat.add_zero, hdrop, hexp] at h0
  simp only [stepSingle, hnone, List.nil_append] at h0
  obtain ⟨blk, tail, hb0, _, hbody⟩ := expandStmts_head_prefix l h (newLabel l h F) B.term B.cold
    (B.body.toList.drop (rawPos + 1)) inLbl baseTmp params (B.body[rawPos] :: acc)
  rw [hb0] at h0
  have hsz : inPos < blk.body.size := by
    have := congrArg List.length hbody
    rw [Array.length_toList] at this
    simp [List.reverse_cons] at this
    have := hcp.hInPos; omega
  have hstmt : blk.body[inPos]? = some B.body[rawPos] := by
    rw [← Array.getElem?_toList, hbody]
    simp [List.reverse_cons, hcp.hInPos]
  refine ⟨⟨blk, h0, hsz, hstmt⟩, baseTmp, params, B.body[rawPos] :: acc, ?_⟩
  refine ⟨hcp.hB, by omega, hcp.hTmpGe, by simp [hcp.hInPos], ?_, ?_⟩
  · have hrange := hcp.hInRange
    rw [hdrop, hext] at hrange
    simpa [stmtExtra, hnone] using hrange
  · intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop, hext]; simpa [stmtExtra, hnone] using hk)
    rw [hdrop, hexp] at hk'
    simpa [stepSingle, hnone] using hk'

theorem ChunkPos.stmt_arrEmpty {l : Layout} {h : FuncHints} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} {dst : Lir.VReg} {cap : Lir.Arg}
    (hcp : ChunkPos l h F b B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hc : classify l h B.body[rawPos] = some (.arrEmpty dst cap))
    (hnp : ∀ s2 rest2, B.body.toList.drop (rawPos + 1) = s2 :: rest2 →
      classifyPair l h B.body[rawPos] s2 = none) :
    (∃ baseTmp blk, freshBase F ≤ baseTmp ∧
      (inlineFuncWith l h F).blocks[inLbl]? = some blk ∧
      inPos + 1 < blk.body.size ∧
      blk.body[inPos]? = some (.assign baseTmp (.arg cap)) ∧
      blk.body[inPos + 1]? = some (.assign dst (.arg (.imm 1)))) ∧
    ChunkPos l h F b B (rawPos + 1) inLbl (inPos + 2) := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  have hdrop := drop_cons_of_lt hlt
  have hexp := expandStmts_cons_single l h (newLabel l h F) B.term B.cold
    B.body[rawPos] (B.body.toList.drop (rawPos + 1)) inLbl baseTmp params acc hnp
  have hext := stmtsExtra_cons_nonPair l h B.body[rawPos] (B.body.toList.drop (rawPos + 1)) hnp
  have h0 := hcp.hSlice 0 (by omega)
  rw [Nat.add_zero, hdrop, hexp] at h0
  simp only [stepSingle, hc, List.nil_append] at h0
  obtain ⟨blk, tail, hb0, _, hbody⟩ := expandStmts_head_prefix l h (newLabel l h F) B.term B.cold
    (B.body.toList.drop (rawPos + 1)) inLbl (baseTmp + 1) params
    (.assign dst (.arg (.imm 1)) :: .assign baseTmp (.arg cap) :: acc)
  rw [hb0] at h0
  have hsz : inPos + 1 < blk.body.size := by
    have := congrArg List.length hbody
    rw [Array.length_toList] at this
    simp [List.reverse_cons] at this
    have := hcp.hInPos; omega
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
    rw [hdrop, hext] at hrange
    simpa [stmtExtra, hc, siteExtra] using hrange
  · intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop, hext]; simpa [stmtExtra, hc, siteExtra] using hk)
    rw [hdrop, hexp] at hk'
    simpa [stepSingle, hc] using hk'

/-- Generic decomposition of any multi-block inlined site (`siteExtra site > 0`). -/
theorem ChunkPos.stmt_split {l : Layout} {h : FuncHints} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} {site : ArrSite}
    (hcp : ChunkPos l h F b B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hc : classify l h B.body[rawPos] = some site)
    (hnp : ∀ s2 rest2, B.body.toList.drop (rawPos + 1) = s2 :: rest2 →
      classifyPair l h B.body[rawPos] s2 = none) :
    ∃ baseTmp params acc, freshBase F ≤ baseTmp ∧ inPos = acc.length ∧
      let step := stepSingle l h B.cold B.body[rawPos] inLbl baseTmp params acc
      (∀ k, k < siteExtra site → (inlineFuncWith l h F).blocks[inLbl + k]? = step.1[k]?) ∧
      (∃ jb tail, (inlineFuncWith l h F).blocks[inLbl + siteExtra site]? = some jb ∧
        jb.params = step.2.2.2.1 ∧ jb.body.toList = step.2.2.2.2.reverse ++ tail) ∧
      ChunkPos l h F b B (rawPos + 1) (inLbl + siteExtra site) step.2.2.2.2.length := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  refine ⟨baseTmp, params, acc, hcp.hTmpGe, hcp.hInPos, ?_⟩
  have hdrop := drop_cons_of_lt hlt
  have hexp := expandStmts_cons_single l h (newLabel l h F) B.term B.cold
    B.body[rawPos] (B.body.toList.drop (rawPos + 1)) inLbl baseTmp params acc hnp
  have hext := stmtsExtra_cons_nonPair l h B.body[rawPos] (B.body.toList.drop (rawPos + 1)) hnp
  have hprops := stepSingle_props l h B.cold B.body[rawPos] inLbl baseTmp params acc
  simp only [stmtExtra, stmtTemps, hc] at hprops
  generalize hstep : stepSingle l h B.cold B.body[rawPos] inLbl baseTmp params acc = res at hprops hexp ⊢
  rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
  rcases hprops with ⟨hpreLen, hcur', htmp'⟩
  dsimp only at hpreLen hcur' htmp' hexp
  have hslice_all : ∀ k, k < 1 + (siteExtra site + stmtsExtra l h (B.body.toList.drop (rawPos + 1))) →
      (inlineFuncWith l h F).blocks[inLbl + k]? =
        (pre ++ (expandStmts l h (newLabel l h F) B.term B.cold (B.body.toList.drop (rawPos + 1))
          cur' nextTmp' params' acc').1)[k]? := by
    intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop, hext]; simpa [stmtExtra, hc] using hk)
    rw [hdrop, hexp] at hk'
    exact hk'
  have hpre : ∀ k, k < siteExtra site → (inlineFuncWith l h F).blocks[inLbl + k]? = pre[k]? := by
    intro k hk
    rw [hslice_all k (by omega), List.getElem?_append_left (by omega)]
  have hcpNextAt : ChunkPosAt l h F b B (rawPos + 1) (inLbl + siteExtra site) acc'.length nextTmp' params' acc' := by
    refine ⟨hcp.hB, by omega, by have := hcp.hTmpGe; rw [htmp']; omega, rfl, ?_, ?_⟩
    · have hrange := hcp.hInRange
      rw [hdrop, hext] at hrange
      simp only [stmtExtra, hc] at hrange
      have h2 := hrange.2
      rw [← Nat.add_assoc] at h2
      exact ⟨by have := hrange.1; omega, h2⟩
    · intro k hk
      have h1 := hslice_all (siteExtra site + k) (by omega)
      rw [← Nat.add_assoc] at h1
      rw [h1, List.getElem?_append_right (by omega), hpreLen, Nat.add_sub_cancel_left, hcur']
  obtain ⟨jb, tail, hjb0, hjbp, hjbBody⟩ := expandStmts_head_prefix l h (newLabel l h F) B.term B.cold
    (B.body.toList.drop (rawPos + 1)) (inLbl + siteExtra site) nextTmp' params' acc'
  have hjbGet := hcpNextAt.hSlice 0 (by omega)
  rw [Nat.add_zero, hjb0] at hjbGet
  exact ⟨hpre, ⟨jb, tail, hjbGet, hjbp, hjbBody⟩, ⟨nextTmp', params', acc', hcpNextAt⟩⟩

/-- Generic decomposition of a fused pair (`classifyPair = some fp`), advancing `rawPos` by `2`. -/
theorem ChunkPos.pair_split {l : Layout} {h : FuncHints} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} {fp : ArrPair}
    (hcp : ChunkPos l h F b B rawPos inLbl inPos)
    (hlt2 : rawPos + 1 < B.body.size)
    (hcpair : classifyPair l h B.body[rawPos] B.body[rawPos + 1] = some fp) :
    ∃ baseTmp params acc, freshBase F ≤ baseTmp ∧ inPos = acc.length ∧
      let step := stepPair l B.cold fp inLbl baseTmp params acc
      (∀ k, k < pairExtra fp → (inlineFuncWith l h F).blocks[inLbl + k]? = step.1[k]?) ∧
      (∃ jb tail, (inlineFuncWith l h F).blocks[inLbl + pairExtra fp]? = some jb ∧
        jb.params = step.2.2.2.1 ∧ jb.body.toList = step.2.2.2.2.reverse ++ tail) ∧
      ChunkPos l h F b B (rawPos + 2) (inLbl + pairExtra fp) step.2.2.2.2.length := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  refine ⟨baseTmp, params, acc, hcp.hTmpGe, hcp.hInPos, ?_⟩
  have hdrop := drop_cons2_of_lt hlt2
  have hprops := stepPair_props l B.cold fp inLbl baseTmp params acc
  generalize hstep : stepPair l B.cold fp inLbl baseTmp params acc = res at hprops ⊢
  rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
  rcases hprops with ⟨hpreLen, hcur', htmp'⟩
  dsimp only at hpreLen hcur' htmp'
  have hslice_all : ∀ k, k < 1 + (pairExtra fp + stmtsExtra l h (B.body.toList.drop (rawPos + 2))) →
      (inlineFuncWith l h F).blocks[inLbl + k]? =
        (pre ++ (expandStmts l h (newLabel l h F) B.term B.cold (B.body.toList.drop (rawPos + 2))
          cur' nextTmp' params' acc').1)[k]? := by
    intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop]; simpa [stmtsExtra, hcpair] using hk)
    rw [hdrop] at hk'
    simpa [expandStmts, hcpair, hstep] using hk'
  have hpre : ∀ k, k < pairExtra fp → (inlineFuncWith l h F).blocks[inLbl + k]? = pre[k]? := by
    intro k hk
    rw [hslice_all k (by omega), List.getElem?_append_left (by omega)]
  have hcpNextAt : ChunkPosAt l h F b B (rawPos + 2) (inLbl + pairExtra fp) acc'.length nextTmp' params' acc' := by
    refine ⟨hcp.hB, by omega, by have := hcp.hTmpGe; rw [htmp']; omega, rfl, ?_, ?_⟩
    · have hrange := hcp.hInRange
      rw [hdrop] at hrange
      simp only [stmtsExtra, hcpair] at hrange
      have h2 := hrange.2
      rw [← Nat.add_assoc] at h2
      exact ⟨by have := hrange.1; omega, h2⟩
    · intro k hk
      have h1 := hslice_all (pairExtra fp + k) (by omega)
      rw [← Nat.add_assoc] at h1
      rw [h1, List.getElem?_append_right (by omega), hpreLen, Nat.add_sub_cancel_left, hcur']
  obtain ⟨jb, tail, hjb0, hjbp, hjbBody⟩ := expandStmts_head_prefix l h (newLabel l h F) B.term B.cold
    (B.body.toList.drop (rawPos + 2)) (inLbl + pairExtra fp) nextTmp' params' acc'
  have hjbGet := hcpNextAt.hSlice 0 (by omega)
  rw [Nat.add_zero, hjb0] at hjbGet
  exact ⟨hpre, ⟨jb, tail, hjbGet, hjbp, hjbBody⟩, ⟨nextTmp', params', acc', hcpNextAt⟩⟩

/-! ## Section 4: Frame, Stack, and State Relations -/

/-- Frame-level correspondence for normal frames. -/
inductive FrameRel (l : Layout) (hints : Lir.FunId → FuncHints) (raw : Lir.Program) :
    Lir.Frame → Lir.Frame → Prop
  | runtime {fr : Lir.Frame} (hge : l.sourceCount ≤ fr.fn) :
      FrameRel l hints raw fr fr
  | emptySource {F : Lir.Func} {fr : Lir.Frame}
      (hlt : fr.fn < l.sourceCount)
      (hF : raw.funcs[fr.fn]? = some F)
      (hnone : F.blocks[fr.label]? = none) :
      FrameRel l hints raw fr fr
  | source {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame}
      (hlt : fr₁.fn < l.sourceCount)
      (hfn : fr₂.fn = fr₁.fn)
      (hF : raw.funcs[fr₁.fn]? = some F)
      (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
      (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env)
      (hdsts : fr₂.dsts = fr₁.dsts) :
      FrameRel l hints raw fr₁ fr₂

/-- Stack-level correspondence: matching frames plus suspended slow-path call frames
(`dec` → `Gen.decArr`, `arrSet` unique pointer-overwrite → `Gen.decArr`, cold wrapper redirects
for `arrGet`/`arrSet`/`arrPush`, and cold wrapper redirect for fused `arrGet + inc`). -/
inductive StackRel (l : Layout) (hints : Lir.FunId → FuncHints) (raw : Lir.Program) :
    List Lir.Frame → List Lir.Frame → Prop
  | nil : StackRel l hints raw [] []
  | cons {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
      (hfr : FrameRel l hints raw fr₁ fr₂)
      (hrest : StackRel l hints raw rest₁ rest₂) :
      StackRel l hints raw (fr₁ :: rest₁) (fr₂ :: rest₂)
  | consDecSlow {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst x : Lir.VReg} {inLbl : Lir.Label}
      (hwrap : wrapFr.fn = l.decWrapper ∧ wrapFr.label = 0 ∧ wrapFr.pos = 1 ∧ wrapFr.dsts = [])
      (hlt : caller₁.fn < l.sourceCount)
      (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst])
      (hdsts₂ : caller₂.dsts = [])
      (hfree : caller₂.label = inLbl + 4 ∧ caller₂.pos = 1)
      (hfreeBlk : (inlineFuncWith l (hints caller₁.fn) F).blocks[inLbl + 4]? =
        some { body := #[.call [] l.decProc [.v x]], term := .jump ⟨inLbl + 5, []⟩, cold := true })
      (hjoinBlk : ∃ jb, (inlineFuncWith l (hints caller₁.fn) F).blocks[inLbl + 5]? = some jb ∧
        jb.params = [] ∧ 0 < jb.body.size ∧ jb.body[0]? = some (.assign dst (.arg (.imm 1))))
      (hcpNext : ChunkPos l (hints caller₁.fn) F caller₁.label B caller₁.pos (inLbl + 5) 1)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l hints raw rest₁ rest₂) :
      StackRel l hints raw (wrapFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
  | consArrSetDec {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst arr tOld : Lir.VReg} {vArr : Lir.Word}
      {decLbl joinLbl : Lir.Label}
      (hwrap : wrapFr.fn = arrOpWrapperId l 4 ∧ wrapFr.label = 13 ∧ wrapFr.pos = 2 ∧
        wrapFr.dsts = [] ∧ wrapFr.env[17]? = some vArr)
      (hlt : caller₁.fn < l.sourceCount)
      (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst])
      (hdsts₂ : caller₂.dsts = [])
      (hdecPos : caller₂.label = decLbl ∧ caller₂.pos = 1)
      (hltLbl : decLbl < joinLbl)
      (hdecBlk : (inlineFuncWith l (hints caller₁.fn) F).blocks[decLbl]? =
        some { body := #[.call [] l.decProc [.v tOld]], term := .jump ⟨joinLbl, [.v arr]⟩, cold := true })
      (harr : caller₂.env[arr]? = some vArr)
      (hjoinBlk : ∃ jb, (inlineFuncWith l (hints caller₁.fn) F).blocks[joinLbl]? = some jb ∧ jb.params = [dst])
      (hcpNext : ChunkPos l (hints caller₁.fn) F caller₁.label B caller₁.pos joinLbl 0)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l hints raw rest₁ rest₂) :
      StackRel l hints raw (wrapFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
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
      (hcoldBlk : (inlineFuncWith l (hints caller₁.fn) F).blocks[coldLbl]? = some coldBlk)
      (hcoldSz : coldBlk.body.size = 1)
      (hcoldTerm : coldBlk.term = .jump ⟨joinLbl, [.v tmpReg]⟩)
      (hjoinBlk : ∃ jb, (inlineFuncWith l (hints caller₁.fn) F).blocks[joinLbl]? = some jb ∧ jb.params = [dst])
      (hcpNext : ChunkPos l (hints caller₁.fn) F caller₁.label B caller₁.pos joinLbl 0)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l hints raw rest₁ rest₂) :
      StackRel l hints raw (caller₁ :: rest₁) (caller₂ :: rest₂)
  | consColdGetInc {F : Lir.Func} {B : Lir.Block} {caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst incDst tRes tInc : Lir.VReg} {wLit : Lir.Word}
      {coldLbl joinLbl : Lir.Label} {coldBlk : Lir.Block}
      (hlt : caller₁.fn < l.sourceCount)
      (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hB : F.blocks[caller₁.label]? = some B)
      (hposLt : caller₁.pos < B.body.size)
      (hstmt2 : B.body[caller₁.pos] = .call [incDst] l.incWrapper [.v dst, .imm wLit])
      (hne : incDst ≠ dst)
      (hdsts₁ : caller₁.dsts = [dst])
      (hdsts₂ : caller₂.dsts = [tRes])
      (htResGe : freshBase F ≤ tRes)
      (htIncGe : freshBase F ≤ tInc)
      (htNe : tInc ≠ tRes)
      (hcoldPos : caller₂.label = coldLbl ∧ caller₂.pos = 1)
      (hltLbl : coldLbl < joinLbl)
      (hcoldBlk : (inlineFuncWith l (hints caller₁.fn) F).blocks[coldLbl]? = some coldBlk)
      (hcoldSz : coldBlk.body.size = 2)
      (hcoldS1 : coldBlk.body[1]? = some (.call [tInc] l.incWrapper [.v tRes, .imm 1]))
      (hcoldTerm : coldBlk.term = .jump ⟨joinLbl, [.v tRes]⟩)
      (hjoinBlk : ∃ jb, (inlineFuncWith l (hints caller₁.fn) F).blocks[joinLbl]? = some jb ∧
        jb.params = [dst] ∧ 0 < jb.body.size ∧ jb.body[0]? = some (.assign incDst (.arg (.imm 1))))
      (hcpNext : ChunkPos l (hints caller₁.fn) F caller₁.label B (caller₁.pos + 1) joinLbl 1)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l hints raw rest₁ rest₂) :
      StackRel l hints raw (caller₁ :: rest₁) (caller₂ :: rest₂)

/-- Whole-state correspondence between `raw` and `inlineProgramWith l hints raw`. -/
structure StateRel (l : Layout) (hints : Lir.FunId → FuncHints) (raw : Lir.Program)
    (s₁ s₂ : Lir.State) : Prop where
  memEq : s₁.mem = s₂.mem
  ctxEq : s₁.ctx = s₂.ctx
  stack : StackRel l hints raw s₁.stack s₂.stack
  topDsts : ∀ fr rest, s₁.stack = fr :: rest → fr.dsts = []

/-- Lockstep/multi-step matching outcome from a related state pair. -/
inductive MatchedStep (l : Layout) (hints : Lir.FunId → FuncHints) (raw : Lir.Program)
    (s₁ s₂ : Lir.State) : Prop
  | rawStuck (hst : Lir.step raw s₁ = .stuck) : MatchedStep l hints raw s₁ s₂
  | rawStuckWithin {c₁ : Nat} (hc : c₁ ≤ 4)
      (hst : Sem.Reaches (Lir.semStep raw) s₁ c₁ .stuck) : MatchedStep l hints raw s₁ s₂
  | sameFinal {r : Sem.Result (List Lir.Word × X86.Memory)}
      (hf₁ : Sem.Final (Lir.semStep raw s₁) r)
      (hf₂ : Sem.Final (Lir.semStep (inlineProgramWith l hints raw) s₂) r) :
      MatchedStep l hints raw s₁ s₂
  | sameOom {c₁ c₂ : Nat} (hc : c₁ ≤ c₂ + 4)
      (hoom₁ : Sem.Reaches (Lir.semStep raw) s₁ c₁ (.resource .heap))
      (hoom₂ : Sem.Reaches (Lir.semStep (inlineProgramWith l hints raw)) s₂ c₂ (.resource .heap)) :
      MatchedStep l hints raw s₁ s₂
  | sameTrap {c₁ : Nat} (hc : c₁ ≤ 4)
      (htrap₁ : Sem.Reaches (Lir.semStep raw) s₁ c₁ .trap)
      (htrap₂ : Sem.Reaches (Lir.semStep (inlineProgramWith l hints raw)) s₂ 0 .trap) :
      MatchedStep l hints raw s₁ s₂
  | sync {s₁' s₂' s₁'' s₂'' : Lir.State} {b₁ b₂ : Bool} {c₁ c₂ : Nat}
      (hs₁ : Lir.semStep raw s₁ = .next s₁' b₁)
      (hstar₁ : Sem.Star (Lir.semStep raw) s₁' c₁ s₁'')
      (hs₂ : Lir.semStep (inlineProgramWith l hints raw) s₂ = .next s₂' b₂)
      (hstar₂ : Sem.Star (Lir.semStep (inlineProgramWith l hints raw)) s₂' c₂ s₂'')
      (hchg : (if b₁ then 1 else 0) + c₁ ≤ (if b₂ then 1 else 0) + c₂ + 4)
      (hrel : StateRel l hints raw s₁'' s₂'') :
      MatchedStep l hints raw s₁ s₂

/-! ## Section 5: Entering Functions, Generic `inc` Helper, and Returning to Stacks -/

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

private theorem cond_tnz_one (w : Lir.Word) :
    Lir.Cond.holds .tnz .w64 w 1 = decide ((w &&& 1) ≠ 0) := by
  simp only [Lir.Cond.holds, X86.Encode.truncate64, bne]
  cases h : ((w &&& 1) == 0)
  · simp [beq_eq_false_iff_ne.mp h]
  · simp [beq_iff_eq.mp h]

private theorem cond_uge_iff_not_ult (a b : Lir.Word) :
    Lir.Cond.holds .uge .w64 a b = !Lir.Cond.holds .ult .w64 a b := by
  simp only [Lir.Cond.holds, X86.Encode.truncate64, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  cases h : decide (a.toNat < b.toNat)
  · have hge : b.toNat ≤ a.toNat := Nat.le_of_not_lt (of_decide_eq_false h)
    simp [decide_eq_true hge]
  · have hlt : a.toNat < b.toNat := of_decide_eq_true h
    simp [decide_eq_false (Nat.not_le_of_gt hlt)]

private theorem cond_ne_iff_not_eq (w : Lir.Width) (a b : Lir.Word) :
    Lir.Cond.holds .ne w a b = !Lir.Cond.holds .eq w a b := by
  simp [Lir.Cond.holds, bne]

private theorem retag_odd (x : Lir.Word) : (((x <<< 1) ||| 1) &&& 1) ≠ 0 := by
  intro h
  have h1 : ((((x <<< 1) ||| 1) &&& 1).toBitVec).getLsbD 0 = false := by rw [h]; decide
  simp [UInt64.toBitVec_and, UInt64.toBitVec_or] at h1

private theorem tag_u8_ne_u32 : tagU8Word ≠ tagU32Word := by decide
private theorem tag_boxed_ne_u8 : tagBoxedWord ≠ tagU8Word := by decide
private theorem tag_boxed_ne_u32 : tagBoxedWord ≠ tagU32Word := by decide

/-- Generic `incWrapper` → `Procs.inc` execution in ANY LIR program whose `incWrapper` and
`incProc` match `l`. Reused by `step_inc_site`, `step_arrGetInc_pair`, and `consColdGetInc`. -/
private theorem exec_incWrap_gen {l : Layout} {p : Lir.Program}
    (hIncW : p.funcs[l.incWrapper]? = some (incrementWrapper l.incProc))
    (hIncP : p.funcs[l.incProc]? = some Rt.Rc.Procs.inc)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg} {wLit xVal : Lir.Word}
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (hstmt : B.body[fr.pos] = .call [dst] l.incWrapper [.v x, .imm wLit])
    (hx : fr.env[x]? = some xVal) :
    match evalIncSite xVal mem with
    | .ok mem' =>
      ∃ s₁, Lir.semStep p { mem, ctx, stack := fr :: rest } = .next s₁ true ∧
      Sem.Star (Lir.semStep p) s₁ 1
        { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst 1, dsts := [] } :: rest }
    | .oom =>
      Sem.Reaches (Lir.semStep p) { mem, ctx, stack := fr :: rest } 2 (.resource .heap)
    | .stuck =>
      Sem.Reaches (Lir.semStep p) { mem, ctx, stack := fr :: rest } 2 .stuck := by
  let wEnv : Lir.Env := (({} : Lir.Env).insert 0 xVal).insert 1 wLit
  let pEnv : Lir.Env := ({} : Lir.Env).insert 0 xVal
  let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
  let wFr0 : Lir.Frame := { fn := l.incWrapper, label := 0, pos := 0, env := wEnv }
  let wFr1 : Lir.Frame := { fn := l.incWrapper, label := 0, pos := 1, env := wEnv, dsts := [] }
  let pFr0 : Lir.Frame := { fn := l.incProc, label := 0, pos := 0, env := pEnv }
  have sCallW : Lir.semStep p { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call hF hB hpos hstmt
      (by simp [Lir.evalArgs, Lir.Arg.eval, hx]; try rfl)
      (by simp [Lir.enter, hIncW, incrementWrapper, Lir.bindParams, wFr0, wEnv])
  have sCallP : Lir.semStep p { mem, ctx, stack := wFr0 :: caller' :: rest } =
      .next { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call (F := incrementWrapper l.incProc) (B := { body := #[.call [] l.incProc [.v 0]], term := .ret [.imm 1] })
      hIncW (incWrap_b0 l.incProc) (by simp [wFr0]) rfl
      (by simp only [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; try rfl)
      (by simp [Lir.enter, hIncP, Rt.Rc.Procs.inc, Lir.bindParams, pFr0, pEnv])
  have hRetFinish : ∀ (m : X86.Memory) (envP : Lir.Env),
      Sem.Star (Lir.semStep p)
        { mem := m, ctx, stack := { fn := l.incProc, label := 5, pos := 0, env := envP } :: wFr1 :: caller' :: rest } 0
        { mem := m, ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst 1, dsts := [] } :: rest } := by
    intro m envP
    have r1 : Lir.semStep p { mem := m, ctx, stack := { fn := l.incProc, label := 5, pos := 0, env := envP } :: wFr1 :: caller' :: rest } =
        .next { mem := m, ctx, stack := wFr1 :: caller' :: rest } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_ret_caller hIncP inc_b5 rfl rfl (by simp [Lir.evalArgs]; try rfl) (by simp [wFr1, Lir.bindParams]; try rfl)
    have r2 : Lir.semStep p { mem := m, ctx, stack := wFr1 :: caller' :: rest } =
        .next { mem := m, ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst 1, dsts := [] } :: rest } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_ret_caller hIncW (incWrap_b0 l.incProc) (by simp [wFr1]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller', Lir.bindParams])
    exact .free r1 (.single r2)
  unfold evalIncSite
  by_cases hodd : Lir.Cond.holds .tnz .w64 xVal 1 = true
  · simp only [hodd, ↓reduceIte]
    have sb0 : Lir.semStep p { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } =
        .next { mem, ctx, stack := { pFr0 with label := 5, pos := 0 } :: wFr1 :: caller' :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_br hIncP inc_b0 rfl rfl (by simp [Lir.Arg.eval, pFr0, pEnv]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
      rw [hodd]; simp only [↓reduceIte]
      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) inc_b5 (by simp [Lir.bindParams]; try rfl)]
      simp [pFr0]
    exact ⟨_, sCallW, .charge sCallP (.free sb0 (hRetFinish mem pEnv))⟩
  · have hoddF : Lir.Cond.holds .tnz .w64 xVal 1 = false := by simpa using hodd
    simp only [hoddF, Bool.false_eq_true, ↓reduceIte]
    have sb0 : Lir.semStep p { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } =
        .next { mem, ctx, stack := { pFr0 with label := 1, pos := 0 } :: wFr1 :: caller' :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_br hIncP inc_b0 rfl rfl (by simp [Lir.Arg.eval, pFr0, pEnv]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
      rw [hoddF]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) inc_b1 (by simp [Lir.bindParams]; try rfl)]
      simp [pFr0]
    have haddr : Lir.Addr.eval pEnv ctx (cellAddr 0 4) = some (xVal + Lir.dispWord 4) :=
      addr_cell pEnv ctx 0 xVal 4 (by simp [pEnv])
    cases hload : Lir.loadWord mem .w32 .zero (xVal + Lir.dispWord 4) with
    | none =>
      have hstk : Lir.step p { mem, ctx, stack := { pFr0 with label := 1, pos := 0 } :: wFr1 :: caller' :: rest } = .stuck :=
        step_stmt_none hIncP inc_b1 (by simp [pFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddr, hload])
      exact .charge sCallW (.charge sCallP (.free sb0 (.final (by rw [Lir.semStep, hstk]; exact .stuck))))
    | some cnt =>
      let pEnv1 := pEnv.insert 1 cnt
      have sb1a : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 1, pos := 0 } :: wFr1 :: caller' :: rest } =
          .next { mem, ctx, stack := { pFr0 with label := 1, pos := 1, env := pEnv1 } :: wFr1 :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hIncP inc_b1 (by simp [pFr0]) rfl rfl
          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddr, hload, pEnv1])
      by_cases hslt : Lir.Cond.holds .slt .w32 cnt 0 = true
      · have hneg : 2 ^ 31 ≤ (X86.Width.w32.truncate cnt).toNat :=
          of_decide_eq_true (by rwa [← w32_signedValue_lt_zero])
        have hltF : ¬ ((X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1) := by omega
        have heqF : ¬ ((X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1) := by omega
        simp only [hltF, heqF, ↓reduceIte]
        have sb1b : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 1, pos := 1, env := pEnv1 } :: wFr1 :: caller' :: rest } =
            .next { mem, ctx, stack := { pFr0 with label := 5, pos := 0, env := pEnv1 } :: wFr1 :: caller' :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hIncP inc_b1 (by simp) rfl (by simp [Lir.Arg.eval, pEnv1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [hslt]; simp only [↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) inc_b5 (by simp [Lir.bindParams]; try rfl)]
          simp [pFr0]
        exact ⟨_, sCallW, .charge sCallP (.free sb0 (.free sb1a (.free sb1b (hRetFinish mem pEnv1))))⟩
      · have hsltF : Lir.Cond.holds .slt .w32 cnt 0 = false := by simpa using hslt
        have hnonneg : (X86.Width.w32.truncate cnt).toNat < 2 ^ 31 := by
          have h1 : ¬ (2 ^ 31 ≤ (X86.Width.w32.truncate cnt).toNat) := by
            intro hge
            have : Lir.Cond.holds .slt .w32 cnt 0 = true := by rw [w32_signedValue_lt_zero]; exact decide_eq_true hge
            rw [hsltF] at this; cases this
          have h2 := w32_truncate_lt cnt
          omega
        have sb1b : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 1, pos := 1, env := pEnv1 } :: wFr1 :: caller' :: rest } =
            .next { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: caller' :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hIncP inc_b1 (by simp) rfl (by simp [Lir.Arg.eval, pEnv1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [hsltF]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) inc_b2 (by simp [Lir.bindParams]; try rfl)]
          simp [pFr0]
        by_cases heq : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true
        · have he : (X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1 :=
            of_decide_eq_true (by rwa [← w32_eq_maxMinus1])
          have hltF : ¬ ((X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1) := by omega
          simp only [hltF, he, ↓reduceIte]
          have sb2 : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: caller' :: rest } =
              .next { mem, ctx, stack := { pFr0 with label := 4, pos := 0, env := pEnv1 } :: wFr1 :: caller' :: rest } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br hIncP inc_b2 rfl rfl (by simp [Lir.Arg.eval, pEnv1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [heq]; simp only [↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) inc_b4 (by simp [Lir.bindParams]; try rfl)]
            simp [pFr0]
          have hfail : Lir.step p { mem, ctx, stack := { pFr0 with label := 4, pos := 0, env := pEnv1 } :: wFr1 :: caller' :: rest } = .fail .heap :=
            Lir.step_fail hIncP inc_b4 rfl rfl
          exact .charge sCallW (.charge sCallP (.free sb0 (.free sb1a (.free sb1b (.free sb2 (.final (by rw [Lir.semStep, hfail]; exact .fail)))))))
        · have heqF : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by simpa using heq
          have hltNat : (X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1 := by
            have hne : (X86.Width.w32.truncate cnt).toNat ≠ 2 ^ 31 - 1 := by
              intro h
              have : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true := by
                rw [w32_eq_maxMinus1]; exact decide_eq_true h
              rw [heqF] at this; cases this
            omega
          simp only [hltNat, ↓reduceIte]
          have sb2 : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: caller' :: rest } =
              .next { mem, ctx, stack := { pFr0 with label := 3, pos := 0, env := pEnv1 } :: wFr1 :: caller' :: rest } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br hIncP inc_b2 rfl rfl (by simp [Lir.Arg.eval, pEnv1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [heqF]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) inc_b3 (by simp [Lir.bindParams]; try rfl)]
            simp [pFr0]
          let cnt1 := X86.Width.w32.truncate (cnt + 1)
          let pEnv2 := pEnv1.insert 2 cnt1
          have sb3a : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 3, pos := 0, env := pEnv1 } :: wFr1 :: caller' :: rest } =
              .next { mem, ctx, stack := { pFr0 with label := 3, pos := 1, env := pEnv2 } :: wFr1 :: caller' :: rest } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hIncP inc_b3 (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, pEnv1, pEnv2, cnt1])
          have haddr2 : Lir.Addr.eval pEnv2 ctx (cellAddr 0 4) = some (xVal + Lir.dispWord 4) :=
            addr_cell pEnv2 ctx 0 xVal 4 (by simp only [pEnv2, pEnv1, pEnv, Lir.env_insert_get]; try rfl)
          cases hwr : mem.write? .w32 (xVal + Lir.dispWord 4) cnt1 with
          | error _ =>
            have hstk : Lir.step p { mem, ctx, stack := { pFr0 with label := 3, pos := 1, env := pEnv2 } :: wFr1 :: caller' :: rest } = .stuck :=
              step_stmt_none hIncP inc_b3 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddr2, Lir.Arg.eval, pEnv2, hwr])
            exact .charge sCallW (.charge sCallP (.free sb0 (.free sb1a (.free sb1b (.free sb2 (.free sb3a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))
          | ok mem' =>
            have sb3b : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 3, pos := 1, env := pEnv2 } :: wFr1 :: caller' :: rest } =
                .next { mem := mem', ctx, stack := { pFr0 with label := 3, pos := 2, env := pEnv2 } :: wFr1 :: caller' :: rest } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hIncP inc_b3 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, haddr2, Lir.Arg.eval, pEnv2, hwr])
            have sb3j : Lir.semStep p { mem := mem', ctx, stack := { pFr0 with label := 3, pos := 2, env := pEnv2 } :: wFr1 :: caller' :: rest } =
                .next { mem := mem', ctx, stack := { pFr0 with label := 5, pos := 0, env := pEnv2 } :: wFr1 :: caller' :: rest } false := by
              apply Lir.semStep_next.mpr
              rw [step_jump_ok (vals := []) (ρ' := pEnv2) hIncP inc_b3 (by simp) rfl
                (by simp [Lir.evalArgs]; try rfl) inc_b5 (by simp [Lir.bindParams]; try rfl)]
              simp [pFr0]
            exact ⟨_, sCallW, .charge sCallP (.free sb0 (.free sb1a (.free sb1b (.free sb2 (.free sb3a (.free sb3b (.free sb3j (hRetFinish mem' pEnv2))))))))⟩

theorem enter_rel (l : Layout) (hints : Lir.FunId → FuncHints) (raw : Lir.Program)
    {g : Lir.FunId} {vs : List Lir.Word} :
    (∀ fr₁, Lir.enter raw g vs = some fr₁ →
      ∃ fr₂, Lir.enter (inlineProgramWith l hints raw) g vs = some fr₂ ∧
        FrameRel l hints raw fr₁ fr₂ ∧ fr₁.dsts = []) ∧
    (Lir.enter raw g vs = none ↔ Lir.enter (inlineProgramWith l hints raw) g vs = none) := by
  by_cases hlt : g < l.sourceCount
  · have hget := inlineProgramWith_get_lt l hints raw hlt
    cases hF : raw.funcs[g]? with
    | none => simp [Lir.enter, hget, hF]
    | some F =>
      have hF' : (inlineProgramWith l hints raw).funcs[g]? = some (inlineFuncWith l (hints g) F) := by
        rw [hget, hF]; rfl
      have hparams : (inlineFuncWith l (hints g) F).params = F.params := rfl
      cases hbp : Lir.bindParams {} F.params vs with
      | none => simp [Lir.enter, hF, hF', hparams, hbp]
      | some env =>
        constructor
        · intro fr₁ he₁
          simp only [Lir.enter, hF, hbp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at he₁
          subst he₁
          refine ⟨{ fn := g, label := 0, pos := 0, env }, by simp [Lir.enter, hF', hparams, hbp], ?_, rfl⟩
          cases hB : F.blocks[0]? with
          | none => exact .emptySource hlt hF hB
          | some B =>
            have hcp := ChunkPos.entry l (hints g) F hB
            rw [newLabel_zero] at hcp
            exact .source hlt rfl hF hcp AgreeBelow.refl rfl
        · simp [Lir.enter, hF, hF', hparams, hbp]
  · have hge : l.sourceCount ≤ g := Nat.le_of_not_lt hlt
    have hget := inlineProgramWith_get_ge l hints raw hge
    cases hF : raw.funcs[g]? with
    | none => simp [Lir.enter, hget, hF]
    | some F =>
      have hF' : (inlineProgramWith l hints raw).funcs[g]? = some F := by rw [hget, hF]
      cases hbp : Lir.bindParams {} F.params vs with
      | none => simp [Lir.enter, hF, hF', hbp]
      | some env =>
        constructor
        · intro fr₁ he₁
          simp only [Lir.enter, hF, hbp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at he₁
          subst he₁
          exact ⟨_, by simp [Lir.enter, hF', hbp], .runtime hge, rfl⟩
        · simp [Lir.enter, hF, hF', hbp]

private theorem finish_ret_step {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    {hr : ArrRuntimeFuncs l raw}
    {mem : X86.Memory} {ctx : Lir.Word} {vs : List Lir.Word}
    {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    (hstep₁ : Lir.step raw { mem, ctx, stack := fr₁ :: rest₁ } =
      match rest₁ with
      | [] => .done vs mem
      | caller :: rest =>
        match Lir.bindParams caller.env caller.dsts vs with
        | some env' => .next { mem, ctx, stack := { caller with env := env', dsts := [] } :: rest } false
        | none => .stuck)
    (hstep₂ : Lir.step (inlineProgramWith l hints raw) { mem, ctx, stack := fr₂ :: rest₂ } =
      match rest₂ with
      | [] => .done vs mem
      | caller :: rest =>
        match Lir.bindParams caller.env caller.dsts vs with
        | some env' => .next { mem, ctx, stack := { caller with env := env', dsts := [] } :: rest } false
        | none => .stuck)
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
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
        have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₁ :: rs₂ } =
            .next { mem, ctx, stack := { c₁ with env := env', dsts := [] } :: rs₂ } false :=
          Lir.semStep_next.mpr (by dsimp only [inl]; simp [hstep₂, hbp])
        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by decide)
          ⟨rfl, rfl, .cons (.runtime hge) hrest', fun _ _ h => by cases h; rfl⟩
    | emptySource hlt hF hnone =>
      cases hbp : Lir.bindParams c₁.env c₁.dsts vs with
      | none => exact .rawStuck (by simp [hstep₁, hbp])
      | some env' =>
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: c₁ :: rs₁ } =
            .next { mem, ctx, stack := { c₁ with env := env', dsts := [] } :: rs₁ } false :=
          Lir.semStep_next.mpr (by simp [hstep₁, hbp])
        have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₁ :: rs₂ } =
            .next { mem, ctx, stack := { c₁ with env := env', dsts := [] } :: rs₂ } false :=
          Lir.semStep_next.mpr (by dsimp only [inl]; simp [hstep₂, hbp])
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
        have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
            .next { mem, ctx, stack := { c₂ with env := env₂', dsts := [] } :: rs₂ } false :=
          Lir.semStep_next.mpr (by dsimp only [inl]; simp [hstep₂, hbp₂])
        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by decide)
          ⟨rfl, rfl, .cons (.source hlt hfn hF hcp hag' rfl) hrest', fun _ _ h => by cases h; rfl⟩
  | consDecSlow hwrap hlt hfn hF hdsts₁ hdsts₂ hfree hfreeBlk hjoinBlk hcpNext hagree hrest' =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst x inLbl
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, hwDsts⟩
    rcases hfree with ⟨hfLbl, hfPos⟩
    obtain ⟨jb, hjbGet, hjbParams, hjbSz, hjbStmt⟩ := hjoinBlk
    cases vs with
    | cons _ _ => exact .rawStuck (by simp [hstep₁, hwDsts, Lir.bindParams]; try rfl)
    | nil =>
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: wrapFr :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } false :=
        Lir.semStep_next.mpr (by rw [hstep₁]; simp [hwDsts, Lir.bindParams])
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } false :=
        Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams])
      have hF' : inl.funcs[c₂.fn]? = some (inlineFuncWith l (hints c₁.fn) F) := by
        rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
      have hrawRet : Lir.semStep raw { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst 1, dsts := [] } :: rs₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller (vals := [1]) (by rw [hwFn]; exact hr.decWrap)
          (by rw [hwLbl]; exact decWrap_b0 l.decProc)
          (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [hdsts₁, Lir.bindParams]; try rfl)
      have hinlJmp : Lir.semStep inl { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := inLbl + 5, pos := 0, dsts := [] } :: rs₂ } false := by
        apply Lir.semStep_next.mpr
        change Lir.step inl _ = _
        rw [step_jump_ok (fr := { c₂ with dsts := [] }) (vals := []) (ρ' := c₂.env)
          hF' (by rw [hfLbl]; exact hfreeBlk) (by simp [hfPos]) rfl
          (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
        rw [hfLbl]
        have hle : decide (inLbl + 5 ≤ inLbl + 4) = false := decide_eq_false (by dsimp only [Lir.Label]; omega)
        rw [hle]
      have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
        rw [Array.getElem?_eq_getElem hjbSz] at hjbStmt; exact Option.some.inj hjbStmt
      have hinlAsgn : Lir.semStep inl
          { mem, ctx, stack := { c₂ with label := inLbl + 5, pos := 0, dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := inLbl + 5, pos := 1, env := c₂.env.insert dst 1, dsts := [] } :: rs₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (p := inl) (mem := mem) (ctx := ctx) (rest := rs₂)
          hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
      exact .sync hs₁ (.single hrawRet) hs₂ (.free hinlJmp (.single hinlAsgn)) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) rfl) hrest',
          fun _ _ h => by cases h; rfl⟩
  | consArrSetDec hwrap hlt hfn hF hdsts₁ hdsts₂ hdecPos hltLbl hdecBlk harr hjoinBlk hcpNext hagree hrest' =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst arr tOld vArr decLbl joinLbl
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, hwDsts, hw4⟩
    rcases hdecPos with ⟨hdLbl, hdPos⟩
    obtain ⟨jb, hjbGet, hjbParams⟩ := hjoinBlk
    cases vs with
    | cons _ _ => exact .rawStuck (by simp [hstep₁, hwDsts, Lir.bindParams]; try rfl)
    | nil =>
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: wrapFr :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } false :=
        Lir.semStep_next.mpr (by rw [hstep₁]; simp [hwDsts, Lir.bindParams])
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } false :=
        Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams])
      have hF' : inl.funcs[c₂.fn]? = some (inlineFuncWith l (hints c₁.fn) F) := by
        rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
      have hrawRet : Lir.semStep raw { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst vArr, dsts := [] } :: rs₁ } false := by
        apply Lir.semStep_next.mpr
        have hblk : (wrapSetAdaptive (adaptiveFns l)).blocks[13]? = some {
            body := #[
              .call [17, 18] (adaptiveFns l).boxed.set [.v 0, .v 3, .v 2],
              .call [] (adaptiveFns l).boxed.ops.dec [.v 18]],
            term := .ret [.v 17] } := rfl
        exact Lir.step_ret_caller (vals := [vArr]) (by rw [hwFn]; exact hr.wrapSet) (by rw [hwLbl]; exact hblk)
          (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, hw4]; try rfl)
          (by simp [hdsts₁, Lir.bindParams]; try rfl)
      have hinlJmp : Lir.semStep inl { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := joinLbl, pos := 0, env := c₂.env.insert dst vArr, dsts := [] } :: rs₂ } false := by
        apply Lir.semStep_next.mpr
        change Lir.step inl _ = _
        rw [step_jump_ok (fr := { c₂ with dsts := [] }) (vals := [vArr]) (ρ' := c₂.env.insert dst vArr)
          hF' (by rw [hdLbl]; exact hdecBlk) (by simp [hdPos]) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, harr]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
        rw [hdLbl]
        have hle : decide (joinLbl ≤ decLbl) = false := decide_eq_false (Nat.not_le.mpr hltLbl)
        rw [hle]
      exact .sync hs₁ (.single hrawRet) hs₂ (.single hinlJmp) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst vArr) rfl) hrest',
          fun _ _ h => by cases h; rfl⟩
  | consColdRedirect hlt hfn hF hdsts₁ hdsts₂ htmpGe hcoldPos hltLbl hcoldBlk hcoldSz hcoldTerm
      hjoinBlk hcpNext hagree hrest' =>
    rename_i F B c₁ c₂ rs₁ rs₂ dst tmpReg coldLbl joinLbl coldBlk
    rcases hcoldPos with ⟨hcLbl, hcPos⟩
    obtain ⟨jb, hjbGet, hjbParams⟩ := hjoinBlk
    cases vs with
    | nil => exact .rawStuck (by simp [hstep₁, hdsts₁, Lir.bindParams]; try rfl)
    | cons v vs' =>
      cases vs' with
      | cons _ _ => exact .rawStuck (by simp [hstep₁, hdsts₁, Lir.bindParams]; try rfl)
      | nil =>
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: c₁ :: rs₁ } =
            .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst v, dsts := [] } :: rs₁ } false :=
          Lir.semStep_next.mpr (by rw [hstep₁]; simp [hdsts₁, Lir.bindParams])
        have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
            .next { mem, ctx, stack := { c₂ with env := c₂.env.insert tmpReg v, dsts := [] } :: rs₂ } false :=
          Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams])
        have hF' : inl.funcs[c₂.fn]? = some (inlineFuncWith l (hints c₁.fn) F) := by
          rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
        have hinlJmp : Lir.semStep inl
            { mem, ctx, stack := { c₂ with env := c₂.env.insert tmpReg v, dsts := [] } :: rs₂ } =
            .next { mem, ctx, stack :=
              { c₂ with label := joinLbl, pos := 0, env := (c₂.env.insert tmpReg v).insert dst v, dsts := [] } :: rs₂ } false := by
          apply Lir.semStep_next.mpr
          change Lir.step inl _ = _
          rw [step_jump_ok (fr := { c₂ with env := c₂.env.insert tmpReg v, dsts := [] })
            (vals := [v]) (ρ' := (c₂.env.insert tmpReg v).insert dst v)
            hF' (by rw [hcLbl]; exact hcoldBlk) (by simp [hcPos, hcoldSz]) hcoldTerm
            (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
          rw [hcLbl]
          have hle : decide (joinLbl ≤ coldLbl) = false := decide_eq_false (Nat.not_le.mpr hltLbl)
          rw [hle]
        exact .sync hs₁ (.refl _) hs₂ (.single hinlJmp) (by simp)
          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge htmpGe v).insert_same dst v) rfl) hrest',
            fun _ _ h => by cases h; rfl⟩
  | consColdGetInc hlt hfn hF hB hposLt hstmt2 hne hdsts₁ hdsts₂ htResGe htIncGe htNe
      hcoldPos hltLbl hcoldBlk hcoldSz hcoldS1 hcoldTerm hjoinBlk hcpNext hagree hrest' =>
    rename_i F B c₁ c₂ rs₁ rs₂ dst incDst tRes tInc wLit coldLbl joinLbl coldBlk
    rcases hcoldPos with ⟨hcLbl, hcPos⟩
    obtain ⟨jb, hjbGet, hjbParams, hjbSz, hjbStmt⟩ := hjoinBlk
    cases vs with
    | nil => exact .rawStuck (by simp [hstep₁, hdsts₁, Lir.bindParams]; try rfl)
    | cons v vs' =>
      cases vs' with
      | cons _ _ => exact .rawStuck (by simp [hstep₁, hdsts₁, Lir.bindParams]; try rfl)
      | nil =>
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: c₁ :: rs₁ } =
            .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst v, dsts := [] } :: rs₁ } false :=
          Lir.semStep_next.mpr (by rw [hstep₁]; simp [hdsts₁, Lir.bindParams])
        have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
            .next { mem, ctx, stack := { c₂ with env := c₂.env.insert tRes v, dsts := [] } :: rs₂ } false :=
          Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams])
        have hF' : inl.funcs[c₂.fn]? = some (inlineFuncWith l (hints c₁.fn) F) := by
          rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
        have hinc₁ := exec_incWrap_gen hr.incWrap hr.incProc
          (fr := { c₁ with env := c₁.env.insert dst v, dsts := [] }) (rest := rs₁)
          (mem := mem) (ctx := ctx) (dst := incDst) (x := dst) (wLit := wLit) (xVal := v)
          hF hB hposLt hstmt2 (by simp)
        have hcoldPosLt : 1 < coldBlk.body.size := by omega
        have hcoldBody1 : coldBlk.body[1] = .call [tInc] l.incWrapper [.v tRes, .imm 1] := by
          rw [Array.getElem?_eq_getElem hcoldPosLt] at hcoldS1; exact Option.some.inj hcoldS1
        have hinc₂ := exec_incWrap_gen (inlineProgramWith_incWrap l hints raw hr)
          (inlineProgramWith_incProc l hints raw hr)
          (fr := { c₂ with env := c₂.env.insert tRes v, dsts := [] }) (rest := rs₂)
          (mem := mem) (ctx := ctx) (dst := tInc) (x := tRes) (wLit := 1) (xVal := v)
          hF' (by rw [hcLbl]; exact hcoldBlk) (by simp [hcPos, hcoldSz])
          (by simp only [hcPos]; exact hcoldBody1) (by simp)
        cases hev : evalIncSite v mem with
        | stuck =>
          rw [hev] at hinc₁
          exact .rawStuckWithin (by omega) (.free hs₁ hinc₁)
        | oom =>
          rw [hev] at hinc₁ hinc₂
          exact .sameOom (by omega) (.free hs₁ hinc₁) (.free hs₂ hinc₂)
        | ok mem' =>
          rw [hev] at hinc₁ hinc₂
          obtain ⟨s₁i, hsi1, hst1⟩ := hinc₁
          obtain ⟨s₂i, hsi2, hst2⟩ := hinc₂
          let env₂b := (c₂.env.insert tRes v).insert tInc 1
          have htRes2 : env₂b[tRes]? = some v := by
            simp only [env₂b]; rw [Lir.env_insert_ne _ _ htNe]; simp
          have hinlJmp : Lir.semStep inl
              { mem := mem', ctx, stack := { c₂ with pos := 2, env := env₂b, dsts := [] } :: rs₂ } =
              .next { mem := mem', ctx, stack :=
                { c₂ with label := joinLbl, pos := 0, env := env₂b.insert dst v, dsts := [] } :: rs₂ } false := by
            apply Lir.semStep_next.mpr
            change Lir.step inl _ = _
            rw [step_jump_ok (fr := { c₂ with pos := 2, env := env₂b, dsts := [] })
              (vals := [v]) (ρ' := env₂b.insert dst v)
              hF' (by rw [hcLbl]; exact hcoldBlk) (by simp [hcoldSz]) hcoldTerm
              (by simp [Lir.evalArgs, Lir.Arg.eval, htRes2]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
            rw [hcLbl]
            have hle : decide (joinLbl ≤ coldLbl) = false := decide_eq_false (Nat.not_le.mpr hltLbl)
            rw [hle]
          have hjb0 : jb.body[0] = .assign incDst (.arg (.imm 1)) := by
            rw [Array.getElem?_eq_getElem hjbSz] at hjbStmt; exact Option.some.inj hjbStmt
          have hinlAsgn : Lir.semStep inl
              { mem := mem', ctx, stack := { c₂ with label := joinLbl, pos := 0, env := env₂b.insert dst v, dsts := [] } :: rs₂ } =
              .next { mem := mem', ctx, stack :=
                { c₂ with label := joinLbl, pos := 1, env := (env₂b.insert dst v).insert incDst 1, dsts := [] } :: rs₂ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt (p := inl) (mem := mem') (ctx := ctx) (rest := rs₂)
              hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
          have hst2' : Sem.Star (Lir.semStep inl) s₂i 1
              { mem := mem', ctx, stack := { c₂ with pos := 2, env := env₂b, dsts := [] } :: rs₂ } := by
            simpa [hcPos, env₂b] using hst2
          have hag' : AgreeBelow (freshBase F) ((c₁.env.insert dst v).insert incDst 1)
              ((env₂b.insert dst v).insert incDst 1) :=
            (((hagree.insert_ge htResGe v).insert_ge htIncGe 1).insert_same dst v).insert_same incDst 1
          exact .sync hs₁ (.charge hsi1 hst1) hs₂
            (.charge hsi2 (hst2'.trans (.free hinlJmp (.single hinlAsgn)))) (by simp)
            ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' rfl) hrest',
              fun _ _ h => by cases h; rfl⟩

/-! ## Section 6: Single-Site & Pair Simulation Lemmas -/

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
private theorem wrapGetAdaptive_b0 (t : ArrAdaptiveFns) : (wrapGetAdaptive t).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapGetAdaptive_b1 (t : ArrAdaptiveFns) : (wrapGetAdaptive t).blocks[1]? =
    some { term := .trap, cold := true } := rfl
private theorem wrapGetAdaptive_b2 (t : ArrAdaptiveFns) : (wrapGetAdaptive t).blocks[2]? =
    some { body := #[.assign 2 (.bin .shr .w64 (.v 1) (.imm 1)),
                     .assign 3 (.load .w64 .zero (cellAddr 0 8))],
           term := .br .ult .w64 (.v 2) (.v 3) ⟨3, []⟩ ⟨1, []⟩ } := rfl
private theorem wrapGetAdaptive_b3 (t : ArrAdaptiveFns) : (wrapGetAdaptive t).blocks[3]? =
    some { body := #[.assign 4 (.load .w16 .zero (cellAddr 0 2))],
           term := .br .eq .w64 (.v 4) (.imm tagU8Word) ⟨4, []⟩ ⟨5, []⟩ } := rfl
private theorem wrapGetAdaptive_b4 (t : ArrAdaptiveFns) : (wrapGetAdaptive t).blocks[4]? =
    some { body := #[.call [5] t.u8.get [.v 0, .v 2],
                     .assign 6 (.bin .shl .w64 (.v 5) (.imm 1)),
                     .assign 7 (.bin .or .w64 (.v 6) (.imm 1))],
           term := .ret [.v 7] } := rfl
private theorem wrapGetAdaptive_b5 (t : ArrAdaptiveFns) : (wrapGetAdaptive t).blocks[5]? =
    some { term := .br .eq .w64 (.v 4) (.imm tagU32Word) ⟨6, []⟩ ⟨7, []⟩ } := rfl
private theorem wrapGetAdaptive_b6 (t : ArrAdaptiveFns) : (wrapGetAdaptive t).blocks[6]? =
    some { body := #[.call [8] t.u32.get [.v 0, .v 2],
                     .assign 9 (.bin .shl .w64 (.v 8) (.imm 1)),
                     .assign 10 (.bin .or .w64 (.v 9) (.imm 1))],
           term := .ret [.v 10] } := rfl
private theorem wrapGetAdaptive_b7 (t : ArrAdaptiveFns) : (wrapGetAdaptive t).blocks[7]? =
    some { body := #[.call [11] t.boxed.get [.v 0, .v 2]],
           term := .ret [.v 11] } := rfl
private theorem wrapSetAdaptive_b0 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapSetAdaptive_b1 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[1]? =
    some { term := .trap, cold := true } := rfl
private theorem wrapSetAdaptive_b2 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[2]? =
    some { body := #[.assign 3 (.bin .shr .w64 (.v 1) (.imm 1)),
                     .assign 4 (.load .w64 .zero (cellAddr 0 8))],
           term := .br .ult .w64 (.v 3) (.v 4) ⟨3, []⟩ ⟨1, []⟩ } := rfl
private theorem wrapSetAdaptive_b3 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[3]? =
    some { body := #[.assign 5 (.load .w16 .zero (cellAddr 0 2))],
           term := .br .eq .w64 (.v 5) (.imm tagU8Word) ⟨4, []⟩ ⟨9, []⟩ } := rfl
private theorem wrapSetAdaptive_b4 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[4]? =
    some { body := #[.assign 6 (.bin .and .w64 (.v 2) (.imm maskNotU8))],
           term := .br .eq .w64 (.v 6) (.imm 1) ⟨5, []⟩ ⟨6, []⟩ } := rfl
private theorem wrapSetAdaptive_b5 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[5]? =
    some { body := #[.assign 7 (.bin .shr .w64 (.v 2) (.imm 1)),
                     .call [8] t.u8.set [.v 0, .v 3, .v 7]],
           term := .ret [.v 8] } := rfl
private theorem wrapSetAdaptive_b9 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[9]? =
    some { term := .br .eq .w64 (.v 5) (.imm tagU32Word) ⟨10, []⟩ ⟨13, []⟩ } := rfl
private theorem wrapSetAdaptive_b10 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[10]? =
    some { body := #[.assign 13 (.bin .and .w64 (.v 2) (.imm maskNotU32))],
           term := .br .eq .w64 (.v 13) (.imm 1) ⟨11, []⟩ ⟨12, []⟩ } := rfl
private theorem wrapSetAdaptive_b11 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[11]? =
    some { body := #[.assign 14 (.bin .shr .w64 (.v 2) (.imm 1)),
                     .call [15] t.u32.set [.v 0, .v 3, .v 14]],
           term := .ret [.v 15] } := rfl
private theorem wrapSetAdaptive_b13 (t : ArrAdaptiveFns) : (wrapSetAdaptive t).blocks[13]? =
    some { body := #[.call [17, 18] t.boxed.set [.v 0, .v 3, .v 2],
                     .call [] t.boxed.ops.dec [.v 18]],
           term := .ret [.v 17] } := rfl
private theorem opsSize_b0 : Ops.size.blocks[0]? =
    some { body := #[.assign 1 (.load .w64 .zero (cellAddr 0 8))], term := .ret [.v 1] } := rfl
private theorem opsGet_b0 (k : ElemKind) : (Ops.get k).blocks[0]? =
    some { body := #[.assign 2 (.load .w64 .zero (cellAddr 0 8))],
           term := .br .ult .w64 (.v 1) (.v 2) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem opsGet_b1 (k : ElemKind) : (Ops.get k).blocks[1]? =
    some { body := #[.assign 3 (.load k.width .zero (Ops.elemAt k 0 1))],
           term := .ret [.v 3] } := rfl
private theorem opsGet_b2 (k : ElemKind) : (Ops.get k).blocks[2]? =
    some { term := .trap, cold := true } := rfl
private theorem opsSet_b0 (t : Ops.Fns) (k : ElemKind) : (Ops.set t k).blocks[0]? =
    some { body := #[.assign 3 (.load .w64 .zero (cellAddr 0 8))],
           term := .br .ult .w64 (.v 1) (.v 3) ⟨1, []⟩ ⟨5, []⟩ } := rfl
private theorem opsSet_b1 (t : Ops.Fns) (k : ElemKind) : (Ops.set t k).blocks[1]? =
    some { body := #[.assign 4 (.load .w32 .zero (cellAddr 0 4))],
           term := .br .eq .w32 (.v 4) (.imm 0) ⟨2, []⟩ ⟨3, []⟩ } := rfl
private theorem opsSet_b2 (t : Ops.Fns) (k : ElemKind) : (Ops.set t k).blocks[2]? =
    some { body := #[.assign 5 (.load k.width .zero (Ops.elemAt k 0 1)),
                     .store k.width (Ops.elemAt k 0 1) (.v 2)],
           term := .ret (Ops.results k (.v 0) (.v 5)) } := rfl
private theorem opsSet_b5 (t : Ops.Fns) (k : ElemKind) : (Ops.set t k).blocks[5]? =
    some { term := .trap, cold := true } := rfl
private theorem wrapPushAdaptive_b0 (t : ArrAdaptiveFns) : (wrapPushAdaptive t).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨6, []⟩ } := rfl
private theorem wrapPushAdaptive_b6 (t : ArrAdaptiveFns) : (wrapPushAdaptive t).blocks[6]? =
    some { body := #[.assign 9 (.load .w16 .zero (cellAddr 0 2))],
           term := .br .eq .w64 (.v 9) (.imm tagU8Word) ⟨7, []⟩ ⟨12, []⟩ } := rfl
private theorem wrapPushAdaptive_b7 (t : ArrAdaptiveFns) : (wrapPushAdaptive t).blocks[7]? =
    some { body := #[.assign 10 (.bin .and .w64 (.v 1) (.imm maskNotU8))],
           term := .br .eq .w64 (.v 10) (.imm 1) ⟨8, []⟩ ⟨9, []⟩ } := rfl
private theorem wrapPushAdaptive_b8 (t : ArrAdaptiveFns) : (wrapPushAdaptive t).blocks[8]? =
    some { body := #[.assign 11 (.bin .shr .w64 (.v 1) (.imm 1)),
                     .call [12] t.u8.push [.v 0, .v 11]],
           term := .ret [.v 12] } := rfl
private theorem wrapPushAdaptive_b12 (t : ArrAdaptiveFns) : (wrapPushAdaptive t).blocks[12]? =
    some { term := .br .eq .w64 (.v 9) (.imm tagU32Word) ⟨13, []⟩ ⟨16, []⟩ } := rfl
private theorem wrapPushAdaptive_b13 (t : ArrAdaptiveFns) : (wrapPushAdaptive t).blocks[13]? =
    some { body := #[.assign 21 (.bin .and .w64 (.v 1) (.imm maskNotU32))],
           term := .br .eq .w64 (.v 21) (.imm 1) ⟨14, []⟩ ⟨15, []⟩ } := rfl
private theorem wrapPushAdaptive_b14 (t : ArrAdaptiveFns) : (wrapPushAdaptive t).blocks[14]? =
    some { body := #[.assign 22 (.bin .shr .w64 (.v 1) (.imm 1)),
                     .call [23] t.u32.push [.v 0, .v 22]],
           term := .ret [.v 23] } := rfl
private theorem wrapPushAdaptive_b16 (t : ArrAdaptiveFns) : (wrapPushAdaptive t).blocks[16]? =
    some { body := #[.call [27] t.boxed.push [.v 0, .v 1]],
           term := .ret [.v 27] } := rfl
private theorem opsPush_b0 (t : Ops.Fns) (k : ElemKind) : (Ops.push t k).blocks[0]? =
    some { body := #[.assign 2 (.load .w64 .zero (cellAddr 0 8)),
                     .assign 3 (.load .w64 .zero (cellAddr 0 16)),
                     .assign 4 (.load .w32 .zero (cellAddr 0 4))],
           term := .br .eq .w32 (.v 4) (.imm 0) ⟨1, []⟩ ⟨4, []⟩ } := rfl
private theorem opsPush_b1 (t : Ops.Fns) (k : ElemKind) : (Ops.push t k).blocks[1]? =
    some { term := .br .ult .w64 (.v 2) (.v 3) ⟨2, []⟩ ⟨3, []⟩ } := rfl
private theorem opsPush_b2 (t : Ops.Fns) (k : ElemKind) : (Ops.push t k).blocks[2]? =
    some { body := #[.store k.width (Ops.elemAt k 0 2) (.v 1),
                     .assign 5 (.bin .add .w64 (.v 2) (.imm 1)),
                     .store .w64 (cellAddr 0 8) (.v 5)],
           term := .ret [.v 0] } := rfl

private theorem elemAddrK_eval (k : ElemKind) (env : Lir.Env) (ctx : Lir.Word)
    (arr idx : Lir.VReg) (va vi : Lir.Word)
    (ha : env[arr]? = some va) (hi : env[idx]? = some vi) :
    Lir.Addr.eval env ctx (elemAddrK k arr idx) = some (va + vi * k.scale.word + 24) := by
  have h24 : Lir.dispWord 24 = 24 := by decide
  simp [elemAddrK, Lir.Addr.eval, ha, hi, h24]

private theorem opsElemAtK_eval (k : ElemKind) (env : Lir.Env) (ctx : Lir.Word)
    (arr idx : Lir.VReg) (va vi : Lir.Word)
    (ha : env[arr]? = some va) (hi : env[idx]? = some vi) :
    Lir.Addr.eval env ctx (Ops.elemAt k arr idx) = some (va + vi * k.scale.word + 24) :=
  elemAddrK_eval k env ctx arr idx va vi ha hi

private theorem elemAddr_eval (env : Lir.Env) (ctx : Lir.Word) (arr idx : Lir.VReg) (va vi : Lir.Word)
    (ha : env[arr]? = some va) (hi : env[idx]? = some vi) :
    Lir.Addr.eval env ctx (elemAddr arr idx) = some (va + vi * 8 + 24) := by
  have h := elemAddrK_eval .boxed env ctx arr idx va vi ha hi
  simpa [elemAddr, ElemKind.scale, X86.Scale.word] using h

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
      (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) decArr_b1 (by simp [Lir.bindParams]; try rfl)]
    rfl
  have h1 : Lir.semStep raw
      { mem, ctx, stack := { fn := l.decProc, label := 1, pos := 0, env := (({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0 } :: caller :: rest } =
      .next { mem, ctx, stack := { fn := l.decProc, label := 6, pos := 0, env := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (va := v) (vb := 1) hr.decProc decArr_b1 rfl rfl
      (by simp only [Lir.Arg.eval, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
    rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (vals := [0]) (ρ' := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0)
      (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) decArr_b6 (by simp [Lir.bindParams]; try rfl)]
    rfl
  have h2 : Lir.semStep raw
      { mem, ctx, stack := { fn := l.decProc, label := 6, pos := 0, env := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0 } :: caller :: rest } =
      .next { mem, ctx, stack := { fn := l.decProc, label := 10, pos := 0, env := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (va := 0) (vb := 0) hr.decProc decArr_b6 rfl rfl
      (by simp [Lir.Arg.eval]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
    have hcond : Lir.Cond.holds .eq .w64 0 0 = true := by decide
    rw [hcond]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (vals := []) (ρ' := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0)
      (by simp [Lir.evalArgs]; try rfl) decArr_b10 (by simp [Lir.bindParams]; try rfl)]
    rfl
  have h3 : Lir.semStep raw
      { mem, ctx, stack := { fn := l.decProc, label := 10, pos := 0, env := ((({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0).insert 8 0 } :: caller :: rest } =
      .next { mem, ctx, stack := { caller with dsts := [] } :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_ret_caller (vals := []) hr.decProc decArr_b10 rfl rfl
      (by simp [Lir.evalArgs]; try rfl) (by simp [hcDsts, Lir.bindParams]; try rfl)
  exact .free h0 (.free h1 (.free h2 (.single h3)))

/-- Matched step for an inlined `inc dst x` site. -/
private theorem step_inc_site {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg} {wLit : Lir.Word}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] l.incWrapper [.v x, .imm wLit])
    (hcls : classify l (hints fr₁.fn) B.body[fr₁.pos] = some (.inc dst x))
    (hnp : ∀ s2 rest2, B.body.toList.drop (fr₁.pos + 1) = s2 :: rest2 →
      classifyPair l (hints fr₁.fn) B.body[fr₁.pos] s2 = none)
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
  let h := hints fr₁.fn
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
    rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
  have hxLt : (x : Nat) < freshBase F := by
    have hargs := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
    exact Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargs
  cases hx₁ : fr₁.env[x]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, hx₁])
  | some v =>
    have hx₂ : fr₂.env[x]? = some v := by rw [← hagree x hxLt]; exact hx₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, tail, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ :=
      hcp.stmt_split hposLt hcls hnp
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hjbBody hcpNext
    have hb0 : (inlineFuncWith l h F).blocks[fr₂.label]? = some {
        params := params, body := acc.reverse.toArray,
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨fr₂.label + 5, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
      simpa using hpre 0 (by decide)
    have hb1 : (inlineFuncWith l h F).blocks[fr₂.label + 1]? = some {
        body := #[.assign baseTmp (.load .w32 .zero (cellAddr x 4))],
        term := .br .ult .w32 (.v baseTmp) (.imm (UInt64.ofNat (Rt.Rc.maxCount - 1))) ⟨fr₂.label + 2, []⟩ ⟨fr₂.label + 3, []⟩,
        cold := B.cold } := by simpa using hpre 1 (by decide)
    have hb2 : (inlineFuncWith l h F).blocks[fr₂.label + 2]? = some {
        body := #[.assign (baseTmp + 1) (.bin .add .w32 (.v baseTmp) (.imm 1)),
                  .store .w32 (cellAddr x 4) (.v (baseTmp + 1))],
        term := .jump ⟨fr₂.label + 5, []⟩, cold := B.cold } := by simpa using hpre 2 (by decide)
    have hb3 : (inlineFuncWith l h F).blocks[fr₂.label + 3]? = some {
        body := #[],
        term := .br .eq .w32 (.v baseTmp) (.imm (UInt64.ofNat (Rt.Rc.maxCount - 1))) ⟨fr₂.label + 4, []⟩ ⟨fr₂.label + 5, []⟩,
        cold := true } := by simpa using hpre 3 (by decide)
    have hb4 : (inlineFuncWith l h F).blocks[fr₂.label + 4]? = some {
        body := #[], term := .fail .heap, cold := true } := by simpa using hpre 4 (by decide)
    have hjbSz : 0 < jb.body.size := by
      have := congrArg List.length hjbBody; rw [Array.length_toList] at this; simp at this; omega
    have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
      have : jb.body.toList[0]? = some (.assign dst (.arg (.imm 1))) := by rw [hjbBody]; simp
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbSz] at this; exact Option.some.inj this
    have hinPosEnd : fr₂.pos = acc.reverse.toArray.size := by simp [hInPos]
    have hjoin : ∀ (m : X86.Memory) (envJ : Lir.Env),
        Lir.semStep inl { mem := m, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := envJ } :: rest₂ } =
          .next { mem := m, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := envJ.insert dst 1 } :: rest₂ } false := by
      intro m envJ; apply Lir.semStep_next.mpr
      exact Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
    have hraw := exec_incWrap_gen hr.incWrap hr.incProc (mem := mem) (ctx := ctx) (rest := rest₁) hF hcp.hB hposLt hstmt hx₁
    unfold evalIncSite at hraw
    by_cases hodd : Lir.Cond.holds .tnz .w64 v 1 = true
    · simp only [hodd, ↓reduceIte] at hraw
      obtain ⟨s₁, hs₁, hst₁⟩ := hraw
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, hx₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        rw [hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
        simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 5 ≤ fr₂.label))]
      exact .sync hs₁ hst₁ hs₂ (.single (hjoin mem fr₂.env)) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdst₂) hrest,
          fun _ _ h => by cases h; rfl⟩
    · have hoddF : Lir.Cond.holds .tnz .w64 v 1 = false := by simpa using hodd
      simp only [hoddF, Bool.false_eq_true, ↓reduceIte] at hraw
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, hx₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        rw [hoddF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl)]
        simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 1 ≤ fr₂.label))]
      have haddr₂ : Lir.Addr.eval fr₂.env ctx (cellAddr x 4) = some (v + Lir.dispWord 4) :=
        addr_cell fr₂.env ctx x v 4 hx₂
      cases hload : Lir.loadWord mem .w32 .zero (v + Lir.dispWord 4) with
      | none =>
        rw [hload] at hraw
        exact .rawStuckWithin (by omega) hraw
      | some cnt =>
        rw [hload] at hraw; dsimp only at hraw
        let env2a := fr₂.env.insert baseTmp cnt
        have hx2a : env2a[x]? = some v := by
          simp only [env2a]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact hx₂
        have hb1s : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr₂, hload, env2a])
        by_cases hult : Lir.Cond.holds .ult .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true
        · have hultNat : (X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1 :=
            of_decide_eq_true (by rwa [← w32_ult_maxMinus1])
          simp only [hultNat, ↓reduceIte] at hraw
          have hb1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env2a } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [hult]; simp only [↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb2 (by simp [Lir.bindParams]; try rfl)]
            simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 2 ≤ fr₂.label + 1))]
          let cnt1 : Lir.Word := X86.Width.w32.truncate (cnt + 1)
          let env2b := env2a.insert (baseTmp + 1) cnt1
          have hb2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env2a } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2b } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hF' hb2 (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, env2a, env2b, cnt1])
          have haddr2b : Lir.Addr.eval env2b ctx (cellAddr x 4) = some (v + Lir.dispWord 4) :=
            addr_cell env2b ctx x v 4 (by simp only [env2b]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact hx2a)
          cases hwr : mem.write? .w32 (v + Lir.dispWord 4) cnt1 with
          | error _ =>
            simp only [cnt1] at hwr; rw [hwr] at hraw; exact .rawStuckWithin (by omega) hraw
          | ok mem' =>
            simp only [cnt1] at hwr; rw [hwr] at hraw
            obtain ⟨s₁, hs₁, hst₁⟩ := hraw
            have hb2b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2b } :: rest₂ } =
                .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hF' hb2 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, haddr2b, Lir.Arg.eval, env2b, cnt1, hwr])
            have hb2j : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b } :: rest₂ } =
                .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env2b } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [step_jump_ok (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b }) (vals := []) (ρ' := env2b) hF' hb2 (by simp) rfl
                (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 5 ≤ fr₂.label + 2))]
            have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst 1) (env2b.insert dst 1) :=
              ((hagree.insert_ge hTmpGe cnt).insert_ge (by dsimp only [Lir.VReg] at *; omega) cnt1).insert_same dst 1
            exact .sync hs₁ hst₁ hs₂ (.free hb1s (.free hb1b (.free hb2a (.free hb2b (.free hb2j (.single (hjoin mem' env2b))))))) (by simp)
              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
        · have hultF : Lir.Cond.holds .ult .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by simpa using hult
          have hultNatF : ¬ ((X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1) := by
            intro hlt'; rw [w32_ult_maxMinus1] at hultF; rw [decide_eq_true hlt'] at hultF; cases hultF
          simp only [hultNatF, ↓reduceIte] at hraw
          have hb1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [hultF]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb3 (by simp [Lir.bindParams]; try rfl)]
            simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 3 ≤ fr₂.label + 1))]
          by_cases heq : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true
          · have heqNat : (X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1 :=
              of_decide_eq_true (by rwa [← w32_eq_maxMinus1])
            simp only [heqNat, ↓reduceIte] at hraw
            have hb3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env2a } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a }) hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
              rw [heq]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb4 (by simp [Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 4 ≤ fr₂.label + 3))]
            have hfail : Lir.step inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env2a } :: rest₂ } = .fail .heap :=
              Lir.step_fail hF' hb4 rfl rfl
            exact .sameOom (c₁ := 2) (c₂ := 0) (by omega) hraw (.free hs₂ (.free hb1s (.free hb1b (.free hb3b (.final (by rw [Lir.semStep, hfail]; exact .fail))))))
          · have heqF : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by simpa using heq
            have heqNatF : ¬ ((X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1) := by
              intro h'; rw [w32_eq_maxMinus1] at heqF; rw [decide_eq_true h'] at heqF; cases heqF
            simp only [heqNatF, ↓reduceIte] at hraw
            obtain ⟨s₁, hs₁, hst₁⟩ := hraw
            have hb3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env2a } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a }) hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
              rw [heqF]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 5 ≤ fr₂.label + 3))]
            have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst 1) (env2a.insert dst 1) :=
              (hagree.insert_ge hTmpGe cnt).insert_same dst 1
            exact .sync hs₁ hst₁ hs₂ (.free hb1s (.free hb1b (.free hb3b (.single (hjoin mem env2a))))) (by simp)
              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

/-- Matched step for an inlined `dec dst x` site (`sle 0` single branch on shared path,
cold `rc == 0` / static check). -/
private theorem step_dec_site {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] l.decWrapper [.v x])
    (hcls : classify l (hints fr₁.fn) B.body[fr₁.pos] = some (.dec dst x))
    (hnp : ∀ s2 rest2, B.body.toList.drop (fr₁.pos + 1) = s2 :: rest2 →
      classifyPair l (hints fr₁.fn) B.body[fr₁.pos] s2 = none)
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
  let h := hints fr₁.fn
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
    rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
  have hxLt : (x : Nat) < freshBase F := by
    have hargs := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
    exact Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargs
  cases hx₁ : fr₁.env[x]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, hx₁])
  | some v =>
    have hx₂ : fr₂.env[x]? = some v := by rw [← hagree x hxLt]; exact hx₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, tail, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ :=
      hcp.stmt_split hposLt hcls hnp
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hjbBody hcpNext
    have hb0 : (inlineFuncWith l h F).blocks[fr₂.label]? = some {
        params := params, body := acc.reverse.toArray,
        term := .br .tnz .w64 (.v x) (.imm 1) ⟨fr₂.label + 5, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
      simpa using hpre 0 (by decide)
    have hb1 : (inlineFuncWith l h F).blocks[fr₂.label + 1]? = some {
        body := #[.assign baseTmp (.load .w32 .zero (cellAddr x 4))],
        term := .br .sle .w32 (.v baseTmp) (.imm 0) ⟨fr₂.label + 3, []⟩ ⟨fr₂.label + 2, []⟩,
        cold := B.cold } := by simpa using hpre 1 (by decide)
    have hb2 : (inlineFuncWith l h F).blocks[fr₂.label + 2]? = some {
        body := #[.assign (baseTmp + 1) (.bin .sub .w32 (.v baseTmp) (.imm 1)),
                  .store .w32 (cellAddr x 4) (.v (baseTmp + 1))],
        term := .jump ⟨fr₂.label + 5, []⟩, cold := B.cold } := by simpa using hpre 2 (by decide)
    have hb3 : (inlineFuncWith l h F).blocks[fr₂.label + 3]? = some {
        body := #[],
        term := .br .eq .w32 (.v baseTmp) (.imm 0) ⟨fr₂.label + 4, []⟩ ⟨fr₂.label + 5, []⟩,
        cold := true } := by simpa using hpre 3 (by decide)
    have hb4 : (inlineFuncWith l h F).blocks[fr₂.label + 4]? = some {
        body := #[.call [] l.decProc [.v x]],
        term := .jump ⟨fr₂.label + 5, []⟩, cold := true } := by simpa using hpre 4 (by decide)
    have hjbSz : 0 < jb.body.size := by
      have := congrArg List.length hjbBody; rw [Array.length_toList] at this; simp at this; omega
    have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
      have : jb.body.toList[0]? = some (.assign dst (.arg (.imm 1))) := by rw [hjbBody]; simp
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbSz] at this; exact Option.some.inj this
    have hinPosEnd : fr₂.pos = acc.reverse.toArray.size := by simp [hInPos]
    let wEnv : Lir.Env := ({} : Lir.Env).insert 0 v
    let pEnv : Lir.Env := ({} : Lir.Env).insert 0 v
    let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    let wFr0 : Lir.Frame := { fn := l.decWrapper, label := 0, pos := 0, env := wEnv }
    let wFr1 : Lir.Frame := { fn := l.decWrapper, label := 0, pos := 1, env := wEnv, dsts := [] }
    let pFr0 : Lir.Frame := { fn := l.decProc, label := 0, pos := 0, env := pEnv }
    let pEnv1 : Lir.Env := (pEnv.insert 1 v).insert 2 0
    have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval, hx₁]; try rfl)
        (by simp [Lir.enter, hr.decWrap, decrementWrapper, Lir.bindParams, wFr0, wEnv])
    have hCallP : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } =
        .next { mem, ctx, stack := pFr0 :: wFr1 :: caller₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hr.decWrap (decWrap_b0 l.decProc) (by simp [wFr0]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv]; try rfl)
        (by simp [Lir.enter, hr.decProc, Rt.Rc.Gen.decArr, Lir.bindParams, pFr0, pEnv])
    have hD0 : Lir.semStep raw { mem, ctx, stack := pFr0 :: wFr1 :: caller₁' :: rest₁ } =
        .next { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv1 } :: wFr1 :: caller₁' :: rest₁ } false := by
      apply Lir.semStep_next.mpr
      rw [step_jump_ok (vals := [v, 0]) (ρ' := pEnv1) hr.decProc decArr_b0 rfl rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, pFr0, pEnv]; try rfl) decArr_b1 (by simp [Lir.bindParams, pEnv1]; try rfl)]
      simp [pFr0]
    have hRetDone : ∀ (m : X86.Memory) (envP : Lir.Env),
        envP[8]? = some 0 →
        Sem.Star (Lir.semStep raw)
          { mem := m, ctx, stack := { pFr0 with label := 6, pos := 0, env := envP } :: wFr1 :: caller₁' :: rest₁ } 0
          { mem := m, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } := by
      intro m envP h8
      have s6 : Lir.semStep raw { mem := m, ctx, stack := { pFr0 with label := 6, pos := 0, env := envP } :: wFr1 :: caller₁' :: rest₁ } =
          .next { mem := m, ctx, stack := { pFr0 with label := 10, pos := 0, env := envP } :: wFr1 :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.decProc decArr_b6 rfl rfl (by simp [Lir.Arg.eval, h8]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        have hcond : Lir.Cond.holds .eq .w64 0 0 = true := by decide
        rw [hcond]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) decArr_b10 (by simp [Lir.bindParams]; try rfl)]
        simp [pFr0]
      have s10 : Lir.semStep raw { mem := m, ctx, stack := { pFr0 with label := 10, pos := 0, env := envP } :: wFr1 :: caller₁' :: rest₁ } =
          .next { mem := m, ctx, stack := wFr1 :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.decProc decArr_b10 rfl rfl (by simp [Lir.evalArgs]; try rfl) (by simp [wFr1, Lir.bindParams]; try rfl)
      have sW : Lir.semStep raw { mem := m, ctx, stack := wFr1 :: caller₁' :: rest₁ } =
          .next { mem := m, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.decWrap (decWrap_b0 l.decProc) (by simp [wFr1]) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl)
      exact .free s6 (.free s10 (.single sW))
    have hjoin : ∀ (m : X86.Memory) (envJ : Lir.Env),
        Lir.semStep inl { mem := m, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := envJ } :: rest₂ } =
          .next { mem := m, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := envJ.insert dst 1 } :: rest₂ } false := by
      intro m envJ; apply Lir.semStep_next.mpr
      exact Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
    by_cases hodd : Lir.Cond.holds .tnz .w64 v 1 = true
    · have hD1 : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv1 } :: wFr1 :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { pFr0 with label := 6, pos := 0, env := pEnv1.insert 8 0 } :: wFr1 :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.decProc decArr_b1 rfl rfl (by simp only [Lir.Arg.eval, pEnv1, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        rw [hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (vals := [0]) (by simp [Lir.evalArgs, Lir.Arg.eval, pEnv1]; try rfl) decArr_b6 (by simp [Lir.bindParams]; try rfl)]
        simp [pFr0]
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, hx₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        rw [hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
        simp [decide_eq_false (by dsimp only [Lir.Label]; omega : ¬(fr₂.label + 5 ≤ fr₂.label))]
      exact .sync hs₁ (.charge hCallP (.free hD0 (.free hD1 (hRetDone mem _ (by simp)))))
        hs₂ (.single (hjoin mem fr₂.env)) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
    · have hoddF : Lir.Cond.holds .tnz .w64 v 1 = false := by simpa using hodd
      have hD1 : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv1 } :: wFr1 :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.decProc decArr_b1 rfl rfl (by simp only [Lir.Arg.eval, pEnv1, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        rw [hoddF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) decArr_b2 (by simp [Lir.bindParams]; try rfl)]
        simp [pFr0]
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, hx₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        rw [hoddF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl)]
        simp [decide_eq_false (by dsimp only [Lir.Label]; omega : ¬(fr₂.label + 1 ≤ fr₂.label))]
      have haddr₁ : Lir.Addr.eval pEnv1 ctx (cellAddr 1 4) = some (v + Lir.dispWord 4) :=
        addr_cell pEnv1 ctx 1 v 4 (by simp only [pEnv1, Lir.env_insert_get]; try rfl)
      have haddr₂ : Lir.Addr.eval fr₂.env ctx (cellAddr x 4) = some (v + Lir.dispWord 4) :=
        addr_cell fr₂.env ctx x v 4 hx₂
      cases hload : Lir.loadWord mem .w32 .zero (v + Lir.dispWord 4) with
      | none =>
        have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: caller₁' :: rest₁ } = .stuck :=
          step_stmt_none hr.decProc decArr_b2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr₁, hload])
        exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hs₁ (.charge hCallP (.free hD0 (.free hD1 (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
      | some cnt =>
        let pEnv2 := pEnv1.insert 3 cnt
        let env2a := fr₂.env.insert baseTmp cnt
        have hx2a : env2a[x]? = some v := by
          simp only [env2a]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at hxLt ⊢; omega)]; exact hx₂
        have hD2a : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv1 } :: wFr1 :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv2 } :: wFr1 :: caller₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hr.decProc decArr_b2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr₁, hload, pEnv2])
        have hb1s : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr₂, hload, env2a])
        by_cases hsle : Lir.Cond.holds .sle .w32 cnt 0 = true
        · have hb1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [hsle]; simp only [↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb3 (by simp [Lir.bindParams]; try rfl)]
            simp [decide_eq_false (by dsimp only [Lir.Label]; omega : ¬(fr₂.label + 3 ≤ fr₂.label + 1))]
          by_cases heq0 : Lir.Cond.holds .eq .w32 cnt 0 = true
          · -- rc == 0: both call `l.decProc` (`Gen.decArr`), suspended via `consDecSlow`
            have hb3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env2a } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a }) hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
              rw [heq0]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb4 (by simp [Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label]; omega : ¬(fr₂.label + 4 ≤ fr₂.label + 3))]
            have hDecP2 := inlineProgramWith_decProc l hints raw hr
            have hb4c : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env2a } :: rest₂ } =
                .next { mem, ctx, stack := pFr0 :: { fr₂ with label := fr₂.label + 4, pos := 1, env := env2a, dsts := [] } :: rest₂ } true := by
              apply Lir.semStep_next.mpr
              exact Lir.step_call (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := env2a }) (vs := [v]) hF' hb4 (by simp) rfl
                (by simp [Lir.evalArgs, Lir.Arg.eval, hx2a]; try rfl)
                (by dsimp only [inl]; simp [Lir.enter, hDecP2, Rt.Rc.Gen.decArr, Lir.bindParams, pFr0, pEnv])
            have hdecGe : l.sourceCount ≤ l.decProc := by simp [Layout.decProc, Layout.incProc]; omega
            have hstackRel : StackRel l hints raw (pFr0 :: wFr1 :: caller₁' :: rest₁)
                (pFr0 :: { fr₂ with label := fr₂.label + 4, pos := 1, env := env2a, dsts := [] } :: rest₂) :=
              .cons (.runtime hdecGe)
                (.consDecSlow ⟨rfl, rfl, rfl, rfl⟩ hlt hfn hF rfl rfl ⟨rfl, rfl⟩ hb4
                  ⟨jb, hjbGet, hjbParams, hjbSz, by rw [Array.getElem?_eq_getElem hjbSz, hjb0]⟩
                  hcpNext (hagree.insert_ge hTmpGe cnt) hrest)
            exact .sync hs₁ (.single hCallP) hs₂ (.free hb1s (.free hb1b (.free hb3b (.single hb4c)))) (by simp)
              ⟨rfl, rfl, hstackRel, fun _ _ h => by cases h; rfl⟩
          · -- cnt <s 0 (static/immortal cell): skip decrement
            have heq0F : Lir.Cond.holds .eq .w32 cnt 0 = false := by simpa using heq0
            have hslt : Lir.Cond.holds .slt .w32 cnt 0 = true := by
              have hle := (w32_sle_zero_iff cnt).mp hsle
              have hne : (X86.Width.w32.truncate cnt).toNat ≠ 0 := by
                intro h0
                have : Lir.Cond.holds .eq .w32 cnt 0 = true := by rw [w32_eq_zero]; exact decide_eq_true h0
                rw [heq0F] at this; cases this
              rcases hle with h0 | hneg
              · exact absurd h0 hne
              · rw [w32_signedValue_lt_zero]; exact decide_eq_true hneg
            have hD2b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv2 } :: wFr1 :: caller₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with label := 6, pos := 0, env := pEnv2.insert 8 0 } :: wFr1 :: caller₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br hr.decProc decArr_b2 (by simp) rfl (by simp [Lir.Arg.eval, pEnv2]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
              rw [hslt]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (vals := [0]) (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv2, pEnv1, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; try rfl)
                decArr_b6 (by simp [Lir.bindParams]; try rfl)]
              simp [pFr0]
            have hb3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env2a } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a }) hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
              rw [heq0F]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label]; omega : ¬(fr₂.label + 5 ≤ fr₂.label + 3))]
            have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst 1) (env2a.insert dst 1) :=
              (hagree.insert_ge hTmpGe cnt).insert_same dst 1
            exact .sync hs₁ (.charge hCallP (.free hD0 (.free hD1 (.free hD2a (.free hD2b (hRetDone mem _ (by simp)))))))
              hs₂ (.free hb1s (.free hb1b (.free hb3b (.single (hjoin mem env2a))))) (by simp)
              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
        · -- cnt >s 0 (shared cell): inline `rc -= 1` fallthrough
          have hsleF : Lir.Cond.holds .sle .w32 cnt 0 = false := by simpa using hsle
          have heq0F : Lir.Cond.holds .eq .w32 cnt 0 = false := by
            have hne := w32_not_sle_zero_imp_ne_zero hsleF
            rw [w32_eq_zero]; exact decide_eq_false hne
          have hsltF : Lir.Cond.holds .slt .w32 cnt 0 = false := by
            cases h : Lir.Cond.holds .slt .w32 cnt 0
            · rfl
            · exact absurd ((w32_sle_zero_iff cnt).mpr (Or.inr (of_decide_eq_true (by rwa [← w32_signedValue_lt_zero])))) (by simp [hsleF])
          have hD2b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv2 } :: wFr1 :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with label := 3, pos := 0, env := pEnv2 } :: wFr1 :: caller₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br hr.decProc decArr_b2 (by simp) rfl (by simp [Lir.Arg.eval, pEnv2]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [hsltF]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) decArr_b3 (by simp [Lir.bindParams]; try rfl)]
            simp [pFr0]
          have hD3b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 3, pos := 0, env := pEnv2 } :: wFr1 :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with label := 4, pos := 0, env := pEnv2 } :: wFr1 :: caller₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br hr.decProc decArr_b3 rfl rfl (by simp [Lir.Arg.eval, pEnv2]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [heq0F]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) decArr_b4 (by simp [Lir.bindParams]; try rfl)]
            simp [pFr0]
          let cnt1 : Lir.Word := X86.Width.w32.truncate (cnt - 1)
          let pEnv3 := pEnv2.insert 4 cnt1
          have hD4a : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 4, pos := 0, env := pEnv2 } :: wFr1 :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with label := 4, pos := 1, env := pEnv3 } :: wFr1 :: caller₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hr.decProc decArr_b4 (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, pEnv2, pEnv3, cnt1])
          have haddrP3 : Lir.Addr.eval pEnv3 ctx (cellAddr 1 4) = some (v + Lir.dispWord 4) :=
            addr_cell pEnv3 ctx 1 v 4 (by simp only [pEnv3, pEnv2, pEnv1, Lir.env_insert_get]; try rfl)
          cases hwr : mem.write? .w32 (v + Lir.dispWord 4) cnt1 with
          | error _ =>
            have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 4, pos := 1, env := pEnv3 } :: wFr1 :: caller₁' :: rest₁ } = .stuck :=
              step_stmt_none hr.decProc decArr_b4 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrP3, Lir.Arg.eval, pEnv3, hwr])
            exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hs₁ (.charge hCallP (.free hD0 (.free hD1 (.free hD2a (.free hD2b (.free hD3b (.free hD4a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))
          | ok mem' =>
            have hD4b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 4, pos := 1, env := pEnv3 } :: wFr1 :: caller₁' :: rest₁ } =
                .next { mem := mem', ctx, stack := { pFr0 with label := 4, pos := 2, env := pEnv3 } :: wFr1 :: caller₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hr.decProc decArr_b4 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrP3, Lir.Arg.eval, pEnv3, hwr])
            have hD4j : Lir.semStep raw { mem := mem', ctx, stack := { pFr0 with label := 4, pos := 2, env := pEnv3 } :: wFr1 :: caller₁' :: rest₁ } =
                .next { mem := mem', ctx, stack := { pFr0 with label := 6, pos := 0, env := pEnv3.insert 8 0 } :: wFr1 :: caller₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [step_jump_ok (vals := [0]) (ρ' := pEnv3.insert 8 0) hr.decProc decArr_b4 (by simp) rfl
                (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv3, pEnv2, pEnv1, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; try rfl)
                decArr_b6 (by simp [Lir.bindParams]; try rfl)]
              simp [pFr0]
            let env2b := env2a.insert (baseTmp + 1) cnt1
            have hb1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env2a } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a }) hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
              rw [hsleF]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb2 (by simp [Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 2 ≤ fr₂.label + 1))]
            have hb2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env2a } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2b } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hF' hb2 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, env2a, env2b, cnt1])
            have haddr2b : Lir.Addr.eval env2b ctx (cellAddr x 4) = some (v + Lir.dispWord 4) :=
              addr_cell env2b ctx x v 4 (by simp only [env2b]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact hx2a)
            have hb2b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2b } :: rest₂ } =
                .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hF' hb2 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, haddr2b, Lir.Arg.eval, env2b, hwr])
            have hb2j : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b } :: rest₂ } =
                .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env2b } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [step_jump_ok (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b }) (vals := []) (ρ' := env2b) hF' hb2 (by simp) rfl
                (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 5 ≤ fr₂.label + 2))]
            have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst 1) (env2b.insert dst 1) :=
              ((hagree.insert_ge hTmpGe cnt).insert_ge (by dsimp only [Lir.VReg] at *; omega) cnt1).insert_same dst 1
            exact .sync hs₁ (.charge hCallP (.free hD0 (.free hD1 (.free hD2a (.free hD2b (.free hD3b (.free hD4a (.free hD4b (.free hD4j (hRetDone mem' _ (by simp)))))))))))
              hs₂ (.free hb1s (.free hb1b (.free hb2a (.free hb2b (.free hb2j (.single (hjoin mem' env2b))))))) (by simp)
              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

/-- Raw `allocWrapper idx` → `Gen.alloc` execution on the array route (exact match to `evalAllocReserve`
+ `writeFieldsMem`). -/
private theorem raw_alloc_exec_arr {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg} {vals : List Lir.Word}
    (hF : raw.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls) (hok : lay.ok = true)
    (hlen : args.length = c.arity)
    (hstmt : B.body[fr.pos] = .call [dst] (l.allocWrapper idx) args)
    (hargs : Lir.evalArgs fr.env args = some vals) :
    match evalAllocReserve lay cls mem ctx with
    | .ok addr mem₂ =>
      match writeFieldsMem mem₂ addr 0 vals with
      | some mem' =>
        ∃ s₁, Lir.semStep raw { mem, ctx, stack := fr :: rest } = .next s₁ true ∧
        Sem.Star (Lir.semStep raw) s₁ 1
          { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst addr, dsts := [] } :: rest }
      | none =>
        Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 .stuck
    | .oom =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 (.resource .heap)
    | .stuck =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 .stuck := by
  have hvlen : vals.length = c.arity := by
    have := evalArgs_length hargs
    omega
  obtain ⟨wEnv, hwBind, _, hwLookup⟩ := bindParams_range_lookup c.arity 0 vals {} hvlen
  have hrange : List.range c.arity = List.range' 0 c.arity := List.range_eq_range'
  rw [← hrange] at hwBind
  have hwrapF := hr.allocWrap idx c hc
  have hprocF : raw.funcs[l.allocProc idx]? = some (Rt.Rc.Gen.allocFunc lay cls) := by
    have := hr.allocProc idx c hc
    rw [← hlay, Rt.Rc.Gen.alloc_eq hok hcls] at this
    exact this
  let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
  let wFr0 : Lir.Frame := { fn := l.allocWrapper idx, label := 0, pos := 0, env := wEnv }
  let wFr1 : Lir.Frame := { fn := l.allocWrapper idx, label := 0, pos := 1, env := wEnv, dsts := [c.arity] }
  let pFr0 : Lir.Frame := { fn := l.allocProc idx, label := 0, pos := 0, env := {} }
  have hstep1 : Lir.semStep raw { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call hF hB hpos hstmt hargs
      (by simp [Lir.enter, hwrapF, allocationWrapper, hwBind, wFr0])
  have hstep2 : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller' :: rest } =
      .next { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call (fr := wFr0) (rs := [c.arity]) (g := l.allocProc idx) (as := []) (vs := [])
      hwrapF rfl (by simp [allocationWrapper, wFr0]) (by simp [allocationWrapper, wFr0])
      (by simp [Lir.evalArgs])
      (by simp [Lir.enter, hprocF, Rt.Rc.Gen.allocFunc, Lir.bindParams, pFr0])
  let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
  have hfinish : ∀ (addr : Lir.Word) (mem₁ : X86.Memory) (envP : Lir.Env),
      match mem₁.write? .w64 (addr + Lir.dispWord 0) hdr with
      | .error _ =>
        Sem.Reaches (Lir.semStep raw)
          { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } 0 .stuck
      | .ok mem₂ =>
        match writeFieldsMem mem₂ addr 0 vals with
        | some mem' =>
          Sem.Star (Lir.semStep raw)
            { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } 0
            { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst addr, dsts := [] } :: rest }
        | none =>
          Sem.Reaches (Lir.semStep raw)
            { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } 0 .stuck := by
    intro addr mem₁ envP
    cases hwH : mem₁.write? .w64 (addr + Lir.dispWord 0) hdr with
    | error _ =>
      dsimp only
      apply Sem.Reaches.final
      have hst : Lir.step raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } = .stuck := by
        unfold Lir.step
        simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec,
          addr_cell (envP.insert 5 addr) ctx 5 addr 0 (by simp), Lir.Arg.eval, hdr, hwH]
      rw [Lir.semStep, hst]; exact .stuck
    | ok mem₂ =>
      dsimp only
      have s5_0 : Lir.semStep raw
          { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } =
          .next { mem := mem₂, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 1, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr })
          hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
          (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec,
            addr_cell (envP.insert 5 addr) ctx 5 addr 0 (by simp), Lir.Arg.eval, hdr, hwH])
      have s5_1 : Lir.semStep raw
          { mem := mem₂, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 1, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } =
          .next { mem := mem₂, ctx, stack := { fn := l.allocWrapper idx, label := 0, pos := 1, env := wEnv.insert c.arity addr, dsts := [] } :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 5, pos := 1, env := envP.insert 5 addr }) hprocF (by rfl) (by rfl)]
        simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Lir.evalArgs, Lir.Arg.eval, Lir.bindParams, wFr1]
      have hstores := exec_allocWrapper_stores (p := raw) (wrap := l.allocWrapper idx)
        (proc := l.allocProc idx) (fields := c.arity) (addr := addr) (ctx := ctx)
        (rest := caller' :: rest) (env := wEnv.insert c.arity addr)
        hwrapF (by simp) (j := 0) (vals := vals) (mem := mem₂) (by omega)
        (fun i hi => by
          rw [Nat.zero_add, Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]
          simpa using hwLookup i (by omega))
      cases hwf : writeFieldsMem mem₂ addr 0 vals with
      | none =>
        rw [hwf] at hstores
        exact .free s5_0 (.free s5_1 hstores)
      | some mem' =>
        rw [hwf] at hstores
        have sRet : Lir.semStep raw
            { mem := mem', ctx, stack := { fn := l.allocWrapper idx, label := 0, pos := 1 + c.arity, env := wEnv.insert c.arity addr, dsts := [] } :: caller' :: rest } =
            .next { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst addr, dsts := [] } :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term (fr := { fn := l.allocWrapper idx, label := 0, pos := 1 + c.arity, env := wEnv.insert c.arity addr, dsts := [] })
            hwrapF rfl (by simp [allocationWrapper]; omega)]
          simp [allocationWrapper, Lir.evalArgs, Lir.Arg.eval, Lir.bindParams, caller']
        exact .free s5_0 (.free s5_1 (hstores.trans (.free sRet (.refl _))))
  unfold evalAllocReserve
  dsimp only
  cases hload0 : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord (Int.ofNat (8 * cls))) with
  | none =>
    dsimp only
    refine .charge hstep1 (.charge hstep2 (.final ?_))
    have hst : Lir.step raw { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } = .stuck := by
      unfold Lir.step
      have h0 : (Rt.Rc.Gen.allocFunc lay cls).blocks[0]? = some (Rt.Rc.Gen.allocFunc lay cls).blocks[0]! := rfl
      have hlt0 : 0 < (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
      have hget0 : (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body[0] =
          .assign 0 (.load .w64 .zero (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls)))) := rfl
      simp only [hprocF, pFr0, h0, hlt0, ↓reduceDIte, hget0,
        Lir.Stmt.exec, Lir.Rhs.eval, Rt.Rc.Procs.ctx, addr_ctx, Option.bind_eq_bind, Option.bind_some,
        Option.bind_none, hload0]
    rw [Lir.semStep, hst]; exact .stuck
  | some p0 =>
    dsimp only
    let e0 : Lir.Env := ({} : Lir.Env).insert 0 p0
    have s0 : Lir.semStep raw { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } =
        .next { mem, ctx, stack := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 } :: wFr1 :: caller' :: rest } false := by
      apply Lir.semStep_next.mpr
      have hlt0 : 0 < (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
      have hget0 : (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body[0]'hlt0 =
          .assign 0 (.load .w64 .zero (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls)))) := rfl
      exact Lir.step_stmt (fr := pFr0) (B := (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!)
        hprocF rfl hlt0 hget0 rfl
        (by simp only [Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx,
          Option.bind_eq_bind, Option.bind_some, hload0, pFr0, e0])
    by_cases hp0 : Lir.Cond.holds .eq .w64 p0 0 = true
    · simp only [hp0, ↓reduceIte]
      have s1 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 } :: wFr1 :: caller' :: rest } =
          .next { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 }) hprocF (by rfl) (by rfl)]
        simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
          e0, hp0, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
      cases hlb : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.bumpOff) with
      | none =>
        dsimp only
        refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.final ?_))))
        have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } = .stuck := by
          unfold Lir.step
          simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hlb]
        rw [Lir.semStep, hst]; exact .stuck
      | some b0 =>
        dsimp only
        let e2 := e0.insert 2 b0
        have s2 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } =
            .next { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 } :: wFr1 :: caller' :: rest } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 })
            hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
            (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hlb, e2])
        cases hll : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.limitOff) with
        | none =>
          dsimp only
          refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.final ?_)))))
          have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 } :: wFr1 :: caller' :: rest } = .stuck := by
            unfold Lir.step
            simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hll]
          rw [Lir.semStep, hst]; exact .stuck
        | some lim =>
          dsimp only
          let e3 := e2.insert 3 lim
          have he3_2 : e3[2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e2]
          have s3 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 } :: wFr1 :: caller' :: rest } =
              .next { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 } :: wFr1 :: caller' :: rest } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 })
              hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
              (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hll, e3])
          cases hovf : Lir.Ovf.eval .addC b0 (UInt64.ofNat (Rt.Rc.classBytes cls)) with
          | mk b1 ovf =>
            dsimp only
            let e4 := e3.insert 4 b1
            cases ovf with
            | true =>
              simp only [↓reduceIte]
              have s4 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 } :: wFr1 :: caller' :: rest } =
                  .next { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 }) hprocF (by rfl) (by rfl)]
                simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
                  he3_2, hovf, Lir.takeEdge, Lir.evalArgs, Lir.bindParams, e4]
              refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.final ?_)))))))
              have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } = .fail .heap := by
                rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]; rfl
              rw [Lir.semStep, hst]; exact .fail
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have s4 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 } :: wFr1 :: caller' :: rest } =
                  .next { mem, ctx, stack := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 }) hprocF (by rfl) (by rfl)]
                simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
                  he3_2, hovf, Lir.takeEdge, Lir.evalArgs, Lir.bindParams, e4]
              have he4_3 : e4[3]? = some lim := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e3]
              have he4_2 : e4[2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by decide), he3_2]
              by_cases hule : Lir.Cond.holds .ule .w64 b1 lim = true
              · simp only [hule, ↓reduceIte]
                have s5 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } =
                    .next { mem, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]
                  simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval,
                    e4, he4_3, hule, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
                cases hwb : mem.write? .w64 (ctx + Lir.dispWord Rt.bumpOff) b1 with
                | error _ =>
                  dsimp only
                  refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.final ?_))))))))
                  have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } = .stuck := by
                    unfold Lir.step
                    simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, Lir.Stmt.exec,
                      addr_ctx, Lir.Arg.eval, e4, hwb]
                  rw [Lir.semStep, hst]; exact .stuck
                | ok mem₁ =>
                  dsimp only
                  have s6 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } =
                      .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 1, env := e4 } :: wFr1 :: caller' :: rest } false := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 })
                      hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
                      (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, Lir.Stmt.exec,
                        addr_ctx, Lir.Arg.eval, e4, hwb])
                  have s7 : Lir.semStep raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 1, env := e4 } :: wFr1 :: caller' :: rest } =
                      .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := e4.insert 5 b0 } :: wFr1 :: caller' :: rest } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 4, pos := 1, env := e4 }) hprocF (by rfl) (by rfl)]
                    simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval,
                      he4_2, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
                  have hf := hfinish b0 mem₁ e4
                  cases hwH : mem₁.write? .w64 (b0 + Lir.dispWord 0) hdr with
                  | error _ =>
                    dsimp only; rw [hwH] at hf; dsimp only at hf
                    exact .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 hf)))))))))
                  | ok mem₂ =>
                    dsimp only; rw [hwH] at hf; dsimp only at hf
                    cases hwf : writeFieldsMem mem₂ b0 0 vals with
                    | none =>
                      dsimp only; rw [hwf] at hf
                      exact .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 hf)))))))))
                    | some mem' =>
                      dsimp only; rw [hwf] at hf
                      exact ⟨_, hstep1, .charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 hf))))))))⟩
              · have huleF : Lir.Cond.holds .ule .w64 b1 lim = false := by simpa using hule
                simp only [huleF, Bool.false_eq_true, ↓reduceIte]
                have s5 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } =
                    .next { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]
                  simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval,
                    e4, he4_3, huleF, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
                refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.final ?_))))))))
                have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } = .fail .heap := by
                  rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]; rfl
                rw [Lir.semStep, hst]; exact .fail
    · have hp0F : Lir.Cond.holds .eq .w64 p0 0 = false := by simpa using hp0
      simp only [hp0F, Bool.false_eq_true, ↓reduceIte]
      have s1 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 } :: wFr1 :: caller' :: rest } =
          .next { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 }) hprocF (by rfl) (by rfl)]
        simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
          e0, hp0F, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
      cases hlp1 : Lir.loadWord mem .w64 .zero (p0 + Lir.dispWord 0) with
      | none =>
        dsimp only
        refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.final ?_))))
        have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } = .stuck := by
          unfold Lir.step
          simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec, Lir.Rhs.eval,
            addr_cell e0 ctx 0 p0 0 (by simp [e0]), hlp1]
        rw [Lir.semStep, hst]; exact .stuck
      | some p1 =>
        dsimp only
        let e1 := e0.insert 1 p1
        have he1_0 : e1[0]? = some p0 := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e0]
        have s2 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } =
            .next { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 } :: wFr1 :: caller' :: rest } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 })
            hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
            (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec, Lir.Rhs.eval,
              addr_cell e0 ctx 0 p0 0 (by simp [e0]), hlp1, e1])
        cases hwh : mem.write? .w64 (ctx + Lir.dispWord (Int.ofNat (8 * cls))) p1 with
        | error _ =>
          dsimp only
          refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.final ?_)))))
          have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 } :: wFr1 :: caller' :: rest } = .stuck := by
            unfold Lir.step
            have h1 : (Rt.Rc.Gen.allocFunc lay cls).blocks[1]? = some (Rt.Rc.Gen.allocFunc lay cls).blocks[1]! := rfl
            have hlt1 : 1 < (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
            have hget1 : (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!.body[1] =
                .store .w64 (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls))) (Rt.Rc.Procs.v 1) := rfl
            simp only [hprocF, h1, hlt1, ↓reduceDIte, hget1, Lir.Stmt.exec, Rt.Rc.Procs.ctx,
              Rt.Rc.Procs.v, addr_ctx, Lir.Arg.eval, Option.bind_eq_bind, Option.bind_some,
              e1, Lir.env_insert_self, hwh]
          rw [Lir.semStep, hst]; exact .stuck
        | ok mem₁ =>
          dsimp only
          have s3 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 } :: wFr1 :: caller' :: rest } =
              .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 2, env := e1 } :: wFr1 :: caller' :: rest } false := by
            apply Lir.semStep_next.mpr
            have hlt1 : 1 < (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
            have hget1 : (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!.body[1]'hlt1 =
                .store .w64 (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls))) (Rt.Rc.Procs.v 1) := rfl
            exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 })
              (B := (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!)
              hprocF rfl hlt1 hget1 rfl
              (by simp only [Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, Lir.Stmt.exec,
                addr_ctx, Lir.Arg.eval, Option.bind_eq_bind, Option.bind_some, e1, Lir.env_insert_self, hwh])
          have s4 : Lir.semStep raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 2, env := e1 } :: wFr1 :: caller' :: rest } =
              .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := e1.insert 5 p0 } :: wFr1 :: caller' :: rest } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 1, pos := 2, env := e1 }) hprocF (by rfl) (by rfl)]
            simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval,
              he1_0, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
          have hf := hfinish p0 mem₁ e1
          cases hwH : mem₁.write? .w64 (p0 + Lir.dispWord 0) hdr with
          | error _ =>
            dsimp only; rw [hwH] at hf; dsimp only at hf
            exact .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 hf))))))
          | ok mem₂ =>
            dsimp only; rw [hwH] at hf; dsimp only at hf
            cases hwf : writeFieldsMem mem₂ p0 0 vals with
            | none =>
              dsimp only; rw [hwf] at hf
              exact .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 hf))))))
            | some mem' =>
              dsimp only; rw [hwf] at hf
              exact ⟨_, hstep1, .charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 hf)))))⟩


set_option maxHeartbeats 800000 in
/-- Matched step for an inlined `alloc` (`l.allocWrapper idx`) site. -/
private theorem step_alloc_site {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hclsOpt : lay.cls? = some cls) (hok : lay.ok = true)
    (hlen : args.length = c.arity) (hnoDst : argsContainVReg dst args = false)
    (hstmt : B.body[fr₁.pos] = .call [dst] (l.allocWrapper idx) args)
    (hcls : classify l (hints fr₁.fn) B.body[fr₁.pos] = some (.alloc dst idx lay cls args))
    (hnp : ∀ s2 rest2, B.body.toList.drop (fr₁.pos + 1) = s2 :: rest2 →
      classifyPair l (hints fr₁.fn) B.body[fr₁.pos] s2 = none)
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
  let h := hints fr₁.fn
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
    rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
  cases hargs₁ : Lir.evalArgs fr₁.env args with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, hargs₁])
  | some vals =>
    have hargs₂ : Lir.evalArgs fr₂.env args = some vals := (hagree.evalArgs_eq hargsLt).symm.trans hargs₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, postJ, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ :=
      hcp.stmt_split hposLt hcls hnp
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hjbBody hcpNext
    let headOff := Int.ofNat (8 * cls)
    let bytes := UInt64.ofNat (Rt.Rc.classBytes cls)
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let pubInit := Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr) :: mkFieldStores dst 0 args
    have hpubLen : pubInit.length = 1 + args.length := by simp [pubInit, mkFieldStores_length]; omega
    have hcpNext' : ChunkPos l h F fr₁.label B (fr₁.pos + 1) (fr₂.label + 6) (1 + args.length) := by
      simpa [pubInit, List.length_reverse, mkFieldStores_length, Nat.add_comm] using hcpNext
    have hb0 : (inlineFuncWith l h F).blocks[fr₂.label]? = some {
        params := params,
        body := (Lir.Stmt.assign baseTmp (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray,
        term := .br .eq .w64 (.v baseTmp) (.imm 0) ⟨fr₂.label + 2, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
      simpa [headOff] using hpre 0 (by decide)
    have hb1 : (inlineFuncWith l h F).blocks[fr₂.label + 1]? = some {
        body := #[.assign (baseTmp + 1) (.load .w64 .zero (cellAddr baseTmp)),
                  .store .w64 (ctxAddr headOff) (.v (baseTmp + 1))],
        term := .jump ⟨fr₂.label + 6, [.v baseTmp]⟩, cold := B.cold } := by simpa [headOff] using hpre 1 (by decide)
    have hb2 : (inlineFuncWith l h F).blocks[fr₂.label + 2]? = some {
        body := #[.assign (baseTmp + 2) (.load .w64 .zero (ctxAddr Rt.bumpOff)),
                  .assign (baseTmp + 3) (.load .w64 .zero (ctxAddr Rt.limitOff))],
        term := .brOvf .addC (baseTmp + 4) (.v (baseTmp + 2)) (.imm bytes) ⟨fr₂.label + 3, []⟩ ⟨fr₂.label + 5, []⟩,
        cold := true } := by simpa [bytes] using hpre 2 (by decide)
    have hb3 : (inlineFuncWith l h F).blocks[fr₂.label + 3]? = some {
        body := #[], term := .br .ule .w64 (.v (baseTmp + 4)) (.v (baseTmp + 3)) ⟨fr₂.label + 4, []⟩ ⟨fr₂.label + 5, []⟩,
        cold := true } := by simpa using hpre 3 (by decide)
    have hb4 : (inlineFuncWith l h F).blocks[fr₂.label + 4]? = some {
        body := #[.store .w64 (ctxAddr Rt.bumpOff) (.v (baseTmp + 4))],
        term := .jump ⟨fr₂.label + 6, [.v (baseTmp + 2)]⟩, cold := true } := by simpa using hpre 4 (by decide)
    have hb5 : (inlineFuncWith l h F).blocks[fr₂.label + 5]? = some {
        body := #[], term := .fail .heap, cold := true } := by simpa using hpre 5 (by decide)
    have hjbBody' : jb.body.toList = [.store .w64 (cellAddr dst) (.imm hdr)] ++ mkFieldStores dst 0 args ++ postJ := by
      simpa [pubInit, List.reverse_reverse, List.append_assoc] using hjbBody
    have hjbPos0 : 0 < jb.body.size := by
      have := congrArg List.length hjbBody'
      simp only [Array.length_toList, List.length_append, List.length_cons] at this; omega
    have hjbStmt0 : jb.body[0] = .store .w64 (cellAddr dst) (.imm hdr) := by
      have : jb.body.toList[0]? = some (.store .w64 (cellAddr dst) (.imm hdr)) := by rw [hjbBody']; simp
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbPos0] at this; exact Option.some.inj this
    have hpos0Lt : fr₂.pos < (Lir.Stmt.assign baseTmp (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray.size := by
      simp [hInPos]
    have hget0 : (Lir.Stmt.assign baseTmp (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray[fr₂.pos] =
        .assign baseTmp (.load .w64 .zero (ctxAddr headOff)) := by
      have : (Lir.Stmt.assign baseTmp (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray[fr₂.pos]? =
          some (.assign baseTmp (.load .w64 .zero (ctxAddr headOff))) := by
        rw [← Array.getElem?_toList, List.toList_toArray, List.reverse_cons, hInPos,
          List.getElem?_append_right (by simp), List.length_reverse]; simp
      rwa [Array.getElem?_eq_getElem hpos0Lt, Option.some.injEq] at this
    have hpos0End : fr₂.pos + 1 = (Lir.Stmt.assign baseTmp (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray.size := by
      simp [hInPos]
    have hpubRun : ∀ (addr : Lir.Word) (mem₁ : X86.Memory) (envP : Lir.Env),
        AgreeBelow (freshBase F) fr₁.env envP →
        ∀ (mem₂ mem' : X86.Memory),
          mem₁.write? .w64 (addr + Lir.dispWord 0) hdr = .ok mem₂ →
          writeFieldsMem mem₂ addr 0 vals = some mem' →
          Sem.Star (Lir.semStep inl)
            { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := envP.insert dst addr, dsts := [] } :: rest₂ } 0
            { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 1 + args.length, env := envP.insert dst addr, dsts := [] } :: rest₂ } := by
      intro addr mem₁ envP hagP mem₂ mem' hwH hwf
      have hargsP : Lir.evalArgs (envP.insert dst addr) args = some vals := by
        rw [evalArgs_insert_not_mem (argsContainVReg_false hnoDst), ← hagP.evalArgs_eq hargsLt, hargs₁]
      have sH : Lir.semStep inl
          { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := envP.insert dst addr, dsts := [] } :: rest₂ } =
          .next { mem := mem₂, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 1, env := envP.insert dst addr, dsts := [] } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hF' hjbGet hjbPos0 hjbStmt0 rfl
          (by simp [cellAddr, Lir.Stmt.exec, addr_cell (envP.insert dst addr) ctx dst addr 0 (by simp), Lir.Arg.eval, hwH])
      have hst := exec_mkFieldStores (p := inl) (F := inlineFuncWith l h F) (B := jb)
        (fn := fr₂.fn) (lbl := fr₂.label + 6) (dst := dst) (addr := addr) (ctx := ctx)
        (rest := rest₂) (env := envP.insert dst addr)
        hF' hjbGet (by simp) (pre := [.store .w64 (cellAddr dst) (.imm hdr)]) (post := postJ)
        (j := 0) (args := args) (vals := vals) (mem := mem₂) hjbBody' hargsP
      rw [hwf] at hst
      exact .free sH (by simpa using hst)
    have hraw := raw_alloc_exec_arr hr (mem := mem) (ctx := ctx) (rest := rest₁) hF hcp.hB hposLt hc hlay hclsOpt hok hlen hstmt hargs₁
    unfold evalAllocReserve at hraw; dsimp only at hraw
    cases hload0 : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord headOff) with
    | none => rw [hload0] at hraw; exact .rawStuckWithin (by omega) hraw
    | some p0 =>
      rw [hload0] at hraw; dsimp only at hraw
      let env0 := fr₂.env.insert baseTmp p0
      have hag0 : AgreeBelow (freshBase F) fr₁.env env0 := hagree.insert_ge hTmpGe p0
      have s0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := env0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hF' hb0 hpos0Lt hget0 rfl (by simp [ctxAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hload0, env0])
      by_cases hp0 : Lir.Cond.holds .eq .w64 p0 0 = true
      · simp only [hp0, ↓reduceIte] at hraw
        have s1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := env0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term (fr := { fr₂ with pos := fr₂.pos + 1, env := env0 }) hF' hb0 hpos0End]
          simp [Lir.Arg.eval, env0, hp0, Lir.takeEdge, Lir.evalArgs, hb2, Lir.bindParams]
        cases hlb : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.bumpOff) with
        | none => rw [hlb] at hraw; exact .rawStuckWithin (by omega) hraw
        | some b0 =>
          rw [hlb] at hraw; dsimp only at hraw
          let env2 := env0.insert (baseTmp + 2) b0
          have hag2 : AgreeBelow (freshBase F) fr₁.env env2 := hag0.insert_ge (by dsimp only [Lir.VReg] at *; omega) b0
          have s2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hF' hb2 (by simp) rfl rfl (by simp [ctxAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hlb, env2])
          cases hll : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.limitOff) with
          | none => rw [hll] at hraw; exact .rawStuckWithin (by omega) hraw
          | some lim =>
            rw [hll] at hraw; dsimp only at hraw
            let env3 := env2.insert (baseTmp + 3) lim
            have hag3 : AgreeBelow (freshBase F) fr₁.env env3 := hag2.insert_ge (by dsimp only [Lir.VReg] at *; omega) lim
            have he3_2 : env3[baseTmp + 2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [env2]
            have s3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hF' hb2 (by simp) rfl rfl (by simp [ctxAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hll, env3])
            cases hovf : Lir.Ovf.eval .addC b0 bytes with
            | mk b1 ovf =>
              rw [hovf] at hraw; dsimp only at hraw
              let env4 := env3.insert (baseTmp + 4) b1
              have hag4 : AgreeBelow (freshBase F) fr₁.env env4 := hag3.insert_ge (by dsimp only [Lir.VReg] at *; omega) b1
              cases ovf with
              | true =>
                simp only [↓reduceIte] at hraw
                have s4 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env4 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_term (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 }) hF' hb2 rfl]
                  simp [Lir.Arg.eval, he3_2, hovf, Lir.takeEdge, Lir.evalArgs, hb5, Lir.bindParams, env4]
                have hf5 : Lir.step inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env4 } :: rest₂ } = .fail .heap :=
                  Lir.step_fail hF' hb5 rfl rfl
                exact .sameOom (c₁ := 2) (c₂ := 0) (by omega) hraw (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.final (by rw [Lir.semStep, hf5]; exact .fail)))))))
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hraw
                have s4 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env4 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_term (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 }) hF' hb2 rfl]
                  simp [Lir.Arg.eval, he3_2, hovf, Lir.takeEdge, Lir.evalArgs, hb3, Lir.bindParams, env4]
                have he4_3 : env4[baseTmp + 3]? = some lim := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [env3]
                have he4_2 : env4[baseTmp + 2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), he3_2]
                by_cases hule : Lir.Cond.holds .ule .w64 b1 lim = true
                · simp only [hule, ↓reduceIte] at hraw
                  have s5 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env4 } :: rest₂ } =
                      .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env4 } :: rest₂ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_term (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env4 }) hF' hb3 rfl]
                    simp [Lir.Arg.eval, env4, he4_3, hule, Lir.takeEdge, Lir.evalArgs, hb4, Lir.bindParams]
                  cases hwb : mem.write? .w64 (ctx + Lir.dispWord Rt.bumpOff) b1 with
                  | error _ => rw [hwb] at hraw; exact .rawStuckWithin (by omega) hraw
                  | ok mem₁ =>
                    rw [hwb] at hraw; dsimp only at hraw
                    cases hwH : mem₁.write? .w64 (b0 + Lir.dispWord 0) hdr with
                    | error _ => rw [hwH] at hraw; exact .rawStuckWithin (by omega) hraw
                    | ok mem₂ =>
                      rw [hwH] at hraw; dsimp only at hraw
                      cases hwf : writeFieldsMem mem₂ b0 0 vals with
                      | none => rw [hwf] at hraw; exact .rawStuckWithin (by omega) hraw
                      | some mem' =>
                        rw [hwf] at hraw
                        obtain ⟨s₁, hs₁, hst₁⟩ := hraw
                        have s6 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env4 } :: rest₂ } =
                            .next { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 1, env := env4 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hb4 (by simp) rfl rfl (by simp [ctxAddr, Lir.Stmt.exec, addr_ctx, Lir.Arg.eval, env4, hwb])
                        have s7 : Lir.semStep inl { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 1, env := env4 } :: rest₂ } =
                            .next { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := env4.insert dst b0, dsts := [] } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_term (fr := { fr₂ with label := fr₂.label + 4, pos := 1, env := env4 }) hF' hb4 rfl]
                          simp [Lir.Arg.eval, he4_2, Lir.takeEdge, Lir.evalArgs, h, hjbGet, hjbParams, Lir.bindParams, hdst₂]
                        have hpub := hpubRun b0 mem₁ env4 hag4 mem₂ mem' hwH hwf
                        exact .sync hs₁ hst₁ s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 hpub))))))) (by simp)
                          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag4.insert_same dst b0) rfl) hrest, fun _ _ h => by cases h; rfl⟩
                · have huleF : Lir.Cond.holds .ule .w64 b1 lim = false := by simpa using hule
                  simp only [huleF, Bool.false_eq_true, ↓reduceIte] at hraw
                  have s5 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env4 } :: rest₂ } =
                      .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env4 } :: rest₂ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_term (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env4 }) hF' hb3 rfl]
                    simp [Lir.Arg.eval, env4, he4_3, huleF, Lir.takeEdge, Lir.evalArgs, hb5, Lir.bindParams]
                  have hf5 : Lir.step inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env4 } :: rest₂ } = .fail .heap :=
                    Lir.step_fail hF' hb5 rfl rfl
                  exact .sameOom (c₁ := 2) (c₂ := 0) (by omega) hraw (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.final (by rw [Lir.semStep, hf5]; exact .fail))))))))
      · have hp0F : Lir.Cond.holds .eq .w64 p0 0 = false := by simpa using hp0
        simp only [hp0F, Bool.false_eq_true, ↓reduceIte] at hraw
        have s1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := env0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := env0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term (fr := { fr₂ with pos := fr₂.pos + 1, env := env0 }) hF' hb0 hpos0End]
          simp [Lir.Arg.eval, env0, hp0F, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams]
        cases hlp1 : Lir.loadWord mem .w64 .zero (p0 + Lir.dispWord 0) with
        | none => rw [hlp1] at hraw; exact .rawStuckWithin (by omega) hraw
        | some p1 =>
          rw [hlp1] at hraw; dsimp only at hraw
          let env1 := env0.insert (baseTmp + 1) p1
          have hag1 : AgreeBelow (freshBase F) fr₁.env env1 := hag0.insert_ge (by dsimp only [Lir.VReg] at *; omega) p1
          have he1_0 : env1[baseTmp]? = some p0 := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [env0]
          cases hwh : mem.write? .w64 (ctx + Lir.dispWord headOff) p1 with
          | error _ => rw [hwh] at hraw; exact .rawStuckWithin (by omega) hraw
          | ok mem₁ =>
            rw [hwh] at hraw; dsimp only at hraw
            cases hwH : mem₁.write? .w64 (p0 + Lir.dispWord 0) hdr with
            | error _ => rw [hwH] at hraw; exact .rawStuckWithin (by omega) hraw
            | ok mem₂ =>
              rw [hwH] at hraw; dsimp only at hraw
              cases hwf : writeFieldsMem mem₂ p0 0 vals with
              | none => rw [hwf] at hraw; exact .rawStuckWithin (by omega) hraw
              | some mem' =>
                rw [hwf] at hraw
                obtain ⟨s₁, hs₁, hst₁⟩ := hraw
                have s2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := env0 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env1 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  exact Lir.step_stmt hF' hb1 (by simp) rfl rfl
                    (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell env0 ctx baseTmp p0 0 (by simp [env0]), hlp1, env1])
                have s3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env1 } :: rest₂ } =
                    .next { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := env1 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [ctxAddr, Lir.Stmt.exec, addr_ctx, Lir.Arg.eval, env1, hwh])
                have s4 : Lir.semStep inl { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := env1 } :: rest₂ } =
                    .next { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := env1.insert dst p0, dsts := [] } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_term (fr := { fr₂ with label := fr₂.label + 1, pos := 2, env := env1 }) hF' hb1 rfl]
                  simp [Lir.Arg.eval, he1_0, Lir.takeEdge, Lir.evalArgs, h, hjbGet, hjbParams, Lir.bindParams, hdst₂]
                have hpub := hpubRun p0 mem₁ env1 hag1 mem₂ mem' hwH hwf
                exact .sync hs₁ hst₁ s0 (.free s1 (.free s2 (.free s3 (.free s4 hpub)))) (by simp)
                  ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag1.insert_same dst p0) rfl) hrest, fun _ _ h => by cases h; rfl⟩

/-- Matched step for an inlined `arrEmpty dst cap` site. -/
private theorem step_arrEmpty_site {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst : Lir.VReg} {cap : Lir.Arg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 0) [cap])
    (hcls : classify l (hints fr₁.fn) B.body[fr₁.pos] = some (.arrEmpty dst cap))
    (hnp : ∀ s2 rest2, B.body.toList.drop (fr₁.pos + 1) = s2 :: rest2 →
      classifyPair l (hints fr₁.fn) B.body[fr₁.pos] s2 = none)
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
  let h := hints fr₁.fn
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
    rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
  have hcapLt : argMax cap 0 < freshBase F := by
    have hargs := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
    cases cap with
    | imm _ => simp [argMax, freshBase]
    | v y => exact Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargs
  cases hcap₁ : cap.eval fr₁.env with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, hcap₁])
  | some vCap =>
    have hcap₂ : cap.eval fr₂.env = some vCap := (hagree.arg_eval hcapLt).symm.trans hcap₁
    obtain ⟨⟨baseTmp, blk, hTmpGe, hblk, hsz, hs0, hs1⟩, hcpNext⟩ := hcp.stmt_arrEmpty hposLt hcls hnp
    have hst0 : blk.body[fr₂.pos] = .assign baseTmp (.arg cap) := by
      rw [Array.getElem?_eq_getElem (by omega)] at hs0; exact Option.some.inj hs0
    have hst1 : blk.body[fr₂.pos + 1] = .assign dst (.arg (.imm 1)) := by
      rw [Array.getElem?_eq_getElem hsz] at hs1; exact Option.some.inj hs1
    let wFr : Lir.Frame := { fn := arrOpWrapperId l 0, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 vCap }
    let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    have sCall : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr :: caller₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, hcap₁]; try rfl)
        (by simp [Lir.enter, hr.wrapEmpty, wrapEmpty, Lir.bindParams, wFr])
    have sRet : Lir.semStep raw { mem, ctx, stack := wFr :: caller₁' :: rest₁ } =
        .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_ret_caller hr.wrapEmpty wrapEmpty_b0 rfl rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl)
    have sInl0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
        .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := fr₂.env.insert baseTmp vCap } :: rest₂ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hF' hblk (by omega) hst0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, hcap₂])
    have sInl1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := fr₂.env.insert baseTmp vCap } :: rest₂ } =
        .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := (fr₂.env.insert baseTmp vCap).insert dst 1 } :: rest₂ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hF' hblk hsz hst1 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
    exact .sync sCall (.single sRet) sInl0 (.single sInl1) (by simp)
      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge hTmpGe vCap).insert_same dst 1) hdst₂) hrest,
        fun _ _ h => by cases h; rfl⟩

/-- Matched step for an inlined `arrSize dst arr` site. -/
private theorem step_arrSize_site {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 2) [.v arr])
    (hcls : classify l (hints fr₁.fn) B.body[fr₁.pos] = some (.arrSize dst arr))
    (hnp : ∀ s2 rest2, B.body.toList.drop (fr₁.pos + 1) = s2 :: rest2 →
      classifyPair l (hints fr₁.fn) B.body[fr₁.pos] s2 = none)
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
  let h := hints fr₁.fn
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
    rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
  have harrLt : (arr : Nat) < freshBase F := by
    have hargs := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
    exact Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargs
  cases harr₁ : fr₁.env[arr]? with
  | none =>
    exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
      hcp.stmt_split hposLt hcls hnp
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
    have hb0 : (inlineFuncWith l h F).blocks[fr₂.label]? = some {
        params := params, body := acc.reverse.toArray,
        term := .br .tnz .w64 (.v arr) (.imm 1) ⟨fr₂.label + 2, [.imm 1]⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
      simpa using hpre 0 (by decide)
    have hb1 : (inlineFuncWith l h F).blocks[fr₂.label + 1]? = some {
        body := #[.assign baseTmp (.load .w64 .zero (cellAddr arr 8)),
                  .assign (baseTmp + 1) (.bin .shl .w64 (.v baseTmp) (.imm 1)),
                  .assign (baseTmp + 2) (.bin .or .w64 (.v (baseTmp + 1)) (.imm 1))],
        term := .jump ⟨fr₂.label + 2, [.v (baseTmp + 2)]⟩, cold := B.cold } := by simpa using hpre 1 (by decide)
    have hinPosEnd : fr₂.pos = acc.reverse.toArray.size := by simp [hInPos]
    let wEnv : Lir.Env := ({} : Lir.Env).insert 0 vArr
    let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 2, label := 0, pos := 0, env := wEnv }
    have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval, harr₁]; try rfl)
        (by simp [Lir.enter, hr.wrapSize, wrapSize, Lir.bindParams, wFr0, wEnv])
    by_cases hodd : Lir.Cond.holds .tnz .w64 vArr 1 = true
    · have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.wrapSize (wrapSize_b0 _) rfl rfl (by simp [Lir.Arg.eval, wFr0, wEnv]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        rw [hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSize_b1 _) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
      have hw1 : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.wrapSize (wrapSize_b1 _) rfl rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl)
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := fr₂.env.insert dst 1 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, harr₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        rw [hodd]; simp only [↓reduceIte]
        rw [Lir.takeEdge_ok (vals := [1]) (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
        simp [decide_eq_false (by dsimp only [Lir.Label]; omega : ¬(fr₂.label + 2 ≤ fr₂.label))]
      exact .sync hs₁ (.free hw0 (.single hw1)) hs₂ (.refl _) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
    · have hoddF : Lir.Cond.holds .tnz .w64 vArr 1 = false := by simpa using hodd
      have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_br hr.wrapSize (wrapSize_b0 _) rfl rfl (by simp [Lir.Arg.eval, wFr0, wEnv]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
        rw [hoddF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSize_b2 _) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
      let sEnv : Lir.Env := ({} : Lir.Env).insert 0 vArr
      let sFr0 : Lir.Frame := { fn := (wrapperFns l).size, label := 0, pos := 0, env := sEnv }
      let wFr2 : Lir.Frame := { fn := arrOpWrapperId l 2, label := 2, pos := 1, env := wEnv, dsts := [1] }
      have hw2c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call hr.wrapSize (wrapSize_b2 _) (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv]; try rfl)
          (by simp [Lir.enter, hr.opsSize, Ops.size, Lir.bindParams, sFr0, sEnv])
      have haddrS : Lir.Addr.eval sEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
        addr_cell sEnv ctx 0 vArr 8 (by simp [sEnv])
      cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
      | none =>
        have hstk : Lir.step raw { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
          step_stmt_none hr.opsSize opsSize_b0 (by simp [sFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, sFr0, haddrS, hsz])
        exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hs₁ (.free hw0 (.charge hw2c (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
      | some sz =>
        let sh : Lir.Word := sz <<< 1
        let ret : Lir.Word := sh ||| 1
        have hs0 : Lir.semStep raw { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv.insert 1 sz } :: wFr2 :: caller₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hr.opsSize opsSize_b0 (by simp [sFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, sFr0, haddrS, hsz])
        have hsR : Lir.semStep raw { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv.insert 1 sz } :: wFr2 :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr2 with env := wEnv.insert 1 sz, dsts := [] } :: caller₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_ret_caller hr.opsSize opsSize_b0 (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [wFr2, Lir.bindParams]; try rfl)
        have hw2a : Lir.semStep raw { mem, ctx, stack := { wFr2 with env := wEnv.insert 1 sz, dsts := [] } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr2 with pos := 2, env := (wEnv.insert 1 sz).insert 2 sh, dsts := [] } :: caller₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
          exact Lir.step_stmt hr.wrapSize (wrapSize_b2 _) (by simp [wFr2]) rfl rfl
            (by simp [wFr2, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, sh, h63])
        have hw2b : Lir.semStep raw { mem, ctx, stack := { wFr2 with pos := 2, env := (wEnv.insert 1 sz).insert 2 sh, dsts := [] } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr2 with pos := 3, env := ((wEnv.insert 1 sz).insert 2 sh).insert 3 ret, dsts := [] } :: caller₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hr.wrapSize (wrapSize_b2 _) (by simp [wFr2]) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, ret])
        have hw2r : Lir.semStep raw { mem, ctx, stack := { wFr2 with pos := 3, env := ((wEnv.insert 1 sz).insert 2 sh).insert 3 ret, dsts := [] } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst ret, dsts := [] } :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_ret_caller hr.wrapSize (wrapSize_b2 _) (by simp [wFr2]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl)
        have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, harr₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [hoddF]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl)]
          simp [decide_eq_false (by dsimp only [Lir.Label]; omega : ¬(fr₂.label + 1 ≤ fr₂.label))]
        let e1 := fr₂.env.insert baseTmp sz
        let e2 := e1.insert (baseTmp + 1) sh
        let e3 := e2.insert (baseTmp + 2) ret
        have haddrArr : Lir.Addr.eval fr₂.env ctx (cellAddr arr 8) = some (vArr + Lir.dispWord 8) :=
          addr_cell fr₂.env ctx arr vArr 8 harr₂
        have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrArr, hsz, e1])
        have hi1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e1, e2, sh, h63])
        have hi1c : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb1 (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e2, e3, ret])
        have hi1j : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e3.insert dst ret } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [step_jump_ok (fr := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 }) (vals := [ret]) (ρ' := e3.insert dst ret) hF' hb1 (by simp) rfl
            (by simp [Lir.evalArgs, Lir.Arg.eval, e3]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
          simp [decide_eq_false (by dsimp only [Lir.Label]; omega : ¬(fr₂.label + 2 ≤ fr₂.label + 1))]
        have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst ret) (e3.insert dst ret) :=
          (((hagree.insert_ge hTmpGe sz).insert_ge (by dsimp only [Lir.VReg] at *; omega) sh).insert_ge (by dsimp only [Lir.VReg] at *; omega) ret).insert_same dst ret
        exact .sync hs₁ (.free hw0 (.charge hw2c (.free hs0 (.free hsR (.free hw2a (.free hw2b (.single hw2r)))))))
          hs₂ (.free hi1a (.free hi1b (.free hi1c (.single hi1j)))) (by simp)
          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩


/-! ### Section 6B: `arrGet`, Fused `arrGet + inc`, `arrSet`, and `arrPush` -/

/-- Helper: `Ops.get k` on an in-bounds array loads the element. -/
private theorem opsGet_inBounds_ok {raw : Lir.Program} {getFn : Lir.FunId} {k : ElemKind}
    {mem : X86.Memory} {ctx vArr iUntag sz vElem : Lir.Word}
    {caller : Lir.Frame} {rest : List Lir.Frame} {rDst : Lir.VReg}
    (hfn : raw.funcs[getFn]? = some (Ops.get k))
    (hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) = some sz)
    (hib : Lir.Cond.holds .ult .w64 iUntag sz = true)
    (helem : Lir.loadWord mem k.width .zero (vArr + iUntag * k.scale.word + 24) = some vElem)
    (hcDsts : caller.dsts = [rDst]) :
    Sem.Star (Lir.semStep raw)
      { mem, ctx, stack := { fn := getFn, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 iUntag } :: caller :: rest }
      0 { mem, ctx, stack := { caller with env := caller.env.insert rDst vElem, dsts := [] } :: rest } := by
  let gEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 iUntag
  let gFr0 : Lir.Frame := { fn := getFn, label := 0, pos := 0, env := gEnv }
  let gEnv1 := gEnv.insert 2 sz
  have haddrG : Lir.Addr.eval gEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
    addr_cell gEnv ctx 0 vArr 8 (by simp only [gEnv, Lir.env_insert_get]; try rfl)
  have hg0s : Lir.semStep raw { mem, ctx, stack := gFr0 :: caller :: rest } =
      .next { mem, ctx, stack := { gFr0 with pos := 1, env := gEnv1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt hfn (opsGet_b0 k) (by simp [gFr0]) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrG, hsz, gFr0, gEnv1])
  have hg0b : Lir.semStep raw { mem, ctx, stack := { gFr0 with pos := 1, env := gEnv1 } :: caller :: rest } =
      .next { mem, ctx, stack := { gFr0 with label := 1, pos := 0, env := gEnv1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (fr := { gFr0 with pos := 1, env := gEnv1 }) hfn (opsGet_b0 k) (by simp) rfl
      (by simp only [Lir.Arg.eval, gEnv1, gEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval, gEnv1]; try rfl)]
    rw [hib]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (opsGet_b1 k) (by simp [Lir.bindParams]; try rfl)]
    simp [gFr0]
  have haddrElem : Lir.Addr.eval gEnv1 ctx (Ops.elemAt k 0 1) = some (vArr + iUntag * k.scale.word + 24) :=
    opsElemAtK_eval k gEnv1 ctx 0 1 vArr iUntag
      (by simp only [gEnv1, gEnv, Lir.env_insert_get]; try rfl) (by simp only [gEnv1, gEnv, Lir.env_insert_get]; try rfl)
  have hg1s : Lir.semStep raw { mem, ctx, stack := { gFr0 with label := 1, pos := 0, env := gEnv1 } :: caller :: rest } =
      .next { mem, ctx, stack := { gFr0 with label := 1, pos := 1, env := gEnv1.insert 3 vElem } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt hfn (opsGet_b1 k) (by simp) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElem, helem])
  have hg1r : Lir.semStep raw { mem, ctx, stack := { gFr0 with label := 1, pos := 1, env := gEnv1.insert 3 vElem } :: caller :: rest } =
      .next { mem, ctx, stack := { caller with env := caller.env.insert rDst vElem, dsts := [] } :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_ret_caller hfn (opsGet_b1 k) (by simp) rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [hcDsts, Lir.bindParams]; try rfl)
  exact .free hg0s (.free hg0b (.free hg1s (.single hg1r)))

private theorem opsGet_inBounds_stuck {raw : Lir.Program} {getFn : Lir.FunId} {k : ElemKind}
    {mem : X86.Memory} {ctx vArr iUntag sz : Lir.Word}
    {caller : Lir.Frame} {rest : List Lir.Frame}
    (hfn : raw.funcs[getFn]? = some (Ops.get k))
    (hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) = some sz)
    (hib : Lir.Cond.holds .ult .w64 iUntag sz = true)
    (helem : Lir.loadWord mem k.width .zero (vArr + iUntag * k.scale.word + 24) = none) :
    Sem.Reaches (Lir.semStep raw)
      { mem, ctx, stack := { fn := getFn, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 iUntag } :: caller :: rest }
      0 .stuck := by
  let gEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 iUntag
  let gFr0 : Lir.Frame := { fn := getFn, label := 0, pos := 0, env := gEnv }
  let gEnv1 := gEnv.insert 2 sz
  have haddrG : Lir.Addr.eval gEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
    addr_cell gEnv ctx 0 vArr 8 (by simp only [gEnv, Lir.env_insert_get]; try rfl)
  have hg0s : Lir.semStep raw { mem, ctx, stack := gFr0 :: caller :: rest } =
      .next { mem, ctx, stack := { gFr0 with pos := 1, env := gEnv1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt hfn (opsGet_b0 k) (by simp [gFr0]) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrG, hsz, gFr0, gEnv1])
  have hg0b : Lir.semStep raw { mem, ctx, stack := { gFr0 with pos := 1, env := gEnv1 } :: caller :: rest } =
      .next { mem, ctx, stack := { gFr0 with label := 1, pos := 0, env := gEnv1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (fr := { gFr0 with pos := 1, env := gEnv1 }) hfn (opsGet_b0 k) (by simp) rfl
      (by simp only [Lir.Arg.eval, gEnv1, gEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval, gEnv1]; try rfl)]
    rw [hib]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (opsGet_b1 k) (by simp [Lir.bindParams]; try rfl)]
    simp [gFr0]
  have haddrElem : Lir.Addr.eval gEnv1 ctx (Ops.elemAt k 0 1) = some (vArr + iUntag * k.scale.word + 24) :=
    opsElemAtK_eval k gEnv1 ctx 0 1 vArr iUntag
      (by simp only [gEnv1, gEnv, Lir.env_insert_get]; try rfl) (by simp only [gEnv1, gEnv, Lir.env_insert_get]; try rfl)
  have hstk : Lir.step raw { mem, ctx, stack := { gFr0 with label := 1, pos := 0, env := gEnv1 } :: caller :: rest } = .stuck :=
    step_stmt_none hfn (opsGet_b1 k) (by simp) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElem, helem])
  exact .free hg0s (.free hg0b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))

/-- Reusable helper: finish `wrapGetAdaptive` from block 3 (after loading `vTag`) when `vTag = k.tagWord`. -/
private theorem raw_wrapGet_kind {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {mem : X86.Memory} {ctx vArr vIdx sz vTag : Lir.Word}
    {fr₁ : Lir.Frame} {rest₁ : List Lir.Frame} {dst : Lir.VReg}
    (k : ArrKind)
    (hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) = some sz)
    (hib : Lir.Cond.holds .ult .w64 (vIdx >>> 1) sz = true)
    (htag : vTag = k.tagWord) :
    let iUntag : Lir.Word := vIdx >>> 1
    let wEnv4 : Lir.Env := (((({} : Lir.Env).insert 0 vArr).insert 1 vIdx).insert 2 iUntag).insert 3 sz |>.insert 4 vTag
    let wFr3 : Lir.Frame := { fn := arrOpWrapperId l 3, label := 3, pos := 1, env := wEnv4 }
    let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    match Lir.loadWord mem k.width .zero (vArr + iUntag * k.toElemKind.scale.word + 24) with
    | none =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := wFr3 :: c₁' :: rest₁ } 1 .stuck
    | some vElem =>
      let vRet : Lir.Word := match k with
        | .u8 | .u32 => (vElem <<< 1) ||| 1
        | .boxed => vElem
      Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr3 :: c₁' :: rest₁ } 1
        { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vRet, dsts := [] } :: rest₁ } := by
  dsimp only
  let iUntag : Lir.Word := vIdx >>> 1
  let wEnv4 : Lir.Env := (((({} : Lir.Env).insert 0 vArr).insert 1 vIdx).insert 2 iUntag).insert 3 sz |>.insert 4 vTag
  let wFr3 : Lir.Frame := { fn := arrOpWrapperId l 3, label := 3, pos := 1, env := wEnv4 }
  let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
  have hw4_0 : wEnv4[0]? = some vArr := by simp only [wEnv4, Lir.env_insert_get]; rfl
  have hw4_2 : wEnv4[2]? = some iUntag := by simp only [wEnv4, Lir.env_insert_get]; rfl
  have hw4_4 : wEnv4[4]? = some vTag := by simp [wEnv4]
  cases k with
  | u8 =>
    have hu8 : Lir.Cond.holds .eq .w64 vTag tagU8Word = true := by
      simp [Lir.Cond.holds, X86.Encode.truncate64, htag, ArrKind.tagWord]
    have hw3b : Lir.semStep raw { mem, ctx, stack := wFr3 :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := { wFr3 with label := 4, pos := 0 } :: c₁' :: rest₁ } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b3 (adaptiveFns l)) (by simp [wFr3]) rfl
        (by simp [Lir.Arg.eval, wFr3, hw4_4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
      rw [hu8]; simp only [↓reduceIte]
      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b4 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]
      simp [wFr3]
    let gFr0 : Lir.Frame := { fn := (adaptiveFns l).u8.get, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 iUntag }
    let wFr4 : Lir.Frame := { wFr3 with label := 4, pos := 1, dsts := [5] }
    have hw4c : Lir.semStep raw { mem, ctx, stack := { wFr3 with label := 4, pos := 0 } :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := gFr0 :: wFr4 :: c₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hr.wrapGet (wrapGetAdaptive_b4 (adaptiveFns l)) (by simp) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, wFr3, hw4_0, hw4_2]; try rfl)
        (by simp [Lir.enter, adaptiveFns, hr.opsGetU8, Ops.get, Lir.bindParams, gFr0])
    dsimp only [ArrKind.width, ArrKind.toElemKind]
    cases helem : Lir.loadWord mem .w8 .zero (vArr + iUntag * (ElemKind.packed .w8).scale.word + 24) with
    | none =>
      exact .free hw3b (.charge hw4c (opsGet_inBounds_stuck hr.opsGetU8 hsz hib helem))
    | some vElem =>
      have hget := opsGet_inBounds_ok (ctx := ctx) (rest := c₁' :: rest₁) (caller := wFr4) (rDst := 5) hr.opsGetU8 hsz hib helem rfl
      let wEnv5 := wEnv4.insert 5 vElem
      let sh : Lir.Word := vElem <<< 1
      let ret : Lir.Word := sh ||| 1
      let wEnv6 := wEnv5.insert 6 sh
      let wEnv7 := wEnv6.insert 7 ret
      have hw4a : Lir.semStep raw { mem, ctx, stack := { wFr4 with env := wEnv5, dsts := [] } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { wFr4 with pos := 2, env := wEnv6, dsts := [] } :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
        exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b4 (adaptiveFns l)) (by simp [wFr4]) rfl rfl
          (by simp [wFr4, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, wEnv5, wEnv6, sh, h63])
      have hw4b : Lir.semStep raw { mem, ctx, stack := { wFr4 with pos := 2, env := wEnv6, dsts := [] } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { wFr4 with pos := 3, env := wEnv7, dsts := [] } :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b4 (adaptiveFns l)) (by simp [wFr4]) rfl rfl
          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, wEnv6, wEnv7, ret])
      have hw4r : Lir.semStep raw { mem, ctx, stack := { wFr4 with pos := 3, env := wEnv7, dsts := [] } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst ret, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.wrapGet (wrapGetAdaptive_b4 (adaptiveFns l)) (by simp [wFr4]) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, wEnv7]; try rfl) (by simp [c₁', Lir.bindParams]; try rfl)
      exact .free hw3b (.charge hw4c (hget.trans (.free hw4a (.free hw4b (.single hw4r)))))
  | u32 =>
    have hu8F : Lir.Cond.holds .eq .w64 vTag tagU8Word = false := by
      simp [Lir.Cond.holds, X86.Encode.truncate64, htag, ArrKind.tagWord, tag_u8_ne_u32.symm]
    have hu32 : Lir.Cond.holds .eq .w64 vTag tagU32Word = true := by
      simp [Lir.Cond.holds, X86.Encode.truncate64, htag, ArrKind.tagWord]
    have hw3b : Lir.semStep raw { mem, ctx, stack := wFr3 :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := { wFr3 with label := 5, pos := 0 } :: c₁' :: rest₁ } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b3 (adaptiveFns l)) (by simp [wFr3]) rfl
        (by simp [Lir.Arg.eval, wFr3, hw4_4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
      rw [hu8F]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b5 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]
      simp [wFr3]
    have hw5b : Lir.semStep raw { mem, ctx, stack := { wFr3 with label := 5, pos := 0 } :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := { wFr3 with label := 6, pos := 0 } :: c₁' :: rest₁ } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b5 (adaptiveFns l)) rfl rfl
        (by simp [Lir.Arg.eval, wFr3, hw4_4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
      rw [hu32]; simp only [↓reduceIte]
      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b6 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]
      simp [wFr3]
    let gFr0 : Lir.Frame := { fn := (adaptiveFns l).u32.get, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 iUntag }
    let wFr6 : Lir.Frame := { wFr3 with label := 6, pos := 1, dsts := [8] }
    have hw6c : Lir.semStep raw { mem, ctx, stack := { wFr3 with label := 6, pos := 0 } :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := gFr0 :: wFr6 :: c₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hr.wrapGet (wrapGetAdaptive_b6 (adaptiveFns l)) (by simp) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, wFr3, hw4_0, hw4_2]; try rfl)
        (by simp [Lir.enter, adaptiveFns, hr.opsGetU32, Ops.get, Lir.bindParams, gFr0])
    dsimp only [ArrKind.width, ArrKind.toElemKind]
    cases helem : Lir.loadWord mem .w32 .zero (vArr + iUntag * (ElemKind.packed .w32).scale.word + 24) with
    | none =>
      exact .free hw3b (.free hw5b (.charge hw6c (opsGet_inBounds_stuck hr.opsGetU32 hsz hib helem)))
    | some vElem =>
      have hget := opsGet_inBounds_ok (ctx := ctx) (rest := c₁' :: rest₁) (caller := wFr6) (rDst := 8) hr.opsGetU32 hsz hib helem rfl
      let wEnv8 := wEnv4.insert 8 vElem
      let sh : Lir.Word := vElem <<< 1
      let ret : Lir.Word := sh ||| 1
      let wEnv9 := wEnv8.insert 9 sh
      let wEnv10 := wEnv9.insert 10 ret
      have hw6a : Lir.semStep raw { mem, ctx, stack := { wFr6 with env := wEnv8, dsts := [] } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { wFr6 with pos := 2, env := wEnv9, dsts := [] } :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
        exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b6 (adaptiveFns l)) (by simp [wFr6]) rfl rfl
          (by simp [wFr6, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, wEnv8, wEnv9, sh, h63])
      have hw6b : Lir.semStep raw { mem, ctx, stack := { wFr6 with pos := 2, env := wEnv9, dsts := [] } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { wFr6 with pos := 3, env := wEnv10, dsts := [] } :: c₁' :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b6 (adaptiveFns l)) (by simp [wFr6]) rfl rfl
          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, wEnv9, wEnv10, ret])
      have hw6r : Lir.semStep raw { mem, ctx, stack := { wFr6 with pos := 3, env := wEnv10, dsts := [] } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst ret, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.wrapGet (wrapGetAdaptive_b6 (adaptiveFns l)) (by simp [wFr6]) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, wEnv10]; try rfl) (by simp [c₁', Lir.bindParams]; try rfl)
      exact .free hw3b (.free hw5b (.charge hw6c (hget.trans (.free hw6a (.free hw6b (.single hw6r))))))
  | boxed =>
    have hu8F : Lir.Cond.holds .eq .w64 vTag tagU8Word = false := by
      simp [Lir.Cond.holds, X86.Encode.truncate64, htag, ArrKind.tagWord, tag_boxed_ne_u8]
    have hu32F : Lir.Cond.holds .eq .w64 vTag tagU32Word = false := by
      simp [Lir.Cond.holds, X86.Encode.truncate64, htag, ArrKind.tagWord, tag_boxed_ne_u32]
    have hw3b : Lir.semStep raw { mem, ctx, stack := wFr3 :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := { wFr3 with label := 5, pos := 0 } :: c₁' :: rest₁ } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b3 (adaptiveFns l)) (by simp [wFr3]) rfl
        (by simp [Lir.Arg.eval, wFr3, hw4_4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
      rw [hu8F]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b5 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]
      simp [wFr3]
    have hw5b : Lir.semStep raw { mem, ctx, stack := { wFr3 with label := 5, pos := 0 } :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := { wFr3 with label := 7, pos := 0 } :: c₁' :: rest₁ } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b5 (adaptiveFns l)) rfl rfl
        (by simp [Lir.Arg.eval, wFr3, hw4_4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
      rw [hu32F]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b7 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]
      simp [wFr3]
    let gFr0 : Lir.Frame := { fn := (adaptiveFns l).boxed.get, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 iUntag }
    let wFr7 : Lir.Frame := { wFr3 with label := 7, pos := 1, dsts := [11] }
    have hw7c : Lir.semStep raw { mem, ctx, stack := { wFr3 with label := 7, pos := 0 } :: c₁' :: rest₁ } =
        .next { mem, ctx, stack := gFr0 :: wFr7 :: c₁' :: rest₁ } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call hr.wrapGet (wrapGetAdaptive_b7 (adaptiveFns l)) (by simp) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, wFr3, hw4_0, hw4_2]; try rfl)
        (by simp [Lir.enter, adaptiveFns, hr.opsGet, Ops.get, Lir.bindParams, gFr0])
    dsimp only [ArrKind.width, ArrKind.toElemKind]
    cases helem : Lir.loadWord mem .w64 .zero (vArr + iUntag * ElemKind.boxed.scale.word + 24) with
    | none =>
      exact .free hw3b (.free hw5b (.charge hw7c (opsGet_inBounds_stuck hr.opsGet hsz hib helem)))
    | some vElem =>
      have hget := opsGet_inBounds_ok (ctx := ctx) (rest := c₁' :: rest₁) (caller := wFr7) (rDst := 11) hr.opsGet hsz hib helem rfl
      have hw7r : Lir.semStep raw { mem, ctx, stack := { wFr7 with env := wEnv4.insert 11 vElem, dsts := [] } :: c₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vElem, dsts := [] } :: rest₁ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hr.wrapGet (wrapGetAdaptive_b7 (adaptiveFns l)) (by simp [wFr7]) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [c₁', Lir.bindParams]; try rfl)
      exact .free hw3b (.free hw5b (.charge hw7c (hget.trans (.single hw7r))))

set_option maxHeartbeats 800000 in
/-- Matched step for an inlined adaptive `arrGet dst arr idx` site with arbitrary ordered dispatch list. -/
private theorem step_arrGet_site {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {idx : Lir.Arg}
    {k0 : ArrKind} {ks : List ArrKind}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 3) [.v arr, idx])
    (hcls : classify l (hints fr₁.fn) B.body[fr₁.pos] = some (.arrGet dst arr idx k0 ks))
    (hnp : ∀ s2 rest2, B.body.toList.drop (fr₁.pos + 1) = s2 :: rest2 →
      classifyPair l (hints fr₁.fn) B.body[fr₁.pos] s2 = none)
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
  let h := hints fr₁.fn
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
    rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
  have harrLt : (arr : Nat) < freshBase F := Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargsLt
  have hidxLt : argMax idx 0 < freshBase F := by
    cases idx with
    | imm _ => simp [argMax, freshBase]
    | v y => exact Nat.lt_of_le_of_lt (mem_le_argsMax (List.mem_cons_of_mem _ List.mem_cons_self)) hargsLt
  cases harr₁ : fr₁.env[arr]? with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    cases hidx₁ : idx.eval fr₁.env with
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval_v, harr₁, hidx₁])
    | some vIdx =>
      have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
      have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
      obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
        hcp.stmt_split hposLt hcls hnp
      simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
      let t0 := baseTmp; let t1 := baseTmp + 1; let tTag := baseTmp + 2; let tRes := baseTmp + 3
      let dispLen := 2 + 2 * ks.length
      let slowLbl := fr₂.label + 2 + dispLen
      let trapLbl := slowLbl + 1
      let joinLbl := trapLbl + 1
      let disp := mkGetDispatch arr t0 tTag B.cold joinLbl #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))]
        (fr₂.label + 2) (baseTmp + 4) (k0 :: ks)
      have hdispLen : disp.length = dispLen := by
        simp [disp, dispLen, mkGetDispatch_length]; omega
      have hjoinEq : joinLbl = fr₂.label + (6 + 2 * ks.length) := by
        dsimp only [joinLbl, trapLbl, slowLbl, dispLen, Lir.Label]; omega
      have hjbGet' : (inlineFuncWith l h F).blocks[joinLbl]? = some jb := by rwa [hjoinEq]
      have hcpNext' : ChunkPos l h F fr₁.label B (fr₁.pos + 1) joinLbl 0 := by rwa [hjoinEq]
      have hpreAt : ∀ k, k < 6 + 2 * ks.length →
          (inlineFuncWith l h F).blocks[fr₂.label + k]? =
            (([({ params, body := (Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray,
                  term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } : Lir.Block),
                { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))],
                  term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨fr₂.label + 2, []⟩, cold := B.cold }] ++ disp ++
              [{ body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 3) [.v arr, idx]],
                 term := .jump ⟨joinLbl, [.v tRes]⟩, cold := true },
               { body := #[], term := .trap, cold := true }]) : List Lir.Block)[k]? := by
        intro k hk; simpa [t0, t1, tTag, tRes, dispLen, slowLbl, trapLbl, joinLbl, disp] using hpre k hk
      have hb0 : (inlineFuncWith l h F).blocks[fr₂.label]? = some
          { params, body := (Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray,
            term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
        simpa using hpreAt 0 (by omega)
      have hb1 : (inlineFuncWith l h F).blocks[fr₂.label + 1]? = some
          { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))],
            term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨fr₂.label + 2, []⟩, cold := B.cold } := by
        simpa using hpreAt 1 (by omega)
      have hbSlow : (inlineFuncWith l h F).blocks[slowLbl]? = some
          { body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 3) [.v arr, idx]],
            term := .jump ⟨joinLbl, [.v tRes]⟩, cold := true } := by
        have h1 := hpreAt (2 + dispLen) (by dsimp only [dispLen]; omega)
        rw [show fr₂.label + (2 + dispLen) = slowLbl by dsimp only [slowLbl, dispLen, Lir.Label]; omega] at h1
        rw [List.getElem?_append_right (by simp [hdispLen]; omega)] at h1
        simpa [hdispLen, show 2 + dispLen - (dispLen + 1 + 1) = 0 by omega] using h1
      have hbTrap : (inlineFuncWith l h F).blocks[trapLbl]? = some { body := #[], term := .trap, cold := true } := by
        have h1 := hpreAt (2 + dispLen + 1) (by dsimp only [dispLen]; omega)
        rw [show fr₂.label + (2 + dispLen + 1) = trapLbl by dsimp only [trapLbl, slowLbl, dispLen, Lir.Label]; omega] at h1
        rw [List.getElem?_append_right (by simp [hdispLen]; omega)] at h1
        simpa [hdispLen, show 2 + dispLen + 1 - (dispLen + 1 + 1) = 1 by omega] using h1
      have hdispBlk : ∀ j, j < disp.length → (inlineFuncWith l h F).blocks[fr₂.label + 2 + j]? = disp[j]? := by
        intro j hj
        have h1 := hpreAt (2 + j) (by dsimp only [dispLen] at hdispLen; omega)
        rw [show fr₂.label + (2 + j) = fr₂.label + 2 + j by dsimp only [Lir.Label]; omega] at h1
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)] at h1
        simpa using h1
      let iUntag : Lir.Word := vIdx >>> 1
      let e0 := fr₂.env.insert t0 iUntag
      have hag0 : AgreeBelow (freshBase F) fr₁.env e0 := hagree.insert_ge hTmpGe iUntag
      have harrE0 : e0[arr]? = some vArr := by rw [← hag0 arr harrLt]; exact harr₁
      have hb0S0 : (Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray[fr₂.pos]'(by simp [hInPos]) =
          .assign t0 (.bin .shr .w64 idx (.imm 1)) := by
        simp [hInPos, List.reverse_cons, List.getElem_append_right]
      have hinl0a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
        exact Lir.step_stmt hF' hb0 (by simp [hInPos]) hb0S0 rfl
          (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hidx₂]; simp [Lir.Arg.eval, Lir.BinOp.eval, X86.Encode.truncate64, e0, iUntag, h63])
      let wEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vIdx
      let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 3, label := 0, pos := 0, env := wEnv }
      let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
      have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
          .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call (vs := [vArr, vIdx]) hF hcp.hB hposLt hstmt
          (by simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil]; rw [hidx₁]; simp [Lir.Arg.eval, harr₁])
          (by simp [Lir.enter, hr.wrapGet, wrapGetAdaptive, Lir.bindParams, wFr0, wEnv]; try rfl)
      by_cases hodd : (vArr &&& 1) ≠ 0
      · have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b0 (adaptiveFns l)) rfl rfl
            (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b1 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
        have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := trapLbl, pos := 0, env := e0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 (by simp [hInPos]) rfl
            (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl)]
          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(trapLbl ≤ fr₂.label))]
        exact .sameTrap (c₁ := 1) (by omega)
          (.charge hraw1 (.free hw0 (.final (by rw [Lir.semStep, Lir.step_trap hr.wrapGet (wrapGetAdaptive_b1 (adaptiveFns l)) rfl rfl]; exact .trap))))
          (.free hinl0a (.free hinl0b (.final (by rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := trapLbl, pos := 0, env := e0 }) hF' hbTrap rfl rfl]; exact .trap))))
      · have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b0 (adaptiveFns l)) rfl rfl
            (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
        let wEnv2 := wEnv.insert 2 iUntag
        have hwShr : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
          exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, wFr0, wEnv, wEnv2, iUntag, h63])
        have haddrW2 : Lir.Addr.eval wEnv2 ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
          addr_cell wEnv2 ctx 0 vArr 8 (by simp only [wEnv2, wEnv, Lir.env_insert_get]; try rfl)
        cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
        | none =>
          have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } = .stuck :=
            step_stmt_none hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW2, hsz])
          exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hraw1 (.free hw0 (.free hwShr (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
        | some sz =>
          let wEnv3 := wEnv2.insert 3 sz
          have hwSz : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv3 } :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW2, hsz, wEnv3])
          let e1 := e0.insert t1 sz
          have hag1 : AgreeBelow (freshBase F) fr₁.env e1 := hag0.insert_ge (by dsimp only [Lir.VReg] at *; omega) sz
          have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
          have ht0E1 : e1[t0]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
          have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 (by simp [hInPos]) rfl
              (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl)]
            simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 1 ≤ fr₂.label))]
          have haddrE0 : Lir.Addr.eval e0 ctx (cellAddr arr 8) = some (vArr + Lir.dispWord 8) :=
            addr_cell e0 ctx arr vArr 8 harrE0
          have hinl1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrE0, hsz, e1])
          by_cases hib : Lir.Cond.holds .ult .w64 iUntag sz = true
          · have hugeF : Lir.Cond.holds .uge .w64 iUntag sz = false := by rw [cond_uge_iff_not_ult, hib]; rfl
            have hw2b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv3 } :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv3 } :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl
                (by simp only [Lir.Arg.eval, wEnv3, wEnv2, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval, wEnv3]; try rfl)]
              rw [hib]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b3 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
            have haddrW3 : Lir.Addr.eval wEnv3 ctx (cellAddr 0 2) = some (vArr + Lir.dispWord 2) :=
              addr_cell wEnv3 ctx 0 vArr 2 (by simp only [wEnv3, wEnv2, wEnv, Lir.env_insert_get]; try rfl)
            cases htag : Lir.loadWord mem .w16 .zero (vArr + Lir.dispWord 2) with
            | none =>
              have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv3 } :: c₁' :: rest₁ } = .stuck :=
                step_stmt_none hr.wrapGet (wrapGetAdaptive_b3 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW3, htag])
              exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hraw1 (.free hw0 (.free hwShr (.free hwSz (.free hw2b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))
            | some vTag =>
              let wEnv4 := wEnv3.insert 4 vTag
              have hw3a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv3 } :: c₁' :: rest₁ } =
                  .next { mem, ctx, stack := { wFr0 with label := 3, pos := 1, env := wEnv4 } :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b3 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW3, htag, wEnv4])
              have hrawTo3 : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 0
                  { mem, ctx, stack := { wFr0 with label := 3, pos := 1, env := wEnv4 } :: c₁' :: rest₁ } :=
                .free hw0 (.free hwShr (.free hwSz (.free hw2b (.single hw3a))))
              have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl
                  (by simp [Lir.Arg.eval, ht0E1]; try rfl) (by simp [Lir.Arg.eval, e1]; try rfl)]
                rw [hugeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                have h2 := hdispBlk 0 (by rw [hdispLen]; dsimp only [dispLen]; omega)
                simp only [disp, mkGetDispatch, mkGetKindBlocks, List.cons_append, List.getElem?_cons_zero] at h2
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) h2 (by simp [Lir.bindParams]; try rfl)]
                simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 2 ≤ fr₂.label + 1))]
              have hblk2 : (inlineFuncWith l h F).blocks[fr₂.label + 2]? = some
                  { body := #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))],
                    term := .br .ne .w64 (.v tTag) (.imm k0.tagWord) ⟨fr₂.label + 2 + 2, []⟩ ⟨fr₂.label + 2 + 1, []⟩,
                    cold := B.cold } := by
                have h2 := hdispBlk 0 (by rw [hdispLen]; dsimp only [dispLen]; omega)
                simpa [disp, mkGetDispatch, mkGetKindBlocks] using h2
              let e2 := e1.insert tTag vTag
              have hag2 : AgreeBelow (freshBase F) fr₁.env e2 := hag1.insert_ge (by dsimp only [Lir.VReg] at *; omega) vTag
              have ht0E2 : e2[t0]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E1
              have haddrE1 : Lir.Addr.eval e1 ctx (cellAddr arr 2) = some (vArr + Lir.dispWord 2) :=
                addr_cell e1 ctx arr vArr 2 harrE1
              have hinl2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hblk2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrE1, htag, e2])
              have hto2 : Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } 0
                  { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } :=
                .free hinl0b (.free hinl1a (.free hinl1b (.single hinl2a)))
              -- Inductive dispatch walk over `kList : List ArrKind`
              have hdispRun : ∀ (kList : List ArrKind) (pre : Array Lir.Stmt) (cur tmp : Nat) (env : Lir.Env),
                  (kList = [] → pre = #[]) →
                  cur + 2 * kList.length = slowLbl →
                  freshBase F ≤ tmp →
                  (∀ j, j < 2 * kList.length →
                    (inlineFuncWith l h F).blocks[cur + j]? = (mkGetDispatch arr t0 tTag B.cold joinLbl pre cur tmp kList)[j]?) →
                  AgreeBelow (freshBase F) fr₁.env env →
                  env[t0]? = some iUntag →
                  env[tTag]? = some vTag →
                  Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } 0
                    { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } →
                  MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
                intro kList
                induction kList with
                | nil =>
                  intro pre cur tmp env hpreNil hcur _ _ hagE _ _ hto
                  have hcurEq : cur = slowLbl := by omega
                  have hpreEq : pre = #[] := hpreNil rfl
                  subst hcurEq; subst hpreEq
                  have harrS : env[arr]? = some vArr := by rw [← hagE arr harrLt]; exact harr₁
                  have hidxS : idx.eval env = some vIdx := (hagE.arg_eval hidxLt).symm.trans hidx₁
                  have hinlCall : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env } :: rest₂ } =
                      .next { mem, ctx, stack := wFr0 :: { fr₂ with label := slowLbl, pos := 1, env, dsts := [tRes] } :: rest₂ } true := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_call (vs := [vArr, vIdx]) (fr := { fr₂ with label := slowLbl, pos := 0, env }) hF' hbSlow (by simp) rfl
                      (by simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil]; rw [hidxS]; simp [Lir.Arg.eval, harrS])
                      (by dsimp only [inl]; simp [Lir.enter, inlineProgramWith_wrapGet l hints raw hr, wrapGetAdaptive, Lir.bindParams, wFr0, wEnv]; try rfl)
                  exact .sync hraw1 (.refl _) hinl0a (hto.trans (.single hinlCall)) (by simp)
                    ⟨rfl, rfl, .cons (.runtime (by dsimp only [wFr0, arrOpWrapperId, arrBase, Layout.init, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
                      (.consColdRedirect hlt hfn hF rfl rfl (by dsimp only [tRes, Lir.VReg] at *; omega) ⟨rfl, rfl⟩ (by dsimp only [joinLbl, trapLbl, slowLbl, Lir.Label]; omega) hbSlow rfl rfl ⟨jb, hjbGet', hjbParams⟩ hcpNext' hagE hrest),
                      fun _ _ h => by cases h; rfl⟩
                | cons k rest ih =>
                  intro pre cur tmp env _ hcur htmpGe hblks hagE ht0E htTagE hto
                  have hCheck : (inlineFuncWith l h F).blocks[cur]? = some
                      { body := pre, term := .br .ne .w64 (.v tTag) (.imm k.tagWord) ⟨cur + 2, []⟩ ⟨cur + 1, []⟩, cold := B.cold } := by
                    have h0 := hblks 0 (by simp)
                    simpa [mkGetDispatch, mkGetKindBlocks] using h0
                  have hNextBlk : ∃ nb, (inlineFuncWith l h F).blocks[cur + 2]? = some nb ∧ nb.params = [] := by
                    cases rest with
                    | nil =>
                      have : cur + 2 = slowLbl := by simp at hcur; omega
                      rw [this]; exact ⟨_, hbSlow, rfl⟩
                    | cons k2 rest2 =>
                      have h2 := hblks 2 (by simp)
                      simp only [mkGetDispatch, mkGetKindBlocks, List.cons_append, List.nil_append,
                        List.getElem?_cons_succ, List.getElem?_cons_zero] at h2
                      exact ⟨_, h2, rfl⟩
                  have harrE : env[arr]? = some vArr := by rw [← hagE arr harrLt]; exact harr₁
                  by_cases hmatch : vTag = k.tagWord
                  · have hneF : Lir.Cond.holds .ne .w64 vTag k.tagWord = false := by
                      simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch]
                    have hrawK := raw_wrapGet_kind hr (mem := mem) (ctx := ctx) (vArr := vArr) (vIdx := vIdx)
                      (fr₁ := fr₁) (rest₁ := rest₁) (dst := dst) k hsz hib hmatch
                    have h1 := hblks 1 (by simp; omega)
                    cases k with
                    | u8 =>
                      dsimp only [ArrKind.width, ArrKind.toElemKind] at hrawK
                      have hFast : (inlineFuncWith l h F).blocks[cur + 1]? = some
                          { body := #[.assign tmp (.load .w8 .zero (elemAddrK (.packed .w8) arr t0)),
                                      .assign (tmp + 1) (.bin .shl .w64 (.v tmp) (.imm 1)),
                                      .assign (tmp + 2) (.bin .or .w64 (.v (tmp + 1)) (.imm 1))],
                            term := .jump ⟨joinLbl, [.v (tmp + 2)]⟩, cold := B.cold } := by
                        simpa [mkGetDispatch, mkGetKindBlocks] using h1
                      cases helem : Lir.loadWord mem .w8 .zero (vArr + iUntag * (ElemKind.packed .w8).scale.word + 24) with
                      | none =>
                        rw [helem] at hrawK
                        exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawTo3 hrawK))
                      | some vElem =>
                        rw [helem] at hrawK
                        have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hFast (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                        let sh : Lir.Word := vElem <<< 1
                        let ret : Lir.Word := sh ||| 1
                        let e3 := env.insert tmp vElem
                        let e4 := e3.insert (tmp + 1) sh
                        let e5 := e4.insert (tmp + 2) ret
                        have haddrElem := elemAddrK_eval (.packed .w8) env ctx arr t0 vArr iUntag harrE ht0E
                        have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElem, helem, e3])
                        have hs2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e4 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e3, e4, sh, h63])
                        have hs3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e4 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e5 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e4, e5, ret])
                        have hsj : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e5 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e5.insert dst ret } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [step_jump_ok (fr := { fr₂ with label := cur + 1, pos := 3, env := e5 }) (vals := [ret]) (ρ' := e5.insert dst ret) hF' hFast (by simp) rfl
                            (by simp [Lir.evalArgs, Lir.Arg.eval, e5]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(joinLbl ≤ cur + 1))]
                        have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst ret) (e5.insert dst ret) :=
                          (((hagE.insert_ge htmpGe vElem).insert_ge (by dsimp only [Lir.VReg] at *; omega) sh).insert_ge (by dsimp only [Lir.VReg] at *; omega) ret).insert_same dst ret
                        exact .sync hraw1 (hrawTo3.trans hrawK) hinl0a (hto.trans (.free hbr (.free hs1 (.free hs2 (.free hs3 (.single hsj)))))) (by simp)
                          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                    | u32 =>
                      dsimp only [ArrKind.width, ArrKind.toElemKind] at hrawK
                      have hFast : (inlineFuncWith l h F).blocks[cur + 1]? = some
                          { body := #[.assign tmp (.load .w32 .zero (elemAddrK (.packed .w32) arr t0)),
                                      .assign (tmp + 1) (.bin .shl .w64 (.v tmp) (.imm 1)),
                                      .assign (tmp + 2) (.bin .or .w64 (.v (tmp + 1)) (.imm 1))],
                            term := .jump ⟨joinLbl, [.v (tmp + 2)]⟩, cold := B.cold } := by
                        simpa [mkGetDispatch, mkGetKindBlocks] using h1
                      cases helem : Lir.loadWord mem .w32 .zero (vArr + iUntag * (ElemKind.packed .w32).scale.word + 24) with
                      | none =>
                        rw [helem] at hrawK
                        exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawTo3 hrawK))
                      | some vElem =>
                        rw [helem] at hrawK
                        have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hFast (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                        let sh : Lir.Word := vElem <<< 1
                        let ret : Lir.Word := sh ||| 1
                        let e3 := env.insert tmp vElem
                        let e4 := e3.insert (tmp + 1) sh
                        let e5 := e4.insert (tmp + 2) ret
                        have haddrElem := elemAddrK_eval (.packed .w32) env ctx arr t0 vArr iUntag harrE ht0E
                        have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElem, helem, e3])
                        have hs2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e4 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e3, e4, sh, h63])
                        have hs3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e4 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e5 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e4, e5, ret])
                        have hsj : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e5 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e5.insert dst ret } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [step_jump_ok (fr := { fr₂ with label := cur + 1, pos := 3, env := e5 }) (vals := [ret]) (ρ' := e5.insert dst ret) hF' hFast (by simp) rfl
                            (by simp [Lir.evalArgs, Lir.Arg.eval, e5]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(joinLbl ≤ cur + 1))]
                        have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst ret) (e5.insert dst ret) :=
                          (((hagE.insert_ge htmpGe vElem).insert_ge (by dsimp only [Lir.VReg] at *; omega) sh).insert_ge (by dsimp only [Lir.VReg] at *; omega) ret).insert_same dst ret
                        exact .sync hraw1 (hrawTo3.trans hrawK) hinl0a (hto.trans (.free hbr (.free hs1 (.free hs2 (.free hs3 (.single hsj)))))) (by simp)
                          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                    | boxed =>
                      dsimp only [ArrKind.width, ArrKind.toElemKind] at hrawK
                      have hFast : (inlineFuncWith l h F).blocks[cur + 1]? = some
                          { body := #[.assign tmp (.load .w64 .zero (elemAddr arr t0))],
                            term := .jump ⟨joinLbl, [.v tmp]⟩, cold := B.cold } := by
                        simpa [mkGetDispatch, mkGetKindBlocks] using h1
                      cases helem : Lir.loadWord mem .w64 .zero (vArr + iUntag * ElemKind.boxed.scale.word + 24) with
                      | none =>
                        rw [helem] at hrawK
                        exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawTo3 hrawK))
                      | some vElem =>
                        rw [helem] at hrawK
                        have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hFast (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                        let e3 := env.insert tmp vElem
                        have haddrElem := elemAddr_eval env ctx arr t0 vArr iUntag harrE ht0E
                        have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElem, ElemKind.scale, X86.Scale.word, e3] at helem ⊢; simp [helem])
                        have hsj : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e3.insert dst vElem } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [step_jump_ok (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) (vals := [vElem]) (ρ' := e3.insert dst vElem) hF' hFast (by simp) rfl
                            (by simp [Lir.evalArgs, Lir.Arg.eval, e3]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(joinLbl ≤ cur + 1))]
                        have hag' : AgreeBelow (freshBase F) (fr₁.env.insert dst vElem) (e3.insert dst vElem) :=
                          (hagE.insert_ge htmpGe vElem).insert_same dst vElem
                        exact .sync hraw1 (hrawTo3.trans hrawK) hinl0a (hto.trans (.free hbr (.free hs1 (.single hsj)))) (by simp)
                          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                  · have hneT : Lir.Cond.holds .ne .w64 vTag k.tagWord = true := by
                      simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch]
                    obtain ⟨nb, hnb, hnbP⟩ := hNextBlk
                    have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                        .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env } :: rest₂ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hneT]; simp only [↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hnb (by simp [hnbP, Lir.bindParams]; try rfl)]
                      simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 2 ≤ cur))]
                    have hblks' : ∀ j, j < 2 * rest.length →
                        (inlineFuncWith l h F).blocks[cur + 2 + j]? =
                          (mkGetDispatch arr t0 tTag B.cold joinLbl #[] (cur + 2) (tmp + 3) rest)[j]? := by
                      intro j hj
                      have h2 := hblks (2 + j) (by simp; omega)
                      rw [show cur + (2 + j) = cur + 2 + j by omega, Nat.add_comm 2 j] at h2
                      simpa [mkGetDispatch, mkGetKindBlocks] using h2
                    exact ih #[] (cur + 2) (tmp + 3) env (fun _ => rfl) (by simp at hcur; omega) (by omega)
                      hblks' hagE ht0E htTagE (hto.trans (.single hbr))
              exact hdispRun (k0 :: ks) #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))] (fr₂.label + 2) (baseTmp + 4) e2
                (fun h => by cases h) (by dsimp only [slowLbl, dispLen, Lir.Label]; simp; omega) (by omega)
                (fun j hj => hdispBlk j (by rw [hdispLen]; dsimp only [dispLen]; simp at hj; omega)) hag2 ht0E2 (by simp [e2]) hto2
          · have hibF : Lir.Cond.holds .ult .w64 iUntag sz = false := by simpa using hib
            have hugeT : Lir.Cond.holds .uge .w64 iUntag sz = true := by rw [cond_uge_iff_not_ult, hibF]; rfl
            have hw2b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv3 } :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0, env := wEnv3 } :: c₁' :: rest₁ } true := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (va := iUntag) (vb := sz) hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl
                (by simp only [Lir.Arg.eval, wEnv3]; rw [Lir.env_insert_ne _ _ (by decide)]; simp [wEnv2])
                (by simp [Lir.Arg.eval, wEnv3])]
              rw [hibF]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b1 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
            have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := trapLbl, pos := 0, env := e1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl
                (by simp [Lir.Arg.eval, ht0E1]; try rfl) (by simp [Lir.Arg.eval, e1]; try rfl)]
              rw [hugeT]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(trapLbl ≤ fr₂.label + 1))]
            exact .sameTrap (c₁ := 2) (by omega)
              (.charge hraw1 (.free hw0 (.free hwShr (.free hwSz (.charge hw2b (.final (by rw [Lir.semStep, Lir.step_trap hr.wrapGet (wrapGetAdaptive_b1 (adaptiveFns l)) rfl rfl]; exact .trap)))))))
              (.free hinl0a (.free hinl0b (.free hinl1a (.free hinl1b (.final (by rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := trapLbl, pos := 0, env := e1 }) hF' hbTrap rfl rfl]; exact .trap))))))


set_option maxHeartbeats 1200000 in
/-- Matched step for a fused `arrGet + inc` pair with arbitrary ordered dispatch list. -/
private theorem step_arrGetInc_pair {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst incDst arr : Lir.VReg} {idx : Lir.Arg} {wLit : Lir.Word}
    {k0 : ArrKind} {ks : List ArrKind}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hpos2 : fr₁.pos + 1 < B.body.size)
    (hne : incDst ≠ dst)
    (hstmt1 : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 3) [.v arr, idx])
    (hstmt2 : B.body[fr₁.pos + 1] = .call [incDst] l.incWrapper [.v dst, .imm wLit])
    (hcpair : classifyPair l (hints fr₁.fn) B.body[fr₁.pos] B.body[fr₁.pos + 1] =
      some (.arrGetInc dst incDst arr idx k0 ks))
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
  let h := hints fr₁.fn
  have hposLt : fr₁.pos < B.body.size := by omega
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
    rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt1]; exact Array.getElem_mem hposLt))
  have harrLt : (arr : Nat) < freshBase F := Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargsLt
  have hidxLt : argMax idx 0 < freshBase F := by
    cases idx with
    | imm _ => simp [argMax, freshBase]
    | v y => exact Nat.lt_of_le_of_lt (mem_le_argsMax (List.mem_cons_of_mem _ List.mem_cons_self)) hargsLt
  cases harr₁ : fr₁.env[arr]? with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt1, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    cases hidx₁ : idx.eval fr₁.env with
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt1, Lir.evalArgs, Lir.Arg.eval_v, harr₁, hidx₁])
    | some vIdx =>
      have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
      have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
      obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, postJ, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ :=
        hcp.pair_split hpos2 hcpair
      simp only [stepPair, pairExtra] at hpre hjbGet hjbParams hjbBody hcpNext
      let t0 := baseTmp; let t1 := baseTmp + 1; let tTag := baseTmp + 2; let tRes := baseTmp + 3; let tInc := baseTmp + 4
      let dispLen := getIncDispatchBlocks (k0 :: ks)
      let slowLbl := fr₂.label + 2 + dispLen
      let trapLbl := slowLbl + 1
      let joinLbl := trapLbl + 1
      let disp := mkGetIncDispatch arr t0 tTag B.cold joinLbl #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))]
        (fr₂.label + 2) (baseTmp + 5) (k0 :: ks)
      have hdispLen : disp.length = dispLen := by simp [disp, dispLen, mkGetIncDispatch_length]
      have hjoinEq : joinLbl = fr₂.label + (4 + dispLen) := by
        dsimp only [joinLbl, trapLbl, slowLbl, Lir.Label]; omega
      have hjbGet' : (inlineFuncWith l h F).blocks[joinLbl]? = some jb := by rwa [hjoinEq]
      have hcpNext' : ChunkPos l h F fr₁.label B (fr₁.pos + 2) joinLbl 1 := by simpa [hjoinEq] using hcpNext
      have hjbSz : 0 < jb.body.size := by
        have := congrArg List.length hjbBody
        rw [Array.length_toList] at this; simp at this; omega
      have hjbStmt0 : jb.body[0]? = some (.assign incDst (.arg (.imm 1))) := by
        rw [← Array.getElem?_toList, hjbBody]; simp
      have hjbS0 : jb.body[0] = .assign incDst (.arg (.imm 1)) := by
        rw [Array.getElem?_eq_getElem hjbSz] at hjbStmt0; exact Option.some.inj hjbStmt0
      have hpreAt : ∀ k, k < 4 + dispLen →
          (inlineFuncWith l h F).blocks[fr₂.label + k]? =
            (([({ params, body := (Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray,
                  term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } : Lir.Block),
                { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))],
                  term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨fr₂.label + 2, []⟩, cold := B.cold }] ++ disp ++
              [{ body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 3) [.v arr, idx],
                           Lir.Stmt.call [tInc] l.incWrapper [.v tRes, .imm 1]],
                 term := .jump ⟨joinLbl, [.v tRes]⟩, cold := true },
               { body := #[], term := .trap, cold := true }]) : List Lir.Block)[k]? := by
        intro k hk; simpa [t0, t1, tTag, tRes, tInc, dispLen, slowLbl, trapLbl, joinLbl, disp] using hpre k hk
      have hb0 : (inlineFuncWith l h F).blocks[fr₂.label]? = some
          { params, body := (Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray,
            term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
        simpa using hpreAt 0 (by omega)
      have hb1 : (inlineFuncWith l h F).blocks[fr₂.label + 1]? = some
          { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))],
            term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨fr₂.label + 2, []⟩, cold := B.cold } := by
        simpa using hpreAt 1 (by omega)
      have hbSlow : (inlineFuncWith l h F).blocks[slowLbl]? = some
          { body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 3) [.v arr, idx],
                      Lir.Stmt.call [tInc] l.incWrapper [.v tRes, .imm 1]],
            term := .jump ⟨joinLbl, [.v tRes]⟩, cold := true } := by
        have h1 := hpreAt (2 + dispLen) (by omega)
        rw [show fr₂.label + (2 + dispLen) = slowLbl by dsimp only [slowLbl, Lir.Label]; omega] at h1
        rw [List.getElem?_append_right (by simp [hdispLen]; omega)] at h1
        simpa [hdispLen, show 2 + dispLen - (dispLen + 1 + 1) = 0 by omega] using h1
      have hbTrap : (inlineFuncWith l h F).blocks[trapLbl]? = some { body := #[], term := .trap, cold := true } := by
        have h1 := hpreAt (2 + dispLen + 1) (by omega)
        rw [show fr₂.label + (2 + dispLen + 1) = trapLbl by dsimp only [trapLbl, slowLbl, Lir.Label]; omega] at h1
        rw [List.getElem?_append_right (by simp [hdispLen]; omega)] at h1
        simpa [hdispLen, show 2 + dispLen + 1 - (dispLen + 1 + 1) = 1 by omega] using h1
      have hdispBlk : ∀ j, j < disp.length → (inlineFuncWith l h F).blocks[fr₂.label + 2 + j]? = disp[j]? := by
        intro j hj
        have h1 := hpreAt (2 + j) (by omega)
        rw [show fr₂.label + (2 + j) = fr₂.label + 2 + j by dsimp only [Lir.Label]; omega] at h1
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)] at h1
        simpa using h1
      let iUntag : Lir.Word := vIdx >>> 1
      let e0 := fr₂.env.insert t0 iUntag
      have hag0 : AgreeBelow (freshBase F) fr₁.env e0 := hagree.insert_ge hTmpGe iUntag
      have harrE0 : e0[arr]? = some vArr := by rw [← hag0 arr harrLt]; exact harr₁
      have hb0S0 : (Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray[fr₂.pos]'(by simp [hInPos]) =
          .assign t0 (.bin .shr .w64 idx (.imm 1)) := by
        simp [hInPos, List.reverse_cons, List.getElem_append_right]
      have hinl0a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
        exact Lir.step_stmt hF' hb0 (by simp [hInPos]) hb0S0 rfl
          (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hidx₂]; simp [Lir.Arg.eval, Lir.BinOp.eval, X86.Encode.truncate64, e0, iUntag, h63])
      let wEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vIdx
      let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 3, label := 0, pos := 0, env := wEnv }
      let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
      have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
          .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call (vs := [vArr, vIdx]) hF hcp.hB hposLt hstmt1
          (by simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil]; rw [hidx₁]; simp [Lir.Arg.eval, harr₁])
          (by simp [Lir.enter, hr.wrapGet, wrapGetAdaptive, Lir.bindParams, wFr0, wEnv]; try rfl)
      by_cases hodd : (vArr &&& 1) ≠ 0
      · have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b0 (adaptiveFns l)) rfl rfl
            (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b1 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
        have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := trapLbl, pos := 0, env := e0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 (by simp [hInPos]) rfl
            (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl)]
          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(trapLbl ≤ fr₂.label))]
        exact .sameTrap (c₁ := 1) (by omega)
          (.charge hraw1 (.free hw0 (.final (by rw [Lir.semStep, Lir.step_trap hr.wrapGet (wrapGetAdaptive_b1 (adaptiveFns l)) rfl rfl]; exact .trap))))
          (.free hinl0a (.free hinl0b (.final (by rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := trapLbl, pos := 0, env := e0 }) hF' hbTrap rfl rfl]; exact .trap))))
      · have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br hr.wrapGet (wrapGetAdaptive_b0 (adaptiveFns l)) rfl rfl
            (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
        let wEnv2 := wEnv.insert 2 iUntag
        have hwShr : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
          exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, wFr0, wEnv, wEnv2, iUntag, h63])
        have haddrW2 : Lir.Addr.eval wEnv2 ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
          addr_cell wEnv2 ctx 0 vArr 8 (by simp only [wEnv2, wEnv, Lir.env_insert_get]; try rfl)
        cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
        | none =>
          have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } = .stuck :=
            step_stmt_none hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW2, hsz])
          exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hraw1 (.free hw0 (.free hwShr (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
        | some sz =>
          let wEnv3 := wEnv2.insert 3 sz
          have hwSz : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv2 } :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv3 } :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW2, hsz, wEnv3])
          let e1 := e0.insert t1 sz
          have hag1 : AgreeBelow (freshBase F) fr₁.env e1 := hag0.insert_ge (by dsimp only [Lir.VReg] at *; omega) sz
          have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
          have ht0E1 : e1[t0]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
          have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 (by simp [hInPos]) rfl
              (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl)]
            simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 1 ≤ fr₂.label))]
          have haddrE0 : Lir.Addr.eval e0 ctx (cellAddr arr 8) = some (vArr + Lir.dispWord 8) :=
            addr_cell e0 ctx arr vArr 8 harrE0
          have hinl1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrE0, hsz, e1])
          by_cases hib : Lir.Cond.holds .ult .w64 iUntag sz = true
          · have hugeF : Lir.Cond.holds .uge .w64 iUntag sz = false := by rw [cond_uge_iff_not_ult, hib]; rfl
            have hw2b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv3 } :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv3 } :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (va := iUntag) (vb := sz) hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl
                (by simp only [Lir.Arg.eval, wEnv3]; rw [Lir.env_insert_ne _ _ (by decide)]; simp [wEnv2])
                (by simp [Lir.Arg.eval, wEnv3])]
              rw [hib]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b3 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
            have haddrW3 : Lir.Addr.eval wEnv3 ctx (cellAddr 0 2) = some (vArr + Lir.dispWord 2) :=
              addr_cell wEnv3 ctx 0 vArr 2 (by simp only [wEnv3, wEnv2, wEnv, Lir.env_insert_get]; try rfl)
            cases htag : Lir.loadWord mem .w16 .zero (vArr + Lir.dispWord 2) with
            | none =>
              have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv3 } :: c₁' :: rest₁ } = .stuck :=
                step_stmt_none hr.wrapGet (wrapGetAdaptive_b3 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW3, htag])
              exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hraw1 (.free hw0 (.free hwShr (.free hwSz (.free hw2b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))
            | some vTag =>
              let wEnv4 := wEnv3.insert 4 vTag
              have hw3a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv3 } :: c₁' :: rest₁ } =
                  .next { mem, ctx, stack := { wFr0 with label := 3, pos := 1, env := wEnv4 } :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hr.wrapGet (wrapGetAdaptive_b3 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW3, htag, wEnv4])
              have hrawTo3 : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 0
                  { mem, ctx, stack := { wFr0 with label := 3, pos := 1, env := wEnv4 } :: c₁' :: rest₁ } :=
                .free hw0 (.free hwShr (.free hwSz (.free hw2b (.single hw3a))))
              have hk0pos : 0 < getIncKindBlocks k0 := by cases k0 <;> decide
              have hblk2 : (inlineFuncWith l h F).blocks[fr₂.label + 2]? = some
                  { body := #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))],
                    term := .br .ne .w64 (.v tTag) (.imm k0.tagWord) ⟨fr₂.label + 2 + getIncKindBlocks k0, []⟩ ⟨fr₂.label + 2 + 1, []⟩,
                    cold := B.cold } := by
                have h2 := hdispBlk 0 (by rw [hdispLen]; simp [dispLen, getIncDispatchBlocks]; omega)
                cases k0 <;> simpa [disp, mkGetIncDispatch, mkGetIncKindBlocks, getIncKindBlocks] using h2
              have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl
                  (by simp [Lir.Arg.eval, ht0E1]; try rfl) (by simp [Lir.Arg.eval, e1]; try rfl)]
                rw [hugeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hblk2 (by simp [Lir.bindParams]; try rfl)]
                simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 2 ≤ fr₂.label + 1))]
              let e2 := e1.insert tTag vTag
              have hag2 : AgreeBelow (freshBase F) fr₁.env e2 := hag1.insert_ge (by dsimp only [Lir.VReg] at *; omega) vTag
              have ht0E2 : e2[t0]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E1
              have haddrE1 : Lir.Addr.eval e1 ctx (cellAddr arr 2) = some (vArr + Lir.dispWord 2) :=
                addr_cell e1 ctx arr vArr 2 harrE1
              have hinl2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hblk2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrE1, htag, e2])
              have hto2 : Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } 0
                  { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } :=
                .free hinl0b (.free hinl1a (.free hinl1b (.single hinl2a)))
              -- Step helper: executing `jb.body[0] = assign incDst (imm 1)` at `joinLbl`
              have hjoinStep : ∀ (m : X86.Memory) (envJ : Lir.Env) (vRes : Lir.Word),
                  Lir.semStep inl { mem := m, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := envJ.insert dst vRes } :: rest₂ } =
                    .next { mem := m, ctx, stack := { fr₂ with label := joinLbl, pos := 1, env := (envJ.insert dst vRes).insert incDst 1 } :: rest₂ } false := by
                intro m envJ vRes
                apply Lir.semStep_next.mpr
                exact Lir.step_stmt hF' hjbGet' hjbSz hjbS0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
              -- Inductive dispatch walk over `kList : List ArrKind`
              have hdispRun : ∀ (kList : List ArrKind) (pre : Array Lir.Stmt) (cur tmp : Nat) (env : Lir.Env),
                  (kList = [] → pre = #[]) →
                  cur + getIncDispatchBlocks kList = slowLbl →
                  freshBase F ≤ tmp →
                  (∀ j, j < getIncDispatchBlocks kList →
                    (inlineFuncWith l h F).blocks[cur + j]? = (mkGetIncDispatch arr t0 tTag B.cold joinLbl pre cur tmp kList)[j]?) →
                  AgreeBelow (freshBase F) fr₁.env env →
                  env[t0]? = some iUntag →
                  env[tTag]? = some vTag →
                  Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } 0
                    { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } →
                  MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
                intro kList
                induction kList with
                | nil =>
                  intro pre cur tmp env hpreNil hcur _ _ hagE _ _ hto
                  have hcurEq : cur = slowLbl := by simp [getIncDispatchBlocks] at hcur; omega
                  have hpreEq : pre = #[] := hpreNil rfl
                  subst hcurEq; subst hpreEq
                  have harrS : env[arr]? = some vArr := by rw [← hagE arr harrLt]; exact harr₁
                  have hidxS : idx.eval env = some vIdx := (hagE.arg_eval hidxLt).symm.trans hidx₁
                  have hinlCall : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env } :: rest₂ } =
                      .next { mem, ctx, stack := wFr0 :: { fr₂ with label := slowLbl, pos := 1, env, dsts := [tRes] } :: rest₂ } true := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_call (vs := [vArr, vIdx]) (fr := { fr₂ with label := slowLbl, pos := 0, env }) hF' hbSlow (by simp) rfl
                      (by simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil]; rw [hidxS]; simp [Lir.Arg.eval, harrS])
                      (by dsimp only [inl]; simp [Lir.enter, inlineProgramWith_wrapGet l hints raw hr, wrapGetAdaptive, Lir.bindParams, wFr0, wEnv]; try rfl)
                  exact .sync hraw1 (.refl _) hinl0a (hto.trans (.single hinlCall)) (by simp)
                    ⟨rfl, rfl, .cons (.runtime (by dsimp only [wFr0, arrOpWrapperId, arrBase, Layout.init, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
                      (.consColdGetInc hlt hfn hF hcp.hB hpos2 hstmt2 hne rfl rfl (by dsimp only [tRes, Lir.VReg] at *; omega) (by dsimp only [tInc, Lir.VReg] at *; omega) (by dsimp only [tRes, tInc, Lir.VReg]; omega)
                        ⟨rfl, rfl⟩ (by dsimp only [joinLbl, trapLbl, slowLbl, Lir.Label]; omega) hbSlow rfl rfl rfl ⟨jb, hjbGet', hjbParams, hjbSz, hjbStmt0⟩ hcpNext' hagE hrest),
                      fun _ _ h => by cases h; rfl⟩
                | cons k rest ih =>
                  intro pre cur tmp env _ hcur htmpGe hblks hagE ht0E htTagE hto
                  have hkpos : 0 < getIncKindBlocks k := by cases k <;> decide
                  have hCheck : (inlineFuncWith l h F).blocks[cur]? = some
                      { body := pre, term := .br .ne .w64 (.v tTag) (.imm k.tagWord) ⟨cur + getIncKindBlocks k, []⟩ ⟨cur + 1, []⟩, cold := B.cold } := by
                    have h0 := hblks 0 (by simp [getIncDispatchBlocks]; omega)
                    cases k <;> simpa [mkGetIncDispatch, mkGetIncKindBlocks, getIncKindBlocks] using h0
                  have hNextBlk : ∃ nb, (inlineFuncWith l h F).blocks[cur + getIncKindBlocks k]? = some nb ∧ nb.params = [] := by
                    cases rest with
                    | nil =>
                      have : cur + getIncKindBlocks k = slowLbl := by simp [getIncDispatchBlocks] at hcur; omega
                      rw [this]; exact ⟨_, hbSlow, rfl⟩
                    | cons k2 rest2 =>
                      have hk2pos : 0 < getIncKindBlocks k2 := by cases k2 <;> decide
                      have h2 := hblks (getIncKindBlocks k) (by simp [getIncDispatchBlocks]; omega)
                      rw [mkGetIncDispatch, List.getElem?_append_right (by simp [mkGetIncKindBlocks_length]),
                        mkGetIncKindBlocks_length, Nat.sub_self] at h2
                      cases k2 <;> (simp only [mkGetIncDispatch, mkGetIncKindBlocks, List.cons_append, List.getElem?_cons_zero] at h2; exact ⟨_, h2, rfl⟩)
                  have harrE : env[arr]? = some vArr := by rw [← hagE arr harrLt]; exact harr₁
                  by_cases hmatch : vTag = k.tagWord
                  · have hneF : Lir.Cond.holds .ne .w64 vTag k.tagWord = false := by
                      simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch]
                    have hrawK := raw_wrapGet_kind hr (mem := mem) (ctx := ctx) (vArr := vArr) (vIdx := vIdx)
                      (fr₁ := fr₁) (rest₁ := rest₁) (dst := dst) k hsz hib hmatch
                    cases k with
                    | u8 =>
                      dsimp only [ArrKind.width, ArrKind.toElemKind] at hrawK
                      have hFast : (inlineFuncWith l h F).blocks[cur + 1]? = some
                          { body := #[.assign tmp (.load .w8 .zero (elemAddrK (.packed .w8) arr t0)),
                                      .assign (tmp + 1) (.bin .shl .w64 (.v tmp) (.imm 1)),
                                      .assign (tmp + 2) (.bin .or .w64 (.v (tmp + 1)) (.imm 1))],
                            term := .jump ⟨joinLbl, [.v (tmp + 2)]⟩, cold := B.cold } := by
                        have h1 := hblks 1 (by simp [getIncDispatchBlocks, getIncKindBlocks]; omega)
                        simpa [mkGetIncDispatch, mkGetIncKindBlocks] using h1
                      cases helem : Lir.loadWord mem .w8 .zero (vArr + iUntag * (ElemKind.packed .w8).scale.word + 24) with
                      | none =>
                        rw [helem] at hrawK
                        exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawTo3 hrawK))
                      | some vElem =>
                        rw [helem] at hrawK
                        let sh : Lir.Word := vElem <<< 1
                        let ret : Lir.Word := sh ||| 1
                        have hincRaw := exec_incWrap_gen hr.incWrap hr.incProc
                          (fr := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst ret, dsts := [] }) (rest := rest₁)
                          (mem := mem) (ctx := ctx) (dst := incDst) (x := dst) (wLit := wLit) (xVal := ret)
                          hF hcp.hB hpos2 hstmt2 (by simp)
                        have hevOdd : evalIncSite ret mem = .ok mem := by
                          unfold evalIncSite; rw [cond_tnz_one, decide_eq_true (retag_odd vElem)]; rfl
                        rw [hevOdd] at hincRaw
                        obtain ⟨sInc1, hsInc1, hstInc1⟩ := hincRaw
                        have hrawAll : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 3
                            { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 2, env := (fr₁.env.insert dst ret).insert incDst 1, dsts := [] } :: rest₁ } :=
                          (hrawTo3.trans hrawK).trans (.charge hsInc1 (by simpa [Nat.add_assoc] using hstInc1))
                        have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hFast (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                        let e3 := env.insert tmp vElem
                        let e4 := e3.insert (tmp + 1) sh
                        let e5 := e4.insert (tmp + 2) ret
                        have haddrElem := elemAddrK_eval (.packed .w8) env ctx arr t0 vArr iUntag harrE ht0E
                        have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElem, helem, e3])
                        have hs2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e4 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e3, e4, sh, h63])
                        have hs3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e4 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e5 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e4, e5, ret])
                        have hsj : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e5 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e5.insert dst ret } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [step_jump_ok (fr := { fr₂ with label := cur + 1, pos := 3, env := e5 }) (vals := [ret]) (ρ' := e5.insert dst ret) hF' hFast (by simp) rfl
                            (by simp [Lir.evalArgs, Lir.Arg.eval, e5]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(joinLbl ≤ cur + 1))]
                        have hag' : AgreeBelow (freshBase F) ((fr₁.env.insert dst ret).insert incDst 1) ((e5.insert dst ret).insert incDst 1) :=
                          ((((hagE.insert_ge htmpGe vElem).insert_ge (by dsimp only [Lir.VReg] at *; omega) sh).insert_ge (by dsimp only [Lir.VReg] at *; omega) ret).insert_same dst ret).insert_same incDst 1
                        exact .sync hraw1 hrawAll hinl0a
                          (hto.trans (.free hbr (.free hs1 (.free hs2 (.free hs3 (.free hsj (.single (hjoinStep mem e5 ret)))))))) (by simp)
                          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                    | u32 =>
                      dsimp only [ArrKind.width, ArrKind.toElemKind] at hrawK
                      have hFast : (inlineFuncWith l h F).blocks[cur + 1]? = some
                          { body := #[.assign tmp (.load .w32 .zero (elemAddrK (.packed .w32) arr t0)),
                                      .assign (tmp + 1) (.bin .shl .w64 (.v tmp) (.imm 1)),
                                      .assign (tmp + 2) (.bin .or .w64 (.v (tmp + 1)) (.imm 1))],
                            term := .jump ⟨joinLbl, [.v (tmp + 2)]⟩, cold := B.cold } := by
                        have h1 := hblks 1 (by simp [getIncDispatchBlocks, getIncKindBlocks]; omega)
                        simpa [mkGetIncDispatch, mkGetIncKindBlocks] using h1
                      cases helem : Lir.loadWord mem .w32 .zero (vArr + iUntag * (ElemKind.packed .w32).scale.word + 24) with
                      | none =>
                        rw [helem] at hrawK
                        exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawTo3 hrawK))
                      | some vElem =>
                        rw [helem] at hrawK
                        let sh : Lir.Word := vElem <<< 1
                        let ret : Lir.Word := sh ||| 1
                        have hincRaw := exec_incWrap_gen hr.incWrap hr.incProc
                          (fr := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst ret, dsts := [] }) (rest := rest₁)
                          (mem := mem) (ctx := ctx) (dst := incDst) (x := dst) (wLit := wLit) (xVal := ret)
                          hF hcp.hB hpos2 hstmt2 (by simp)
                        have hevOdd : evalIncSite ret mem = .ok mem := by
                          unfold evalIncSite; rw [cond_tnz_one, decide_eq_true (retag_odd vElem)]; rfl
                        rw [hevOdd] at hincRaw
                        obtain ⟨sInc1, hsInc1, hstInc1⟩ := hincRaw
                        have hrawAll : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 3
                            { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 2, env := (fr₁.env.insert dst ret).insert incDst 1, dsts := [] } :: rest₁ } :=
                          (hrawTo3.trans hrawK).trans (.charge hsInc1 (by simpa [Nat.add_assoc] using hstInc1))
                        have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hFast (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                        let e3 := env.insert tmp vElem
                        let e4 := e3.insert (tmp + 1) sh
                        let e5 := e4.insert (tmp + 2) ret
                        have haddrElem := elemAddrK_eval (.packed .w32) env ctx arr t0 vArr iUntag harrE ht0E
                        have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElem, helem, e3])
                        have hs2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e4 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e3, e4, sh, h63])
                        have hs3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e4 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e5 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hFast (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e4, e5, ret])
                        have hsj : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e5 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e5.insert dst ret } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [step_jump_ok (fr := { fr₂ with label := cur + 1, pos := 3, env := e5 }) (vals := [ret]) (ρ' := e5.insert dst ret) hF' hFast (by simp) rfl
                            (by simp [Lir.evalArgs, Lir.Arg.eval, e5]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(joinLbl ≤ cur + 1))]
                        have hag' : AgreeBelow (freshBase F) ((fr₁.env.insert dst ret).insert incDst 1) ((e5.insert dst ret).insert incDst 1) :=
                          ((((hagE.insert_ge htmpGe vElem).insert_ge (by dsimp only [Lir.VReg] at *; omega) sh).insert_ge (by dsimp only [Lir.VReg] at *; omega) ret).insert_same dst ret).insert_same incDst 1
                        exact .sync hraw1 hrawAll hinl0a
                          (hto.trans (.free hbr (.free hs1 (.free hs2 (.free hs3 (.free hsj (.single (hjoinStep mem e5 ret)))))))) (by simp)
                          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                    | boxed =>
                      dsimp only [ArrKind.width, ArrKind.toElemKind] at hrawK
                      let maxMinus1 := UInt64.ofNat (Rt.Rc.maxCount - 1)
                      have hLoad : (inlineFuncWith l h F).blocks[cur + 1]? = some
                          { body := #[.assign tmp (.load .w64 .zero (elemAddr arr t0))],
                            term := .br .tnz .w64 (.v tmp) (.imm 1) ⟨joinLbl, [.v tmp]⟩ ⟨cur + 2, []⟩, cold := B.cold } := by
                        have h1 := hblks 1 (by simp [getIncDispatchBlocks, getIncKindBlocks]; omega)
                        simpa [mkGetIncDispatch, mkGetIncKindBlocks] using h1
                      have hRc : (inlineFuncWith l h F).blocks[cur + 2]? = some
                          { body := #[.assign (tmp + 1) (.load .w32 .zero (cellAddr tmp 4))],
                            term := .br .ult .w32 (.v (tmp + 1)) (.imm maxMinus1) ⟨cur + 3, []⟩ ⟨cur + 4, []⟩, cold := B.cold } := by
                        have h2 := hblks 2 (by simp [getIncDispatchBlocks, getIncKindBlocks]; omega)
                        simpa [mkGetIncDispatch, mkGetIncKindBlocks, maxMinus1] using h2
                      have hInc : (inlineFuncWith l h F).blocks[cur + 3]? = some
                          { body := #[.assign (tmp + 2) (.bin .add .w32 (.v (tmp + 1)) (.imm 1)),
                                      .store .w32 (cellAddr tmp 4) (.v (tmp + 2))],
                            term := .jump ⟨joinLbl, [.v tmp]⟩, cold := B.cold } := by
                        have h3 := hblks 3 (by simp [getIncDispatchBlocks, getIncKindBlocks]; omega)
                        simpa [mkGetIncDispatch, mkGetIncKindBlocks] using h3
                      have hOvf : (inlineFuncWith l h F).blocks[cur + 4]? = some
                          { body := #[], term := .br .eq .w32 (.v (tmp + 1)) (.imm maxMinus1) ⟨cur + 5, []⟩ ⟨joinLbl, [.v tmp]⟩, cold := true } := by
                        have h4 := hblks 4 (by simp [getIncDispatchBlocks, getIncKindBlocks]; omega)
                        simpa [mkGetIncDispatch, mkGetIncKindBlocks, maxMinus1] using h4
                      have hFail : (inlineFuncWith l h F).blocks[cur + 5]? = some { body := #[], term := .fail .heap, cold := true } := by
                        have h5 := hblks 5 (by simp [getIncDispatchBlocks, getIncKindBlocks]; omega)
                        simpa [mkGetIncDispatch, mkGetIncKindBlocks] using h5
                      cases helem : Lir.loadWord mem .w64 .zero (vArr + iUntag * ElemKind.boxed.scale.word + 24) with
                      | none =>
                        rw [helem] at hrawK
                        exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawTo3 hrawK))
                      | some vElem =>
                        rw [helem] at hrawK
                        have hincRaw := exec_incWrap_gen hr.incWrap hr.incProc
                          (fr := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vElem, dsts := [] }) (rest := rest₁)
                          (mem := mem) (ctx := ctx) (dst := incDst) (x := dst) (wLit := wLit) (xVal := vElem)
                          hF hcp.hB hpos2 hstmt2 (by simp)
                        have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hLoad (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                        let e3 := env.insert tmp vElem
                        have haddrElem := elemAddr_eval env ctx arr t0 vArr iUntag harrE ht0E
                        have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hLoad (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElem, ElemKind.scale, X86.Scale.word, e3] at helem ⊢; simp [helem])
                        unfold evalIncSite at hincRaw
                        by_cases hoddE : Lir.Cond.holds .tnz .w64 vElem 1 = true
                        · simp only [hoddE, ↓reduceIte] at hincRaw
                          obtain ⟨sInc1, hsInc1, hstInc1⟩ := hincRaw
                          have hrawAll : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 3
                              { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 2, env := (fr₁.env.insert dst vElem).insert incDst 1, dsts := [] } :: rest₁ } :=
                            (hrawTo3.trans hrawK).trans (.charge hsInc1 (by simpa [Nat.add_assoc] using hstInc1))
                          have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                              .next { mem, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e3.insert dst vElem } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hLoad (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                            rw [hoddE]; simp only [↓reduceIte]
                            rw [Lir.takeEdge_ok (vals := [vElem]) (by simp [Lir.evalArgs, Lir.Arg.eval, e3]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                            simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(joinLbl ≤ cur + 1))]
                          have hag' : AgreeBelow (freshBase F) ((fr₁.env.insert dst vElem).insert incDst 1) ((e3.insert dst vElem).insert incDst 1) :=
                            ((hagE.insert_ge htmpGe vElem).insert_same dst vElem).insert_same incDst 1
                          exact .sync hraw1 hrawAll hinl0a
                            (hto.trans (.free hbr (.free hs1 (.free hbr1 (.single (hjoinStep mem e3 vElem)))))) (by simp)
                            ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                        · have hoddEF : Lir.Cond.holds .tnz .w64 vElem 1 = false := by simpa using hoddE
                          simp only [hoddEF, Bool.false_eq_true, ↓reduceIte] at hincRaw
                          cases hrc : Lir.loadWord mem .w32 .zero (vElem + Lir.dispWord 4) with
                          | none =>
                            rw [hrc] at hincRaw
                            exact .rawStuckWithin (c₁ := 4) (by omega) (.charge hraw1 (reaches_of_star_reaches (hrawTo3.trans hrawK) hincRaw))
                          | some cnt =>
                            rw [hrc] at hincRaw; dsimp only at hincRaw
                            have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hLoad (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                              rw [hoddEF]; simp only [Bool.false_eq_true, ↓reduceIte]
                              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hRc (by simp [Lir.bindParams]; try rfl)]
                              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 2 ≤ cur + 1))]
                            let e4 := e3.insert (tmp + 1) cnt
                            have he4_tmp : e4[tmp]? = some vElem := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e3]
                            have haddrRc : Lir.Addr.eval e3 ctx (cellAddr tmp 4) = some (vElem + Lir.dispWord 4) :=
                              addr_cell e3 ctx tmp vElem 4 (by simp [e3])
                            have hs2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_stmt hF' hRc (by simp) rfl rfl
                                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRc, hrc, e4])
                            by_cases hult : Lir.Cond.holds .ult .w32 cnt maxMinus1 = true
                            · have hult' : Lir.Cond.holds .ult .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true := hult
                              have hultNat : (X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1 :=
                                of_decide_eq_true (by rwa [← w32_ult_maxMinus1])
                              simp only [hultNat, ↓reduceIte] at hincRaw
                              let cnt1 : Lir.Word := X86.Width.w32.truncate (cnt + 1)
                              cases hwr : mem.write? .w32 (vElem + Lir.dispWord 4) cnt1 with
                              | error _ =>
                                simp only [cnt1] at hwr; rw [hwr] at hincRaw
                                exact .rawStuckWithin (c₁ := 4) (by omega) (.charge hraw1 (reaches_of_star_reaches (hrawTo3.trans hrawK) hincRaw))
                              | ok mem' =>
                                simp only [cnt1] at hwr; rw [hwr] at hincRaw
                                obtain ⟨sInc1, hsInc1, hstInc1⟩ := hincRaw
                                have hrawAll : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 3
                                    { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 2, env := (fr₁.env.insert dst vElem).insert incDst 1, dsts := [] } :: rest₁ } :=
                                  (hrawTo3.trans hrawK).trans (.charge hsInc1 (by simpa [Nat.add_assoc] using hstInc1))
                                have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 1, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                  rw [hult']; simp only [↓reduceIte]
                                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hInc (by simp [Lir.bindParams]; try rfl)]
                                  simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 3 ≤ cur + 2))]
                                let e5 := e4.insert (tmp + 2) cnt1
                                have he5_tmp : e5[tmp]? = some vElem := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact he4_tmp
                                have hs3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 1, env := e5 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_stmt hF' hInc (by simp) rfl rfl
                                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, e4, e5, cnt1])
                                have haddrRc5 : Lir.Addr.eval e5 ctx (cellAddr tmp 4) = some (vElem + Lir.dispWord 4) :=
                                  addr_cell e5 ctx tmp vElem 4 he5_tmp
                                have hs3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 1, env := e5 } :: rest₂ } =
                                    .next { mem := mem', ctx, stack := { fr₂ with label := cur + 3, pos := 2, env := e5 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_stmt hF' hInc (by simp) rfl rfl
                                    (by simp [Lir.Stmt.exec, haddrRc5, Lir.Arg.eval, e5, cnt1, hwr])
                                have hs3j : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := cur + 3, pos := 2, env := e5 } :: rest₂ } =
                                    .next { mem := mem', ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e5.insert dst vElem } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  rw [step_jump_ok (fr := { fr₂ with label := cur + 3, pos := 2, env := e5 }) (vals := [vElem]) (ρ' := e5.insert dst vElem) hF' hInc (by simp) rfl
                                    (by simp [Lir.evalArgs, Lir.Arg.eval, he5_tmp]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                                  simp [decide_eq_false (by dsimp only [joinLbl, trapLbl, slowLbl, getIncDispatchBlocks, getIncKindBlocks, Lir.Label] at hcur ⊢; omega : ¬(joinLbl ≤ cur + 3))]
                                have hag' : AgreeBelow (freshBase F) ((fr₁.env.insert dst vElem).insert incDst 1) ((e5.insert dst vElem).insert incDst 1) :=
                                  ((((hagE.insert_ge htmpGe vElem).insert_ge (by dsimp only [Lir.VReg] at *; omega) cnt).insert_ge (by dsimp only [Lir.VReg] at *; omega) cnt1).insert_same dst vElem).insert_same incDst 1
                                exact .sync hraw1 hrawAll hinl0a
                                  (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2 (.free hbr2 (.free hs3a (.free hs3b (.free hs3j (.single (hjoinStep mem' e5 vElem))))))))))) (by simp)
                                  ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                            · have hultF : Lir.Cond.holds .ult .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by simpa [maxMinus1] using hult
                              have hultNatF : ¬ ((X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1) := by
                                intro hlt'; rw [w32_ult_maxMinus1] at hultF; rw [decide_eq_true hlt'] at hultF; cases hultF
                              simp only [hultNatF, ↓reduceIte] at hincRaw
                              have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } =
                                  .next { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 0, env := e4 } :: rest₂ } false := by
                                apply Lir.semStep_next.mpr
                                rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 1, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                rw [hultF]; simp only [Bool.false_eq_true, ↓reduceIte]
                                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hOvf (by simp [Lir.bindParams]; try rfl)]
                                simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 4 ≤ cur + 2))]
                              by_cases heq : Lir.Cond.holds .eq .w32 cnt maxMinus1 = true
                              · have heq' : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true := heq
                                have heqNat : (X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1 :=
                                  of_decide_eq_true (by rwa [← w32_eq_maxMinus1])
                                simp only [heqNat, ↓reduceIte] at hincRaw
                                have hbr4 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 0, env := e4 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := cur + 5, pos := 0, env := e4 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  rw [Lir.step_br (fr := { fr₂ with label := cur + 4, pos := 0, env := e4 }) hF' hOvf rfl rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                  rw [heq']; simp only [↓reduceIte]
                                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hFail (by simp [Lir.bindParams]; try rfl)]
                                  simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 5 ≤ cur + 4))]
                                exact .sameOom (c₁ := 4) (c₂ := 0) (by omega)
                                  (.charge hraw1 (reaches_of_star_reaches (hrawTo3.trans hrawK) hincRaw))
                                  (.free hinl0a (by
                                    simpa using (reaches_of_star_reaches (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2 (.free hbr2 (.single hbr4)))))))
                                      (.final (by rw [Lir.semStep, Lir.step_fail (fr := { fr₂ with label := cur + 5, pos := 0, env := e4 }) hF' hFail rfl rfl]; exact .fail)))))
                              · have heqF : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by simpa [maxMinus1] using heq
                                have heqNatF : ¬ ((X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1) := by
                                  intro h'; rw [w32_eq_maxMinus1] at heqF; rw [decide_eq_true h'] at heqF; cases heqF
                                simp only [heqNatF, ↓reduceIte] at hincRaw
                                obtain ⟨sInc1, hsInc1, hstInc1⟩ := hincRaw
                                have hrawAll : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 3
                                    { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 2, env := (fr₁.env.insert dst vElem).insert incDst 1, dsts := [] } :: rest₁ } :=
                                  (hrawTo3.trans hrawK).trans (.charge hsInc1 (by simpa [Nat.add_assoc] using hstInc1))
                                have hbr4 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 0, env := e4 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e4.insert dst vElem } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  rw [Lir.step_br (fr := { fr₂ with label := cur + 4, pos := 0, env := e4 }) hF' hOvf rfl rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                  rw [heqF]; simp only [Bool.false_eq_true, ↓reduceIte]
                                  rw [Lir.takeEdge_ok (vals := [vElem]) (by simp [Lir.evalArgs, Lir.Arg.eval, he4_tmp]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                                  simp [decide_eq_false (by dsimp only [joinLbl, trapLbl, slowLbl, getIncDispatchBlocks, getIncKindBlocks, Lir.Label] at hcur ⊢; omega : ¬(joinLbl ≤ cur + 4))]
                                have hag' : AgreeBelow (freshBase F) ((fr₁.env.insert dst vElem).insert incDst 1) ((e4.insert dst vElem).insert incDst 1) :=
                                  (((hagE.insert_ge htmpGe vElem).insert_ge (by dsimp only [Lir.VReg] at *; omega) cnt).insert_same dst vElem).insert_same incDst 1
                                exact .sync hraw1 hrawAll hinl0a
                                  (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2 (.free hbr2 (.free hbr4 (.single (hjoinStep mem e4 vElem))))))))) (by simp)
                                  ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                  · have hneT : Lir.Cond.holds .ne .w64 vTag k.tagWord = true := by
                      simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch]
                    obtain ⟨nb, hnb, hnbP⟩ := hNextBlk
                    have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                        .next { mem, ctx, stack := { fr₂ with label := cur + getIncKindBlocks k, pos := 0, env } :: rest₂ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hneT]; simp only [↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hnb (by simp [hnbP, Lir.bindParams]; try rfl)]
                      simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + getIncKindBlocks k ≤ cur))]
                    have hblks' : ∀ j, j < getIncDispatchBlocks rest →
                        (inlineFuncWith l h F).blocks[cur + getIncKindBlocks k + j]? =
                          (mkGetIncDispatch arr t0 tTag B.cold joinLbl #[] (cur + getIncKindBlocks k) (tmp + 3) rest)[j]? := by
                      intro j hj
                      have h2 := hblks (getIncKindBlocks k + j) (by simp [getIncDispatchBlocks]; omega)
                      rw [show cur + (getIncKindBlocks k + j) = cur + getIncKindBlocks k + j by omega] at h2
                      rw [mkGetIncDispatch, List.getElem?_append_right (by simp [mkGetIncKindBlocks_length]),
                        mkGetIncKindBlocks_length, Nat.add_sub_cancel_left] at h2
                      exact h2
                    exact ih #[] (cur + getIncKindBlocks k) (tmp + 3) env (fun _ => rfl) (by simp [getIncDispatchBlocks] at hcur; omega) (by omega)
                      hblks' hagE ht0E htTagE (hto.trans (.single hbr))
              exact hdispRun (k0 :: ks) #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))] (fr₂.label + 2) (baseTmp + 5) e2
                (fun h => by cases h) rfl (by omega)
                (fun j hj => hdispBlk j (by rw [hdispLen]; exact hj)) hag2 ht0E2 (by simp [e2]) hto2
          · have hibF : Lir.Cond.holds .ult .w64 iUntag sz = false := by simpa using hib
            have hugeT : Lir.Cond.holds .uge .w64 iUntag sz = true := by rw [cond_uge_iff_not_ult, hibF]; rfl
            have hw2b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv3 } :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0, env := wEnv3 } :: c₁' :: rest₁ } true := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (va := iUntag) (vb := sz) hr.wrapGet (wrapGetAdaptive_b2 (adaptiveFns l)) (by simp) rfl
                (by simp only [Lir.Arg.eval, wEnv3]; rw [Lir.env_insert_ne _ _ (by decide)]; simp [wEnv2])
                (by simp [Lir.Arg.eval, wEnv3])]
              rw [hibF]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapGetAdaptive_b1 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
            have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := trapLbl, pos := 0, env := e1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl
                (by simp [Lir.Arg.eval, ht0E1]; try rfl) (by simp [Lir.Arg.eval, e1]; try rfl)]
              rw [hugeT]; simp only [↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(trapLbl ≤ fr₂.label + 1))]
            exact .sameTrap (c₁ := 2) (by omega)
              (.charge hraw1 (.free hw0 (.free hwShr (.free hwSz (.charge hw2b (.final (by rw [Lir.semStep, Lir.step_trap hr.wrapGet (wrapGetAdaptive_b1 (adaptiveFns l)) rfl rfl]; exact .trap)))))))
              (.free hinl0a (.free hinl0b (.free hinl1a (.free hinl1b (.final (by rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := trapLbl, pos := 0, env := e1 }) hF' hbTrap rfl rfl]; exact .trap))))))


/-- Helper: `Ops.set ops k` gets stuck in block 1 if reading the refcount at `[arr + 4]` fails. -/
private theorem opsSet_inBounds_rc_none {raw : Lir.Program} {setFn : Lir.FunId}
    {ops : Ops.Fns} {k : ElemKind}
    {mem : X86.Memory} {ctx vArr iUntag vElem sz : Lir.Word}
    {caller : Lir.Frame} {rest : List Lir.Frame}
    (hfn : raw.funcs[setFn]? = some (Ops.set ops k))
    (hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) = some sz)
    (hib : Lir.Cond.holds .ult .w64 iUntag sz = true)
    (hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) = none) :
    Sem.Reaches (Lir.semStep raw)
      { mem, ctx, stack := { fn := setFn, label := 0, pos := 0, env := ((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vElem } :: caller :: rest }
      0 .stuck := by
  let sEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vElem
  let sFr0 : Lir.Frame := { fn := setFn, label := 0, pos := 0, env := sEnv }
  let sEnv1 := sEnv.insert 3 sz
  have haddrS : Lir.Addr.eval sEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
    addr_cell sEnv ctx 0 vArr 8 (by simp only [sEnv, Lir.env_insert_get]; try rfl)
  have hs0s : Lir.semStep raw { mem, ctx, stack := sFr0 :: caller :: rest } =
      .next { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt hfn (opsSet_b0 ops k) (by simp [sFr0]) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrS, hsz, sFr0, sEnv1])
  have hs0b : Lir.semStep raw { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv1 } :: caller :: rest } =
      .next { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (fr := { sFr0 with pos := 1, env := sEnv1 }) hfn (opsSet_b0 ops k) (by simp) rfl
      (by simp only [Lir.Arg.eval, sEnv1, sEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval, sEnv1]; try rfl)]
    rw [hib]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (opsSet_b1 ops k) (by simp [Lir.bindParams]; try rfl)]
    simp [sFr0]
  have haddrRc : Lir.Addr.eval sEnv1 ctx (cellAddr 0 4) = some (vArr + Lir.dispWord 4) :=
    addr_cell sEnv1 ctx 0 vArr 4 (by simp only [sEnv1, sEnv, Lir.env_insert_get]; try rfl)
  have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: caller :: rest } = .stuck :=
    step_stmt_none hfn (opsSet_b1 ops k) (by simp) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRc, hrc])
  exact .free hs0s (.free hs0b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))

/-- Helper: `Ops.set ops k` enters block 2 on an in-bounds unique array. -/
private theorem opsSet_inBounds_unique_to_b2 {raw : Lir.Program} {setFn : Lir.FunId}
    {ops : Ops.Fns} {k : ElemKind}
    {mem : X86.Memory} {ctx vArr iUntag vElem sz rc : Lir.Word}
    {caller : Lir.Frame} {rest : List Lir.Frame}
    (hfn : raw.funcs[setFn]? = some (Ops.set ops k))
    (hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) = some sz)
    (hib : Lir.Cond.holds .ult .w64 iUntag sz = true)
    (hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) = some rc)
    (huniq : Lir.Cond.holds .eq .w32 rc 0 = true) :
    Sem.Star (Lir.semStep raw)
      { mem, ctx, stack := { fn := setFn, label := 0, pos := 0, env := ((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vElem } :: caller :: rest }
      0 { mem, ctx, stack := { fn := setFn, label := 2, pos := 0, env := ((((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vElem).insert 3 sz).insert 4 rc } :: caller :: rest } := by
  let sEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vElem
  let sFr0 : Lir.Frame := { fn := setFn, label := 0, pos := 0, env := sEnv }
  let sEnv1 := sEnv.insert 3 sz
  let sEnv2 := sEnv1.insert 4 rc
  have haddrS : Lir.Addr.eval sEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
    addr_cell sEnv ctx 0 vArr 8 (by simp only [sEnv, Lir.env_insert_get]; try rfl)
  have hs0s : Lir.semStep raw { mem, ctx, stack := sFr0 :: caller :: rest } =
      .next { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt hfn (opsSet_b0 ops k) (by simp [sFr0]) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrS, hsz, sFr0, sEnv1])
  have hs0b : Lir.semStep raw { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv1 } :: caller :: rest } =
      .next { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (fr := { sFr0 with pos := 1, env := sEnv1 }) hfn (opsSet_b0 ops k) (by simp) rfl
      (by simp only [Lir.Arg.eval, sEnv1, sEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval, sEnv1]; try rfl)]
    rw [hib]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (opsSet_b1 ops k) (by simp [Lir.bindParams]; try rfl)]
    simp [sFr0]
  have haddrRc : Lir.Addr.eval sEnv1 ctx (cellAddr 0 4) = some (vArr + Lir.dispWord 4) :=
    addr_cell sEnv1 ctx 0 vArr 4 (by simp only [sEnv1, sEnv, Lir.env_insert_get]; try rfl)
  have hs1s : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: caller :: rest } =
      .next { mem, ctx, stack := { sFr0 with label := 1, pos := 1, env := sEnv2 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt hfn (opsSet_b1 ops k) (by simp) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRc, hrc, sEnv2])
  have hs1b : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 1, pos := 1, env := sEnv2 } :: caller :: rest } =
      .next { mem, ctx, stack := { sFr0 with label := 2, pos := 0, env := sEnv2 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (fr := { sFr0 with label := 1, pos := 1, env := sEnv2 }) hfn (opsSet_b1 ops k) (by simp) rfl
      (by simp [Lir.Arg.eval, sEnv2]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
    rw [huniq]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (opsSet_b2 ops k) (by simp [Lir.bindParams]; try rfl)]
    simp [sFr0]
  exact .free hs0s (.free hs0b (.free hs1s (.single hs1b)))

/-- Helper: packed `Ops.set ops (.packed pw)` on an in-bounds unique array either gets stuck
or writes `vElem` and returns `[vArr]`. -/
private theorem opsSet_packed_unique_cases {raw : Lir.Program} {setFn : Lir.FunId}
    {ops : Ops.Fns} {pw : X86.Width}
    {mem : X86.Memory} {ctx vArr iUntag vElem sz rc : Lir.Word}
    {caller : Lir.Frame} {rest : List Lir.Frame} {rDst : Lir.VReg}
    (hfn : raw.funcs[setFn]? = some (Ops.set ops (.packed pw)))
    (hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) = some sz)
    (hib : Lir.Cond.holds .ult .w64 iUntag sz = true)
    (hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) = some rc)
    (huniq : Lir.Cond.holds .eq .w32 rc 0 = true)
    (hcDsts : caller.dsts = [rDst]) :
    let s0 : Lir.State := { mem, ctx, stack := { fn := setFn, label := 0, pos := 0, env := ((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vElem } :: caller :: rest }
    Sem.Reaches (Lir.semStep raw) s0 0 .stuck ∨
    ∃ mem', mem.write? pw (vArr + iUntag * (ElemKind.packed pw).scale.word + 24) vElem = .ok mem' ∧
      Sem.Star (Lir.semStep raw) s0 0
        { mem := mem', ctx, stack := { caller with env := caller.env.insert rDst vArr, dsts := [] } :: rest } := by
  dsimp only
  have hb2Star := opsSet_inBounds_unique_to_b2 (ctx := ctx) (vElem := vElem) (caller := caller) (rest := rest) hfn hsz hib hrc huniq
  let sEnv2 : Lir.Env := ((((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vElem).insert 3 sz).insert 4 rc
  let sFr2 : Lir.Frame := { fn := setFn, label := 2, pos := 0, env := sEnv2 }
  have haddrElem : Lir.Addr.eval sEnv2 ctx (Ops.elemAt (.packed pw) 0 1) =
      some (vArr + iUntag * (ElemKind.packed pw).scale.word + 24) :=
    opsElemAtK_eval (.packed pw) sEnv2 ctx 0 1 vArr iUntag
      (by simp only [sEnv2, Lir.env_insert_get]; try rfl) (by simp only [sEnv2, Lir.env_insert_get]; try rfl)
  cases hold : Lir.loadWord mem pw .zero (vArr + iUntag * (ElemKind.packed pw).scale.word + 24) with
  | none =>
    left
    have hstk : Lir.step raw { mem, ctx, stack := sFr2 :: caller :: rest } = .stuck :=
      step_stmt_none hfn (opsSet_b2 ops (.packed pw)) (by simp [sFr2]) rfl rfl
        (by simp [ElemKind.width, Lir.Stmt.exec, Lir.Rhs.eval, sFr2, haddrElem, hold])
    exact reaches_of_star_reaches hb2Star (.final (k := 0) (by rw [Lir.semStep, hstk]; exact .stuck))
  | some vOld =>
    let sEnv3 := sEnv2.insert 5 vOld
    have hs2a : Lir.semStep raw { mem, ctx, stack := sFr2 :: caller :: rest } =
        .next { mem, ctx, stack := { sFr2 with pos := 1, env := sEnv3 } :: caller :: rest } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hfn (opsSet_b2 ops (.packed pw)) (by simp [sFr2]) rfl rfl
        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, ElemKind.width, sFr2, haddrElem, hold, sEnv3])
    have haddrElem3 : Lir.Addr.eval sEnv3 ctx (Ops.elemAt (.packed pw) 0 1) =
        some (vArr + iUntag * (ElemKind.packed pw).scale.word + 24) :=
      opsElemAtK_eval (.packed pw) sEnv3 ctx 0 1 vArr iUntag
        (by simp only [sEnv3, sEnv2, Lir.env_insert_get]; try rfl) (by simp only [sEnv3, sEnv2, Lir.env_insert_get]; try rfl)
    have hsEnv3_2 : sEnv3[2]? = some vElem := by simp only [sEnv3, sEnv2, Lir.env_insert_get]; rfl
    cases hst : mem.write? pw (vArr + iUntag * (ElemKind.packed pw).scale.word + 24) vElem with
    | error _ =>
      left
      have hstk : Lir.step raw { mem, ctx, stack := { sFr2 with pos := 1, env := sEnv3 } :: caller :: rest } = .stuck :=
        step_stmt_none hfn (opsSet_b2 ops (.packed pw)) (by simp) rfl rfl
          (by simp [ElemKind.width, Lir.Stmt.exec, haddrElem3, Lir.Arg.eval, hsEnv3_2, hst])
      exact reaches_of_star_reaches (hb2Star.trans (.single hs2a)) (.final (k := 0) (by rw [Lir.semStep, hstk]; exact .stuck))
    | ok mem' =>
      right
      have hs2b : Lir.semStep raw { mem, ctx, stack := { sFr2 with pos := 1, env := sEnv3 } :: caller :: rest } =
          .next { mem := mem', ctx, stack := { sFr2 with pos := 2, env := sEnv3 } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hfn (opsSet_b2 ops (.packed pw)) (by simp) rfl rfl
          (by simp [Lir.Stmt.exec, ElemKind.width, haddrElem3, Lir.Arg.eval, hsEnv3_2, hst])
      have hsEnv3_0 : sEnv3[0]? = some vArr := by simp only [sEnv3, sEnv2, Lir.env_insert_get]; rfl
      have hs2r : Lir.semStep raw { mem := mem', ctx, stack := { sFr2 with pos := 2, env := sEnv3 } :: caller :: rest } =
          .next { mem := mem', ctx, stack := { caller with env := caller.env.insert rDst vArr, dsts := [] } :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hfn (opsSet_b2 ops (.packed pw)) (by simp) rfl
          (by simp [Ops.results, ElemKind.isBoxed, Lir.evalArgs, Lir.Arg.eval, hsEnv3_0]; try rfl)
          (by simp [hcDsts, Lir.bindParams]; try rfl)
      exact ⟨mem', rfl, hb2Star.trans (.free hs2a (.free hs2b (.single hs2r)))⟩

set_option maxHeartbeats 2400000 in
/-- Matched step for an inlined adaptive `arrSet dst arr idx val` site with arbitrary ordered dispatch list. -/
private theorem step_arrSet_site {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {idx val : Lir.Arg}
    {k0 : ArrKind} {ks : List ArrKind}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 4) [.v arr, idx, val])
    (hcls : classify l (hints fr₁.fn) B.body[fr₁.pos] = some (.arrSet dst arr idx val k0 ks))
    (hnp : ∀ s2 rest2, B.body.toList.drop (fr₁.pos + 1) = s2 :: rest2 →
      classifyPair l (hints fr₁.fn) B.body[fr₁.pos] s2 = none)
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
  let h := hints fr₁.fn
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
    rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
  have harrLt : (arr : Nat) < freshBase F := Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargsLt
  have hidxLt : argMax idx 0 < freshBase F := by
    cases idx with
    | imm _ => simp [argMax, freshBase]
    | v y => exact Nat.lt_of_le_of_lt (mem_le_argsMax (List.mem_cons_of_mem _ List.mem_cons_self)) hargsLt
  have hvalLt : argMax val 0 < freshBase F := by
    cases val with
    | imm _ => simp [argMax, freshBase]
    | v y => exact Nat.lt_of_le_of_lt (mem_le_argsMax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hargsLt
  cases harr₁ : fr₁.env[arr]? with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    cases hidx₁ : idx.eval fr₁.env with
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval_v, harr₁, hidx₁])
    | some vIdx =>
      cases hval₁ : val.eval fr₁.env with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval_v, harr₁, hidx₁, hval₁])
      | some vVal =>
        have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
        have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
        obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
          hcp.stmt_split hposLt hcls hnp
        simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
        let t0 := baseTmp; let tVal := baseTmp + 1; let t1 := baseTmp + 2; let tTag := baseTmp + 3; let tRes := baseTmp + 4
        let dispLen := 4 + 4 * ks.length
        let slowLbl := fr₂.label + 2 + dispLen
        let trapLbl := slowLbl + 1
        let joinLbl := trapLbl + 1
        let disp := mkSetDispatch l arr t0 tVal tTag B.cold slowLbl joinLbl
          #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))] (fr₂.label + 2) (baseTmp + 5) (k0 :: ks)
        have hdispLen : disp.length = dispLen := by simp [disp, dispLen, mkSetDispatch_length]; omega
        have hjoinEq : joinLbl = fr₂.label + (8 + 4 * ks.length) := by
          dsimp only [joinLbl, trapLbl, slowLbl, dispLen, Lir.Label]; omega
        have hjbGet' : (inlineFuncWith l h F).blocks[joinLbl]? = some jb := by rwa [hjoinEq]
        have hcpNext' : ChunkPos l h F fr₁.label B (fr₁.pos + 1) joinLbl 0 := by rwa [hjoinEq]
        have hpreAt : ∀ k, k < 8 + 4 * ks.length →
            (inlineFuncWith l h F).blocks[fr₂.label + k]? =
              (([({ params, body := (Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray,
                    term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } : Lir.Block),
                  { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))],
                    term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨fr₂.label + 2, []⟩, cold := B.cold }] ++ disp ++
                [{ body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 4) [.v arr, idx, .v tVal]],
                   term := .jump ⟨joinLbl, [.v tRes]⟩, cold := true },
                 { body := #[], term := .trap, cold := true }]) : List Lir.Block)[k]? := by
          intro k hk; simpa [t0, tVal, t1, tTag, tRes, dispLen, slowLbl, trapLbl, joinLbl, disp] using hpre k hk
        have hb0 : (inlineFuncWith l h F).blocks[fr₂.label]? = some
            { params, body := (Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray,
              term := .br .tnz .w64 (.v arr) (.imm 1) ⟨trapLbl, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
          simpa using hpreAt 0 (by omega)
        have hb1 : (inlineFuncWith l h F).blocks[fr₂.label + 1]? = some
            { body := #[Lir.Stmt.assign t1 (.load .w64 .zero (cellAddr arr 8))],
              term := .br .uge .w64 (.v t0) (.v t1) ⟨trapLbl, []⟩ ⟨fr₂.label + 2, []⟩, cold := B.cold } := by
          simpa using hpreAt 1 (by omega)
        have hbSlow : (inlineFuncWith l h F).blocks[slowLbl]? = some
            { body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 4) [.v arr, idx, .v tVal]],
              term := .jump ⟨joinLbl, [.v tRes]⟩, cold := true } := by
          have h1 := hpreAt (2 + dispLen) (by dsimp only [dispLen]; omega)
          rw [show fr₂.label + (2 + dispLen) = slowLbl by dsimp only [slowLbl, dispLen, Lir.Label]; omega] at h1
          rw [List.getElem?_append_right (by simp [hdispLen]; omega)] at h1
          simpa [hdispLen, show 2 + dispLen - (dispLen + 1 + 1) = 0 by omega] using h1
        have hbTrap : (inlineFuncWith l h F).blocks[trapLbl]? = some { body := #[], term := .trap, cold := true } := by
          have h1 := hpreAt (2 + dispLen + 1) (by dsimp only [dispLen]; omega)
          rw [show fr₂.label + (2 + dispLen + 1) = trapLbl by dsimp only [trapLbl, slowLbl, dispLen, Lir.Label]; omega] at h1
          rw [List.getElem?_append_right (by simp [hdispLen]; omega)] at h1
          simpa [hdispLen, show 2 + dispLen + 1 - (dispLen + 1 + 1) = 1 by omega] using h1
        have hdispBlk : ∀ j, j < disp.length → (inlineFuncWith l h F).blocks[fr₂.label + 2 + j]? = disp[j]? := by
          intro j hj
          have h1 := hpreAt (2 + j) (by dsimp only [dispLen] at hdispLen; omega)
          rw [show fr₂.label + (2 + j) = fr₂.label + 2 + j by dsimp only [Lir.Label]; omega] at h1
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)] at h1
          simpa using h1
        let iUntag : Lir.Word := vIdx >>> 1
        let e0a := fr₂.env.insert t0 iUntag
        have hag0a : AgreeBelow (freshBase F) fr₁.env e0a := hagree.insert_ge hTmpGe iUntag
        have hvalE0a : val.eval e0a = some vVal := (hag0a.arg_eval hvalLt).symm.trans hval₁
        let e0 := e0a.insert tVal vVal
        have hag0 : AgreeBelow (freshBase F) fr₁.env e0 := hag0a.insert_ge (by dsimp only [Lir.VReg] at *; omega) vVal
        have harrE0 : e0[arr]? = some vArr := by rw [← hag0 arr harrLt]; exact harr₁
        have ht0E0 : e0[t0]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0a]
        have hb0S0 : (Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray[fr₂.pos]'(by simp [hInPos]) =
            .assign t0 (.bin .shr .w64 idx (.imm 1)) := by
          simp [hInPos, List.reverse_cons, List.append_assoc, List.getElem_append_right]
        have hb0S1 : (Lir.Stmt.assign tVal (.arg val) :: Lir.Stmt.assign t0 (.bin .shr .w64 idx (.imm 1)) :: acc).reverse.toArray[fr₂.pos + 1]'(by simp [hInPos]) =
            .assign tVal (.arg val) := by
          simp [hInPos, List.reverse_cons, List.append_assoc, List.getElem_append_right]
        have hinl0a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0a } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
          exact Lir.step_stmt hF' hb0 (by simp [hInPos]) hb0S0 rfl
            (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hidx₂]; simp [Lir.Arg.eval, Lir.BinOp.eval, X86.Encode.truncate64, e0a, iUntag, h63])
        have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0a } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt hF' hb0 (by simp [hInPos]) hb0S1 rfl
            (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hvalE0a]; simp [e0])
        let wEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 vIdx).insert 2 vVal
        let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 4, label := 0, pos := 0, env := wEnv }
        let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
        have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
            .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
          apply Lir.semStep_next.mpr
          exact Lir.step_call (vs := [vArr, vIdx, vVal]) hF hcp.hB hposLt hstmt
            (by simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil]; rw [hidx₁, hval₁]; simp [Lir.Arg.eval, harr₁])
            (by simp [Lir.enter, hr.wrapSet, wrapSetAdaptive, Lir.bindParams, wFr0, wEnv]; try rfl)
        have mkColdSync : ∀ (envS : Lir.Env),
            AgreeBelow (freshBase F) fr₁.env envS →
            envS[tVal]? = some vVal →
            Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0a } :: rest₂ } 0
              { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := envS } :: rest₂ } →
            MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
          intro envS hagS htValS htoSlow
          have harrS : envS[arr]? = some vArr := by rw [← hagS arr harrLt]; exact harr₁
          have hidxS : idx.eval envS = some vIdx := (hagS.arg_eval hidxLt).symm.trans hidx₁
          have hinlCall : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := envS } :: rest₂ } =
              .next { mem, ctx, stack := wFr0 :: { fr₂ with label := slowLbl, pos := 1, env := envS, dsts := [tRes] } :: rest₂ } true := by
            apply Lir.semStep_next.mpr
            exact Lir.step_call (vs := [vArr, vIdx, vVal]) (fr := { fr₂ with label := slowLbl, pos := 0, env := envS }) hF' hbSlow (by simp) rfl
              (by simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil]; rw [hidxS]; simp [Lir.Arg.eval, harrS, htValS])
              (by dsimp only [inl]; simp [Lir.enter, inlineProgramWith_wrapSet l hints raw hr, wrapSetAdaptive, Lir.bindParams, wFr0, wEnv]; try rfl)
          exact .sync hraw1 (.refl _) hinl0a (htoSlow.trans (.single hinlCall)) (by simp)
            ⟨rfl, rfl, .cons (.runtime (by dsimp only [wFr0, arrOpWrapperId, arrBase, Layout.init, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
              (.consColdRedirect hlt hfn hF rfl rfl (by dsimp only [tRes, Lir.VReg] at *; omega) ⟨rfl, rfl⟩ (by dsimp only [joinLbl, trapLbl, slowLbl, Lir.Label]; omega) hbSlow rfl rfl ⟨jb, hjbGet', hjbParams⟩ hcpNext' hagS hrest),
              fun _ _ h => by cases h; rfl⟩
        by_cases hodd : (vArr &&& 1) ≠ 0
        · have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br hr.wrapSet (wrapSetAdaptive_b0 (adaptiveFns l)) rfl rfl
              (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b1 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
          have hinl0c : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := trapLbl, pos := 0, env := e0 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 2, env := e0 }) hF' hb0 (by simp [hInPos]) rfl
              (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl)]
            simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(trapLbl ≤ fr₂.label))]
          exact .sameTrap (c₁ := 1) (by omega)
            (.charge hraw1 (.free hw0 (.final (by rw [Lir.semStep, Lir.step_trap hr.wrapSet (wrapSetAdaptive_b1 (adaptiveFns l)) rfl rfl]; exact .trap))))
            (.free hinl0a (.free hinl0b (.free hinl0c (.final (by rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := trapLbl, pos := 0, env := e0 }) hF' hbTrap rfl rfl]; exact .trap)))))
        · have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br hr.wrapSet (wrapSetAdaptive_b0 (adaptiveFns l)) rfl rfl
              (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b2 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
          let wEnv3 := wEnv.insert 3 iUntag
          have hwShr : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv3 } :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
            have hw1 : wEnv[1]? = some vIdx := by simp only [wEnv]; rw [Lir.env_insert_ne _ _ (by decide)]; simp
            exact Lir.step_stmt hr.wrapSet (wrapSetAdaptive_b2 (adaptiveFns l)) (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, wFr0, hw1, wEnv3, iUntag, h63])
          have haddrW2 : Lir.Addr.eval wEnv3 ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
            addr_cell wEnv3 ctx 0 vArr 8 (by simp only [wEnv3, wEnv, Lir.env_insert_get]; try rfl)
          cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
          | none =>
            have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv3 } :: c₁' :: rest₁ } = .stuck :=
              step_stmt_none hr.wrapSet (wrapSetAdaptive_b2 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW2, hsz])
            exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hraw1 (.free hw0 (.free hwShr (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
          | some sz =>
            let wEnv4 := wEnv3.insert 4 sz
            have hwSz : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv3 } :: c₁' :: rest₁ } =
                .next { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv4 } :: c₁' :: rest₁ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hr.wrapSet (wrapSetAdaptive_b2 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW2, hsz, wEnv4])
            let e1 := e0.insert t1 sz
            have hag1 : AgreeBelow (freshBase F) fr₁.env e1 := hag0.insert_ge (by dsimp only [Lir.VReg] at *; omega) sz
            have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
            have ht0E1 : e1[t0]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E0
            have htValE1 : e1[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
            have hinl0c : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 2, env := e0 }) hF' hb0 (by simp [hInPos]) rfl
                (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
              rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl)]
              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 1 ≤ fr₂.label))]
            have haddrE0 : Lir.Addr.eval e0 ctx (cellAddr arr 8) = some (vArr + Lir.dispWord 8) :=
              addr_cell e0 ctx arr vArr 8 harrE0
            have hinl1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false := by
              apply Lir.semStep_next.mpr
              exact Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrE0, hsz, e1])
            by_cases hib : Lir.Cond.holds .ult .w64 iUntag sz = true
            · have hugeF : Lir.Cond.holds .uge .w64 iUntag sz = false := by rw [cond_uge_iff_not_ult, hib]; rfl
              have hw2b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv4 } :: c₁' :: rest₁ } =
                  .next { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv4 } :: c₁' :: rest₁ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (va := iUntag) (vb := sz) hr.wrapSet (wrapSetAdaptive_b2 (adaptiveFns l)) (by simp) rfl
                  (by simp only [Lir.Arg.eval, wEnv4]; rw [Lir.env_insert_ne _ _ (by decide)]; simp [wEnv3])
                  (by simp [Lir.Arg.eval, wEnv4])]
                rw [hib]; simp only [↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b3 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
              have haddrW3 : Lir.Addr.eval wEnv4 ctx (cellAddr 0 2) = some (vArr + Lir.dispWord 2) :=
                addr_cell wEnv4 ctx 0 vArr 2 (by simp only [wEnv4, wEnv3, wEnv, Lir.env_insert_get]; try rfl)
              cases htag : Lir.loadWord mem .w16 .zero (vArr + Lir.dispWord 2) with
              | none =>
                have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv4 } :: c₁' :: rest₁ } = .stuck :=
                  step_stmt_none hr.wrapSet (wrapSetAdaptive_b3 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW3, htag])
                exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hraw1 (.free hw0 (.free hwShr (.free hwSz (.free hw2b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))
              | some vTag =>
                let wEnv5 := wEnv4.insert 5 vTag
                have hw3a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv4 } :: c₁' :: rest₁ } =
                    .next { mem, ctx, stack := { wFr0 with label := 3, pos := 1, env := wEnv5 } :: c₁' :: rest₁ } false := by
                  apply Lir.semStep_next.mpr
                  exact Lir.step_stmt hr.wrapSet (wrapSetAdaptive_b3 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW3, htag, wEnv5])
                have hrawTo3 : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 0
                    { mem, ctx, stack := { wFr0 with label := 3, pos := 1, env := wEnv5 } :: c₁' :: rest₁ } :=
                  .free hw0 (.free hwShr (.free hwSz (.free hw2b (.single hw3a))))
                have hblk2 : (inlineFuncWith l h F).blocks[fr₂.label + 2]? = some
                    { body := #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))],
                      term := .br .ne .w64 (.v tTag) (.imm k0.tagWord) ⟨fr₂.label + 2 + 4, []⟩ ⟨fr₂.label + 2 + 1, []⟩,
                      cold := B.cold } := by
                  have h2 := hdispBlk 0 (by rw [hdispLen]; dsimp only [dispLen]; omega)
                  cases k0 <;> simpa [disp, mkSetDispatch, mkSetKindBlocks] using h2
                have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl
                    (by simp [Lir.Arg.eval, ht0E1]; try rfl) (by simp [Lir.Arg.eval, e1]; try rfl)]
                  rw [hugeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hblk2 (by simp [Lir.bindParams]; try rfl)]
                  simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 2 ≤ fr₂.label + 1))]
                let e2 := e1.insert tTag vTag
                have hag2 : AgreeBelow (freshBase F) fr₁.env e2 := hag1.insert_ge (by dsimp only [Lir.VReg] at *; omega) vTag
                have ht0E2 : e2[t0]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E1
                have htValE2 : e2[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact htValE1
                have haddrE1 : Lir.Addr.eval e1 ctx (cellAddr arr 2) = some (vArr + Lir.dispWord 2) :=
                  addr_cell e1 ctx arr vArr 2 harrE1
                have hinl2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  exact Lir.step_stmt hF' hblk2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrE1, htag, e2])
                have hto2 : Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0a } :: rest₂ } 0
                    { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } :=
                  .free hinl0b (.free hinl0c (.free hinl1a (.free hinl1b (.single hinl2a))))
                have hw5_0 : wEnv5[0]? = some vArr := by simp only [wEnv5, wEnv4, wEnv3, wEnv, Lir.env_insert_get]; rfl
                have hw5_2 : wEnv5[2]? = some vVal := by simp only [wEnv5, wEnv4, wEnv3, wEnv, Lir.env_insert_get]; rfl
                have hw5_3 : wEnv5[3]? = some iUntag := by simp only [wEnv5, wEnv4, wEnv3, Lir.env_insert_get]; rfl
                have hw5_5 : wEnv5[5]? = some vTag := by simp [wEnv5]
                -- Inductive dispatch walk over `kList : List ArrKind`
                have hdispRun : ∀ (kList : List ArrKind) (pre : Array Lir.Stmt) (cur tmp : Nat) (env : Lir.Env),
                    (kList = [] → pre = #[]) →
                    cur + 4 * kList.length = slowLbl →
                    baseTmp + 5 ≤ tmp →
                    (∀ j, j < 4 * kList.length →
                      (inlineFuncWith l h F).blocks[cur + j]? = (mkSetDispatch l arr t0 tVal tTag B.cold slowLbl joinLbl pre cur tmp kList)[j]?) →
                    AgreeBelow (freshBase F) fr₁.env env →
                    env[t0]? = some iUntag →
                    env[tVal]? = some vVal →
                    env[tTag]? = some vTag →
                    Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0a } :: rest₂ } 0
                      { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } →
                    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
                  intro kList
                  induction kList with
                  | nil =>
                    intro pre cur tmp env hpreNil hcur _ _ hagE _ htValE _ hto
                    have hcurEq : cur = slowLbl := by omega
                    have hpreEq : pre = #[] := hpreNil rfl
                    subst hcurEq; subst hpreEq
                    exact mkColdSync env hagE htValE hto
                  | cons k rest ih =>
                    intro pre cur tmp env _ hcur htmpBase hblks hagE ht0E htValE htTagE hto
                    have htmpGe : freshBase F ≤ tmp := by omega
                    have hcur' : cur + 4 + 4 * rest.length = slowLbl := by simp only [List.length_cons] at hcur; omega
                    have hCheck : (inlineFuncWith l h F).blocks[cur]? = some
                        { body := pre, term := .br .ne .w64 (.v tTag) (.imm k.tagWord) ⟨cur + 4, []⟩ ⟨cur + 1, []⟩, cold := B.cold } := by
                      have h0 := hblks 0 (by simp)
                      cases k <;> simpa [mkSetDispatch, mkSetKindBlocks] using h0
                    have hNextBlk : ∃ nb, (inlineFuncWith l h F).blocks[cur + 4]? = some nb ∧ nb.params = [] := by
                      cases rest with
                      | nil =>
                        have : cur + 4 = slowLbl := by simp at hcur; omega
                        rw [this]; exact ⟨_, hbSlow, rfl⟩
                      | cons k2 rest2 =>
                        have h4 := hblks 4 (by simp)
                        rw [mkSetDispatch, List.getElem?_append_right (by cases k <;> simp [mkSetKindBlocks])] at h4
                        have hlen4 : (mkSetKindBlocks l arr t0 tVal tTag B.cold pre cur tmp (cur + 4) slowLbl joinLbl k).length = 4 := by
                          cases k <;> rfl
                        rw [hlen4, Nat.sub_self] at h4
                        cases k2 <;> (simp only [mkSetDispatch, mkSetKindBlocks, List.cons_append, List.getElem?_cons_zero] at h4; exact ⟨_, h4, rfl⟩)
                    have harrE : env[arr]? = some vArr := by rw [← hagE arr harrLt]; exact harr₁
                    by_cases hmatch : vTag = k.tagWord
                    · have hneF : Lir.Cond.holds .ne .w64 vTag k.tagWord = false := by
                        simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch]
                      cases k with
                      | u8 =>
                        have hChk : (inlineFuncWith l h F).blocks[cur + 1]? = some
                            { body := #[.assign tmp (.bin .and .w64 (.v tVal) (.imm maskNotU8))],
                              term := .br .ne .w64 (.v tmp) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩, cold := B.cold } := by
                          have h1 := hblks 1 (by simp; omega); simpa [mkSetDispatch, mkSetKindBlocks, ArrKind.fitMask] using h1
                        have hRc : (inlineFuncWith l h F).blocks[cur + 2]? = some
                            { body := #[.assign (tmp + 1) (.load .w32 .zero (cellAddr arr 4))],
                              term := .br .ne .w32 (.v (tmp + 1)) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩, cold := B.cold } := by
                          have h2 := hblks 2 (by simp; omega); simpa [mkSetDispatch, mkSetKindBlocks] using h2
                        have hStore : (inlineFuncWith l h F).blocks[cur + 3]? = some
                            { body := #[.assign (tmp + 2) (.bin .shr .w64 (.v tVal) (.imm 1)),
                                        .store .w8 (elemAddrK (.packed .w8) arr t0) (.v (tmp + 2))],
                              term := .jump ⟨joinLbl, [.v arr]⟩, cold := B.cold } := by
                          have h3 := hblks 3 (by simp; omega); simpa [mkSetDispatch, mkSetKindBlocks, ArrKind.width, ArrKind.toElemKind] using h3
                        have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hChk (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                        let vChk : Lir.Word := vVal &&& maskNotU8
                        let e3 := env.insert tmp vChk
                        have hag3 : AgreeBelow (freshBase F) fr₁.env e3 := hagE.insert_ge htmpGe vChk
                        have htVal3 : e3[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact htValE
                        have harr3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                        have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hChk (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htValE, e3, vChk])
                        by_cases hfit : Lir.Cond.holds .eq .w64 vChk 1 = true
                        · have hfitNeF : Lir.Cond.holds .ne .w64 vChk 1 = false := by rw [cond_ne_iff_not_eq, hfit]; rfl
                          have hu8 : Lir.Cond.holds .eq .w64 vTag tagU8Word = true := by
                            simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord]
                          have hw3b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 3, pos := 1, env := wEnv5 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := { wFr0 with label := 4, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br hr.wrapSet (wrapSetAdaptive_b3 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, hw5_5]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                            rw [hu8]; simp only [↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b4 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                          let wEnv6 := wEnv5.insert 6 vChk
                          have hw4a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 4, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := { wFr0 with label := 4, pos := 1, env := wEnv6 } :: c₁' :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            exact Lir.step_stmt hr.wrapSet (wrapSetAdaptive_b4 (adaptiveFns l)) (by simp) rfl rfl
                              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hw5_2, wEnv6, vChk])
                          have hw4b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 4, pos := 1, env := wEnv6 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := { wFr0 with label := 5, pos := 0, env := wEnv6 } :: c₁' :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br hr.wrapSet (wrapSetAdaptive_b4 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, wEnv6]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                            rw [hfit]; simp only [↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b5 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                          let vRaw : Lir.Word := vVal >>> 1
                          let wEnv7 := wEnv6.insert 7 vRaw
                          have hw5a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 5, pos := 0, env := wEnv6 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := { wFr0 with label := 5, pos := 1, env := wEnv7 } :: c₁' :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                            have hw6_2 : wEnv6[2]? = some vVal := by rw [Lir.env_insert_ne _ _ (by decide)]; exact hw5_2
                            exact Lir.step_stmt hr.wrapSet (wrapSetAdaptive_b5 (adaptiveFns l)) (by simp) rfl rfl
                              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hw6_2, wEnv7, vRaw, h63])
                          let sFr0 : Lir.Frame := { fn := (adaptiveFns l).u8.set, label := 0, pos := 0, env := ((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vRaw }
                          let wFr5 : Lir.Frame := { wFr0 with label := 5, pos := 2, env := wEnv7, dsts := [8] }
                          have hw5c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 5, pos := 1, env := wEnv7 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := sFr0 :: wFr5 :: c₁' :: rest₁ } true := by
                            apply Lir.semStep_next.mpr
                            have hw7_0 : wEnv7[0]? = some vArr := by rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; exact hw5_0
                            have hw7_3 : wEnv7[3]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; exact hw5_3
                            exact Lir.step_call (vs := [vArr, iUntag, vRaw]) hr.wrapSet (wrapSetAdaptive_b5 (adaptiveFns l)) (by simp) rfl
                              (by simp [Lir.evalArgs, Lir.Arg.eval, hw7_0, hw7_3, wEnv7]; try rfl)
                              (by simp [Lir.enter, adaptiveFns, hr.opsSetU8, Ops.set, Lir.bindParams, sFr0])
                          have hrawToSet : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 1
                              { mem, ctx, stack := sFr0 :: wFr5 :: c₁' :: rest₁ } :=
                            hrawTo3.trans (.free hw3b (.free hw4a (.free hw4b (.free hw5a (.single hw5c)))))
                          cases hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) with
                          | none =>
                            exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToSet
                              (opsSet_inBounds_rc_none hr.opsSetU8 hsz hib hrc)))
                          | some rc =>
                            have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hChk (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                              rw [hfitNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hRc (by simp [Lir.bindParams]; try rfl)]
                              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 2 ≤ cur + 1))]
                            let e4 := e3.insert (tmp + 1) rc
                            have hag4 : AgreeBelow (freshBase F) fr₁.env e4 := hag3.insert_ge (by dsimp only [Lir.VReg] at *; omega) rc
                            have htVal4 : e4[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact htVal3
                            have haddrRc3 : Lir.Addr.eval e3 ctx (cellAddr arr 4) = some (vArr + Lir.dispWord 4) :=
                              addr_cell e3 ctx arr vArr 4 harr3
                            have hs2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_stmt hF' hRc (by simp) rfl rfl
                                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRc3, hrc, e4])
                            by_cases huniq : Lir.Cond.holds .eq .w32 rc 0 = true
                            · have huniqNeF : Lir.Cond.holds .ne .w32 rc 0 = false := by rw [cond_ne_iff_not_eq, huniq]; rfl
                              rcases opsSet_packed_unique_cases (ctx := ctx) (rest := c₁' :: rest₁) (caller := wFr5) (rDst := 8) hr.opsSetU8 hsz hib hrc huniq rfl with hstk | ⟨mem', hwr, hstarS⟩
                              · exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToSet hstk))
                              · have hw5r : Lir.semStep raw { mem := mem', ctx, stack := { wFr5 with env := wEnv7.insert 8 vArr, dsts := [] } :: c₁' :: rest₁ } =
                                    .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_ret_caller hr.wrapSet (wrapSetAdaptive_b5 (adaptiveFns l)) (by simp [wFr5]) rfl
                                    (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [c₁', Lir.bindParams]; try rfl)
                                have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 1, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                  rw [huniqNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hStore (by simp [Lir.bindParams]; try rfl)]
                                  simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 3 ≤ cur + 2))]
                                let e5 := e4.insert (tmp + 2) vRaw
                                have hag5 : AgreeBelow (freshBase F) fr₁.env e5 := hag4.insert_ge (by dsimp only [Lir.VReg] at *; omega) vRaw
                                have harr5 : e5[arr]? = some vArr := by rw [← hag5 arr harrLt]; exact harr₁
                                have ht05 : e5[t0]? = some iUntag := by
                                  rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E
                                have hs3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 1, env := e5 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                                  exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htVal4, e5, vRaw, h63])
                                have haddrElem5 := elemAddrK_eval (.packed .w8) e5 ctx arr t0 vArr iUntag harr5 ht05
                                have hs3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 1, env := e5 } :: rest₂ } =
                                    .next { mem := mem', ctx, stack := { fr₂ with label := cur + 3, pos := 2, env := e5 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                    (by simp [Lir.Stmt.exec, haddrElem5, Lir.Arg.eval, e5, hwr])
                                have hs3j : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := cur + 3, pos := 2, env := e5 } :: rest₂ } =
                                    .next { mem := mem', ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e5.insert dst vArr } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  rw [step_jump_ok (fr := { fr₂ with label := cur + 3, pos := 2, env := e5 }) (vals := [vArr]) (ρ' := e5.insert dst vArr) hF' hStore (by simp) rfl
                                    (by simp [Lir.evalArgs, Lir.Arg.eval, harr5]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                                  simp [decide_eq_false (by dsimp only [joinLbl, trapLbl, slowLbl, Lir.Label] at hcur' ⊢; omega : ¬(joinLbl ≤ cur + 3))]
                                exact .sync hraw1 (hrawToSet.trans (hstarS.trans (.single hw5r))) hinl0a
                                  (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2 (.free hbr2 (.free hs3a (.free hs3b (.single hs3j))))))))) (by simp)
                                  ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag5.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                            · have huniqNeT : Lir.Cond.holds .ne .w32 rc 0 = true := by
                                rw [cond_ne_iff_not_eq]; simp [huniq]
                              have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } =
                                  .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e4 } :: rest₂ } false := by
                                apply Lir.semStep_next.mpr
                                rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 1, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                rw [huniqNeT]; simp only [↓reduceIte]
                                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                                simp [decide_eq_false (by dsimp only [slowLbl, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 2))]
                              exact mkColdSync e4 hag4 htVal4 (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2 (.single hbr2))))))
                        · have hfitNeT : Lir.Cond.holds .ne .w64 vChk 1 = true := by
                            rw [cond_ne_iff_not_eq]; simp [hfit]
                          have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                              .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e3 } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hChk (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                            rw [hfitNeT]; simp only [↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                            simp [decide_eq_false (by dsimp only [slowLbl, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 1))]
                          exact mkColdSync e3 hag3 htVal3 (hto.trans (.free hbr (.free hs1 (.single hbr1))))
                      | u32 =>
                        have hChk : (inlineFuncWith l h F).blocks[cur + 1]? = some
                            { body := #[.assign tmp (.bin .and .w64 (.v tVal) (.imm maskNotU32))],
                              term := .br .ne .w64 (.v tmp) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩, cold := B.cold } := by
                          have h1 := hblks 1 (by simp; omega); simpa [mkSetDispatch, mkSetKindBlocks, ArrKind.fitMask] using h1
                        have hRc : (inlineFuncWith l h F).blocks[cur + 2]? = some
                            { body := #[.assign (tmp + 1) (.load .w32 .zero (cellAddr arr 4))],
                              term := .br .ne .w32 (.v (tmp + 1)) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩, cold := B.cold } := by
                          have h2 := hblks 2 (by simp; omega); simpa [mkSetDispatch, mkSetKindBlocks] using h2
                        have hStore : (inlineFuncWith l h F).blocks[cur + 3]? = some
                            { body := #[.assign (tmp + 2) (.bin .shr .w64 (.v tVal) (.imm 1)),
                                        .store .w32 (elemAddrK (.packed .w32) arr t0) (.v (tmp + 2))],
                              term := .jump ⟨joinLbl, [.v arr]⟩, cold := B.cold } := by
                          have h3 := hblks 3 (by simp; omega); simpa [mkSetDispatch, mkSetKindBlocks, ArrKind.width, ArrKind.toElemKind] using h3
                        have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hChk (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                        let vChk : Lir.Word := vVal &&& maskNotU32
                        let e3 := env.insert tmp vChk
                        have hag3 : AgreeBelow (freshBase F) fr₁.env e3 := hagE.insert_ge htmpGe vChk
                        have htVal3 : e3[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact htValE
                        have harr3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                        have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_stmt hF' hChk (by simp) rfl rfl
                            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htValE, e3, vChk])
                        by_cases hfit : Lir.Cond.holds .eq .w64 vChk 1 = true
                        · have hfitNeF : Lir.Cond.holds .ne .w64 vChk 1 = false := by rw [cond_ne_iff_not_eq, hfit]; rfl
                          have hu8F : Lir.Cond.holds .eq .w64 vTag tagU8Word = false := by
                            simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord, tag_u8_ne_u32.symm]
                          have hu32 : Lir.Cond.holds .eq .w64 vTag tagU32Word = true := by
                            simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord]
                          have hw3b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 3, pos := 1, env := wEnv5 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := { wFr0 with label := 9, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br hr.wrapSet (wrapSetAdaptive_b3 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, hw5_5]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                            rw [hu8F]; simp only [Bool.false_eq_true, ↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b9 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                          have hw9b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 9, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := { wFr0 with label := 10, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br hr.wrapSet (wrapSetAdaptive_b9 (adaptiveFns l)) rfl rfl (by simp [Lir.Arg.eval, hw5_5]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                            rw [hu32]; simp only [↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b10 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                          let wEnv13 := wEnv5.insert 13 vChk
                          have hw10a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 10, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := { wFr0 with label := 10, pos := 1, env := wEnv13 } :: c₁' :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            exact Lir.step_stmt hr.wrapSet (wrapSetAdaptive_b10 (adaptiveFns l)) (by simp) rfl rfl
                              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hw5_2, wEnv13, vChk])
                          have hw10b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 10, pos := 1, env := wEnv13 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := { wFr0 with label := 11, pos := 0, env := wEnv13 } :: c₁' :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br hr.wrapSet (wrapSetAdaptive_b10 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, wEnv13]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                            rw [hfit]; simp only [↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b11 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                          let vRaw : Lir.Word := vVal >>> 1
                          let wEnv14 := wEnv13.insert 14 vRaw
                          have hw11a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 11, pos := 0, env := wEnv13 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := { wFr0 with label := 11, pos := 1, env := wEnv14 } :: c₁' :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                            have hw13_2 : wEnv13[2]? = some vVal := by rw [Lir.env_insert_ne _ _ (by decide)]; exact hw5_2
                            exact Lir.step_stmt hr.wrapSet (wrapSetAdaptive_b11 (adaptiveFns l)) (by simp) rfl rfl
                              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hw13_2, wEnv14, vRaw, h63])
                          let sFr0 : Lir.Frame := { fn := (adaptiveFns l).u32.set, label := 0, pos := 0, env := ((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vRaw }
                          let wFr11 : Lir.Frame := { wFr0 with label := 11, pos := 2, env := wEnv14, dsts := [15] }
                          have hw11c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 11, pos := 1, env := wEnv14 } :: c₁' :: rest₁ } =
                              .next { mem, ctx, stack := sFr0 :: wFr11 :: c₁' :: rest₁ } true := by
                            apply Lir.semStep_next.mpr
                            have hw14_0 : wEnv14[0]? = some vArr := by rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; exact hw5_0
                            have hw14_3 : wEnv14[3]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; exact hw5_3
                            exact Lir.step_call (vs := [vArr, iUntag, vRaw]) hr.wrapSet (wrapSetAdaptive_b11 (adaptiveFns l)) (by simp) rfl
                              (by simp [Lir.evalArgs, Lir.Arg.eval, hw14_0, hw14_3, wEnv14]; try rfl)
                              (by simp [Lir.enter, adaptiveFns, hr.opsSetU32, Ops.set, Lir.bindParams, sFr0])
                          have hrawToSet : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 1
                              { mem, ctx, stack := sFr0 :: wFr11 :: c₁' :: rest₁ } :=
                            hrawTo3.trans (.free hw3b (.free hw9b (.free hw10a (.free hw10b (.free hw11a (.single hw11c))))))
                          cases hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) with
                          | none =>
                            exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToSet
                              (opsSet_inBounds_rc_none hr.opsSetU32 hsz hib hrc)))
                          | some rc =>
                            have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hChk (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                              rw [hfitNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hRc (by simp [Lir.bindParams]; try rfl)]
                              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 2 ≤ cur + 1))]
                            let e4 := e3.insert (tmp + 1) rc
                            have hag4 : AgreeBelow (freshBase F) fr₁.env e4 := hag3.insert_ge (by dsimp only [Lir.VReg] at *; omega) rc
                            have htVal4 : e4[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact htVal3
                            have haddrRc3 : Lir.Addr.eval e3 ctx (cellAddr arr 4) = some (vArr + Lir.dispWord 4) :=
                              addr_cell e3 ctx arr vArr 4 harr3
                            have hs2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_stmt hF' hRc (by simp) rfl rfl
                                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRc3, hrc, e4])
                            by_cases huniq : Lir.Cond.holds .eq .w32 rc 0 = true
                            · have huniqNeF : Lir.Cond.holds .ne .w32 rc 0 = false := by rw [cond_ne_iff_not_eq, huniq]; rfl
                              rcases opsSet_packed_unique_cases (ctx := ctx) (rest := c₁' :: rest₁) (caller := wFr11) (rDst := 15) hr.opsSetU32 hsz hib hrc huniq rfl with hstk | ⟨mem', hwr, hstarS⟩
                              · exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToSet hstk))
                              · have hw11r : Lir.semStep raw { mem := mem', ctx, stack := { wFr11 with env := wEnv14.insert 15 vArr, dsts := [] } :: c₁' :: rest₁ } =
                                    .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_ret_caller hr.wrapSet (wrapSetAdaptive_b11 (adaptiveFns l)) (by simp [wFr11]) rfl
                                    (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [c₁', Lir.bindParams]; try rfl)
                                have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 1, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                  rw [huniqNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hStore (by simp [Lir.bindParams]; try rfl)]
                                  simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 3 ≤ cur + 2))]
                                let e5 := e4.insert (tmp + 2) vRaw
                                have hag5 : AgreeBelow (freshBase F) fr₁.env e5 := hag4.insert_ge (by dsimp only [Lir.VReg] at *; omega) vRaw
                                have harr5 : e5[arr]? = some vArr := by rw [← hag5 arr harrLt]; exact harr₁
                                have ht05 : e5[t0]? = some iUntag := by
                                  rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E
                                have hs3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 1, env := e5 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                                  exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htVal4, e5, vRaw, h63])
                                have haddrElem5 := elemAddrK_eval (.packed .w32) e5 ctx arr t0 vArr iUntag harr5 ht05
                                have hs3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 1, env := e5 } :: rest₂ } =
                                    .next { mem := mem', ctx, stack := { fr₂ with label := cur + 3, pos := 2, env := e5 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                    (by simp [Lir.Stmt.exec, haddrElem5, Lir.Arg.eval, e5, hwr])
                                have hs3j : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := cur + 3, pos := 2, env := e5 } :: rest₂ } =
                                    .next { mem := mem', ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e5.insert dst vArr } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  rw [step_jump_ok (fr := { fr₂ with label := cur + 3, pos := 2, env := e5 }) (vals := [vArr]) (ρ' := e5.insert dst vArr) hF' hStore (by simp) rfl
                                    (by simp [Lir.evalArgs, Lir.Arg.eval, harr5]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                                  simp [decide_eq_false (by dsimp only [joinLbl, trapLbl, slowLbl, Lir.Label] at hcur' ⊢; omega : ¬(joinLbl ≤ cur + 3))]
                                exact .sync hraw1 (hrawToSet.trans (hstarS.trans (.single hw11r))) hinl0a
                                  (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2 (.free hbr2 (.free hs3a (.free hs3b (.single hs3j))))))))) (by simp)
                                  ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag5.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                            · have huniqNeT : Lir.Cond.holds .ne .w32 rc 0 = true := by
                                rw [cond_ne_iff_not_eq]; simp [huniq]
                              have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } =
                                  .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e4 } :: rest₂ } false := by
                                apply Lir.semStep_next.mpr
                                rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 1, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                rw [huniqNeT]; simp only [↓reduceIte]
                                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                                simp [decide_eq_false (by dsimp only [slowLbl, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 2))]
                              exact mkColdSync e4 hag4 htVal4 (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2 (.single hbr2))))))
                        · have hfitNeT : Lir.Cond.holds .ne .w64 vChk 1 = true := by
                            rw [cond_ne_iff_not_eq]; simp [hfit]
                          have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                              .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e3 } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hChk (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                            rw [hfitNeT]; simp only [↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                            simp [decide_eq_false (by dsimp only [slowLbl, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 1))]
                          exact mkColdSync e3 hag3 htVal3 (hto.trans (.free hbr (.free hs1 (.single hbr1))))
                      | boxed =>
                        have hRc : (inlineFuncWith l h F).blocks[cur + 1]? = some
                            { body := #[.assign tmp (.load .w32 .zero (cellAddr arr 4))],
                              term := .br .ne .w32 (.v tmp) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩, cold := B.cold } := by
                          have h1 := hblks 1 (by simp; omega); simpa [mkSetDispatch, mkSetKindBlocks] using h1
                        have hStore : (inlineFuncWith l h F).blocks[cur + 2]? = some
                            { body := #[.assign (tmp + 1) (.load .w64 .zero (elemAddr arr t0)),
                                        .store .w64 (elemAddr arr t0) (.v tVal)],
                              term := .br .tnz .w64 (.v (tmp + 1)) (.imm 1) ⟨joinLbl, [.v arr]⟩ ⟨cur + 3, []⟩, cold := B.cold } := by
                          have h2 := hblks 2 (by simp; omega); simpa [mkSetDispatch, mkSetKindBlocks] using h2
                        have hDec : (inlineFuncWith l h F).blocks[cur + 3]? = some
                            { body := #[.call [] l.decProc [.v (tmp + 1)]],
                              term := .jump ⟨joinLbl, [.v arr]⟩, cold := true } := by
                          have h3 := hblks 3 (by simp; omega); simpa [mkSetDispatch, mkSetKindBlocks] using h3
                        have hu8F : Lir.Cond.holds .eq .w64 vTag tagU8Word = false := by
                          simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord, tag_boxed_ne_u8]
                        have hu32F : Lir.Cond.holds .eq .w64 vTag tagU32Word = false := by
                          simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord, tag_boxed_ne_u32]
                        have hw3b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 3, pos := 1, env := wEnv5 } :: c₁' :: rest₁ } =
                            .next { mem, ctx, stack := { wFr0 with label := 9, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br hr.wrapSet (wrapSetAdaptive_b3 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, hw5_5]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hu8F]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b9 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                        have hw9b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 9, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } =
                            .next { mem, ctx, stack := { wFr0 with label := 13, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br hr.wrapSet (wrapSetAdaptive_b9 (adaptiveFns l)) rfl rfl (by simp [Lir.Arg.eval, hw5_5]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [hu32F]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b13 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                        let sFr0 : Lir.Frame := { fn := (adaptiveFns l).boxed.set, label := 0, pos := 0, env := ((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vVal }
                        let wFr13 : Lir.Frame := { wFr0 with label := 13, pos := 1, env := wEnv5, dsts := [17, 18] }
                        have hw13c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 13, pos := 0, env := wEnv5 } :: c₁' :: rest₁ } =
                            .next { mem, ctx, stack := sFr0 :: wFr13 :: c₁' :: rest₁ } true := by
                          apply Lir.semStep_next.mpr
                          exact Lir.step_call (vs := [vArr, iUntag, vVal]) hr.wrapSet (wrapSetAdaptive_b13 (adaptiveFns l)) (by simp) rfl
                            (by simp [Lir.evalArgs, Lir.Arg.eval, hw5_0, hw5_3, hw5_2]; try rfl)
                            (by simp [Lir.enter, adaptiveFns, hr.opsSet, Ops.set, Lir.bindParams, sFr0])
                        have hrawToSet : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 1
                            { mem, ctx, stack := sFr0 :: wFr13 :: c₁' :: rest₁ } :=
                          hrawTo3.trans (.free hw3b (.free hw9b (.single hw13c)))
                        cases hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) with
                        | none =>
                          exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToSet
                            (opsSet_inBounds_rc_none hr.opsSet hsz hib hrc)))
                        | some rc =>
                          have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                              .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                            rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hRc (by simp [Lir.bindParams]; try rfl)]
                            simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                          let e3 := env.insert tmp rc
                          have hag3 : AgreeBelow (freshBase F) fr₁.env e3 := hagE.insert_ge htmpGe rc
                          have htVal3 : e3[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact htValE
                          have harr3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                          have ht03 : e3[t0]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E
                          have haddrRcE : Lir.Addr.eval env ctx (cellAddr arr 4) = some (vArr + Lir.dispWord 4) :=
                            addr_cell env ctx arr vArr 4 harrE
                          have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                              .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            exact Lir.step_stmt hF' hRc (by simp) rfl rfl
                              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRcE, hrc, e3])
                          by_cases huniq : Lir.Cond.holds .eq .w32 rc 0 = true
                          · have huniqNeF : Lir.Cond.holds .ne .w32 rc 0 = false := by rw [cond_ne_iff_not_eq, huniq]; rfl
                            have hb2Star := opsSet_inBounds_unique_to_b2 (ctx := ctx) (vElem := vVal) (caller := wFr13) (rest := c₁' :: rest₁)
                              hr.opsSet hsz hib hrc huniq
                            let sEnv2 : Lir.Env := ((((({} : Lir.Env).insert 0 vArr).insert 1 iUntag).insert 2 vVal).insert 3 sz).insert 4 rc
                            let sFr2 : Lir.Frame := { fn := (adaptiveFns l).boxed.set, label := 2, pos := 0, env := sEnv2 }
                            have hs2_0 : sEnv2[0]? = some vArr := by
                              simp only [sEnv2]; rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; simp
                            have hs2_1 : sEnv2[1]? = some iUntag := by
                              simp only [sEnv2]; rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; simp
                            have hs2_2 : sEnv2[2]? = some vVal := by
                              simp only [sEnv2]; rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; simp
                            have haddrElem : Lir.Addr.eval sEnv2 ctx (Ops.elemAt .boxed 0 1) = some (vArr + iUntag * ElemKind.boxed.scale.word + 24) :=
                              opsElemAtK_eval .boxed sEnv2 ctx 0 1 vArr iUntag hs2_0 hs2_1
                            cases hold : Lir.loadWord mem .w64 .zero (vArr + iUntag * ElemKind.boxed.scale.word + 24) with
                            | none =>
                              have hstk : Lir.step raw { mem, ctx, stack := sFr2 :: wFr13 :: c₁' :: rest₁ } = .stuck :=
                                step_stmt_none hr.opsSet (opsSet_b2 _ .boxed) (by simp [sFr2]) rfl rfl
                                  (by simp [ElemKind.width, Lir.Stmt.exec, Lir.Rhs.eval, sFr2, haddrElem, hold])
                              have hfin : Sem.Final (Lir.semStep raw { mem, ctx, stack := sFr2 :: wFr13 :: c₁' :: rest₁ }) .stuck := by
                                rw [Lir.semStep, hstk]; exact .stuck
                              have hstarAll : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 1
                                  { mem, ctx, stack := sFr2 :: wFr13 :: c₁' :: rest₁ } := by
                                simpa [sFr2, adaptiveFns] using hrawToSet.trans hb2Star
                              exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hstarAll (.final (k := 0) hfin)))
                            | some vOld =>
                              let sEnv3 := sEnv2.insert 5 vOld
                              have hs2a : Lir.semStep raw { mem, ctx, stack := sFr2 :: wFr13 :: c₁' :: rest₁ } =
                                  .next { mem, ctx, stack := { sFr2 with pos := 1, env := sEnv3 } :: wFr13 :: c₁' :: rest₁ } false := by
                                apply Lir.semStep_next.mpr
                                exact Lir.step_stmt hr.opsSet (opsSet_b2 _ .boxed) (by simp [sFr2]) rfl rfl
                                  (by simp [ElemKind.width, Lir.Stmt.exec, Lir.Rhs.eval, sFr2, haddrElem, hold, sEnv3])
                              have hsEnv3_0 : sEnv3[0]? = some vArr := by rw [Lir.env_insert_ne _ _ (by decide)]; exact hs2_0
                              have hsEnv3_1 : sEnv3[1]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by decide)]; exact hs2_1
                              have hsEnv3_2 : sEnv3[2]? = some vVal := by rw [Lir.env_insert_ne _ _ (by decide)]; exact hs2_2
                              have haddrElem3 : Lir.Addr.eval sEnv3 ctx (Ops.elemAt .boxed 0 1) = some (vArr + iUntag * ElemKind.boxed.scale.word + 24) :=
                                opsElemAtK_eval .boxed sEnv3 ctx 0 1 vArr iUntag hsEnv3_0 hsEnv3_1
                              cases hwr : mem.write? .w64 (vArr + iUntag * ElemKind.boxed.scale.word + 24) vVal with
                              | error _ =>
                                have hstk : Lir.step raw { mem, ctx, stack := { sFr2 with pos := 1, env := sEnv3 } :: wFr13 :: c₁' :: rest₁ } = .stuck :=
                                  step_stmt_none hr.opsSet (opsSet_b2 _ .boxed) (by simp) rfl rfl
                                    (by simp [ElemKind.width, Lir.Stmt.exec, haddrElem3, Lir.Arg.eval, hsEnv3_2, hwr])
                                have hfin : Sem.Final (Lir.semStep raw { mem, ctx, stack := { sFr2 with pos := 1, env := sEnv3 } :: wFr13 :: c₁' :: rest₁ }) .stuck := by
                                  rw [Lir.semStep, hstk]; exact .stuck
                                have hstarAll : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 1
                                    { mem, ctx, stack := { sFr2 with pos := 1, env := sEnv3 } :: wFr13 :: c₁' :: rest₁ } := by
                                  simpa [sFr2, adaptiveFns] using (hrawToSet.trans hb2Star).trans (.single hs2a)
                                exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hstarAll (.final (k := 0) hfin)))
                              | ok mem' =>
                                have hs2b : Lir.semStep raw { mem, ctx, stack := { sFr2 with pos := 1, env := sEnv3 } :: wFr13 :: c₁' :: rest₁ } =
                                    .next { mem := mem', ctx, stack := { sFr2 with pos := 2, env := sEnv3 } :: wFr13 :: c₁' :: rest₁ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_stmt hr.opsSet (opsSet_b2 _ .boxed) (by simp) rfl rfl
                                    (by simp [ElemKind.width, Lir.Stmt.exec, haddrElem3, Lir.Arg.eval, hsEnv3_2, hwr])
                                let wEnv13' := (wEnv5.insert 17 vArr).insert 18 vOld
                                have hs2r : Lir.semStep raw { mem := mem', ctx, stack := { sFr2 with pos := 2, env := sEnv3 } :: wFr13 :: c₁' :: rest₁ } =
                                    .next { mem := mem', ctx, stack := { wFr13 with env := wEnv13', dsts := [] } :: c₁' :: rest₁ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_ret_caller hr.opsSet (opsSet_b2 _ .boxed) (by simp) rfl
                                    (by simp [Ops.results, ElemKind.isBoxed, Lir.evalArgs, Lir.Arg.eval, hsEnv3_0, sEnv3]; try rfl)
                                    (by simp [wFr13, Lir.bindParams, wEnv13']; try rfl)
                                let dFr0 : Lir.Frame := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 vOld }
                                let wFr13d : Lir.Frame := { wFr13 with pos := 2, env := wEnv13', dsts := [] }
                                have hw13d : Lir.semStep raw { mem := mem', ctx, stack := { wFr13 with env := wEnv13', dsts := [] } :: c₁' :: rest₁ } =
                                    .next { mem := mem', ctx, stack := dFr0 :: wFr13d :: c₁' :: rest₁ } true := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_call (vs := [vOld]) hr.wrapSet (wrapSetAdaptive_b13 (adaptiveFns l)) (by simp [wFr13]) rfl
                                    (by simp [Lir.evalArgs, Lir.Arg.eval, wEnv13']; try rfl)
                                    (by simp [Lir.enter, adaptiveFns, wrapperFns, ArrayNative.opsFns, hr.decProc, Rt.Rc.Gen.decArr, Lir.bindParams, dFr0])
                                have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                  rw [huniqNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hStore (by simp [Lir.bindParams]; try rfl)]
                                  simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 2 ≤ cur + 1))]
                                let e4 := e3.insert (tmp + 1) vOld
                                have hag4 : AgreeBelow (freshBase F) fr₁.env e4 := hag3.insert_ge (by dsimp only [Lir.VReg] at *; omega) vOld
                                have harr4 : e4[arr]? = some vArr := by rw [← hag4 arr harrLt]; exact harr₁
                                have ht04 : e4[t0]? = some iUntag := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht03
                                have htVal4 : e4[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact htVal3
                                have haddrE3 := elemAddr_eval e3 ctx arr t0 vArr iUntag harr3 ht03
                                have hs2a' : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } =
                                    .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrE3, ElemKind.scale, X86.Scale.word, e4] at hold ⊢; simp [hold])
                                have haddrE4 := elemAddr_eval e4 ctx arr t0 vArr iUntag harr4 ht04
                                have hs2b' : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4 } :: rest₂ } =
                                    .next { mem := mem', ctx, stack := { fr₂ with label := cur + 2, pos := 2, env := e4 } :: rest₂ } false := by
                                  apply Lir.semStep_next.mpr
                                  exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                    (by simp [Lir.Stmt.exec, haddrE4, Lir.Arg.eval, htVal4, ElemKind.scale, X86.Scale.word] at hwr ⊢; simp [hwr])
                                have hw13_17 : wEnv13'[17]? = some vArr := by simp only [wEnv13']; rw [Lir.env_insert_ne _ _ (by decide)]; simp
                                by_cases holdOdd : Lir.Cond.holds .tnz .w64 vOld 1 = true
                                · have hdecStar := decArr_imm_star hr (mem := mem') (ctx := ctx) (v := vOld)
                                    (caller := wFr13d) (rest := c₁' :: rest₁) (by rwa [cond_tnz_one, decide_eq_true_eq] at holdOdd) rfl
                                  have hw13r : Lir.semStep raw { mem := mem', ctx, stack := wFr13d :: c₁' :: rest₁ } =
                                      .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false := by
                                    apply Lir.semStep_next.mpr
                                    exact Lir.step_ret_caller (vals := [vArr]) hr.wrapSet (wrapSetAdaptive_b13 (adaptiveFns l)) (by simp [wFr13d]) rfl
                                      (by simp [Lir.evalArgs, Lir.Arg.eval, wFr13d, hw13_17])
                                      (by simp [c₁', Lir.bindParams]; try rfl)
                                  have hbr2 : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := cur + 2, pos := 2, env := e4 } :: rest₂ } =
                                      .next { mem := mem', ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e4.insert dst vArr } :: rest₂ } false := by
                                    apply Lir.semStep_next.mpr
                                    rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 2, env := e4 }) hF' hStore (by simp) rfl
                                      (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                    rw [holdOdd]; simp only [↓reduceIte]
                                    rw [Lir.takeEdge_ok (vals := [vArr]) (by simp [Lir.evalArgs, Lir.Arg.eval, harr4]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                                    simp [decide_eq_false (by dsimp only [joinLbl, trapLbl, slowLbl, Lir.Label] at hcur' ⊢; omega : ¬(joinLbl ≤ cur + 2))]
                                  exact .sync hraw1 (((hrawToSet.trans hb2Star).trans (.free hs2a (.free hs2b (.free hs2r (.charge hw13d (hdecStar.trans (.single hw13r))))))))
                                    hinl0a (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2a' (.free hs2b' (.single hbr2))))))) (by simp)
                                    ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag4.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                                · have holdOddF : Lir.Cond.holds .tnz .w64 vOld 1 = false := by simpa using holdOdd
                                  have hbr2 : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := cur + 2, pos := 2, env := e4 } :: rest₂ } =
                                      .next { mem := mem', ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } false := by
                                    apply Lir.semStep_next.mpr
                                    rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 2, env := e4 }) hF' hStore (by simp) rfl
                                      (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                                    rw [holdOddF]; simp only [Bool.false_eq_true, ↓reduceIte]
                                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hDec (by simp [Lir.bindParams]; try rfl)]
                                    simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 3 ≤ cur + 2))]
                                  have hcallD : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } =
                                      .next { mem := mem', ctx, stack := dFr0 :: { fr₂ with label := cur + 3, pos := 1, env := e4, dsts := [] } :: rest₂ } true := by
                                    apply Lir.semStep_next.mpr
                                    exact Lir.step_call (fr := { fr₂ with label := cur + 3, pos := 0, env := e4 }) (vs := [vOld]) hF' hDec (by simp) rfl
                                      (by simp [Lir.evalArgs, Lir.Arg.eval, e4])
                                      (by dsimp only [inl]; simp [Lir.enter, inlineProgramWith_decProc l hints raw hr, Rt.Rc.Gen.decArr, Lir.bindParams, dFr0])
                                  exact .sync hraw1 (((hrawToSet.trans hb2Star).trans (.free hs2a (.free hs2b (.free hs2r (.single hw13d))))))
                                    hinl0a (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2a' (.free hs2b' (.free hbr2 (.single hcallD)))))))) (by simp)
                                    ⟨rfl, rfl, .cons (.runtime (by dsimp only [dFr0, Layout.decProc, Layout.incProc]; omega))
                                      (.consArrSetDec ⟨rfl, rfl, rfl, rfl, hw13_17⟩
                                        hlt hfn hF rfl rfl ⟨rfl, rfl⟩ (by dsimp only [joinLbl, trapLbl, slowLbl, Lir.Label] at hcur' ⊢; omega) hDec harr4 ⟨jb, hjbGet', hjbParams⟩ hcpNext' hag4 hrest),
                                      fun _ _ h => by cases h; rfl⟩
                          · have huniqNeT : Lir.Cond.holds .ne .w32 rc 0 = true := by
                              rw [cond_ne_iff_not_eq]; simp [huniq]
                            have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e3 } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                              rw [huniqNeT]; simp only [↓reduceIte]
                              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                              simp [decide_eq_false (by dsimp only [slowLbl, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 1))]
                            exact mkColdSync e3 hag3 htVal3 (hto.trans (.free hbr (.free hs1 (.single hbr1))))
                    · have hneT : Lir.Cond.holds .ne .w64 vTag k.tagWord = true := by
                        simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch]
                      obtain ⟨nb, hnb, hnbP⟩ := hNextBlk
                      have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 0, env } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                        rw [hneT]; simp only [↓reduceIte]
                        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hnb (by simp [hnbP, Lir.bindParams]; try rfl)]
                        simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 4 ≤ cur))]
                      have hblks' : ∀ j, j < 4 * rest.length →
                          (inlineFuncWith l h F).blocks[cur + 4 + j]? =
                            (mkSetDispatch l arr t0 tVal tTag B.cold slowLbl joinLbl #[] (cur + 4) (tmp + 3) rest)[j]? := by
                        intro j hj
                        have h4 := hblks (4 + j) (by simp; omega)
                        rw [show cur + (4 + j) = cur + 4 + j by omega] at h4
                        have hlen4 : (mkSetKindBlocks l arr t0 tVal tTag B.cold pre cur tmp (cur + 4) slowLbl joinLbl k).length = 4 := by
                          cases k <;> rfl
                        rw [mkSetDispatch, List.getElem?_append_right (by omega), hlen4, Nat.add_sub_cancel_left] at h4
                        exact h4
                      exact ih #[] (cur + 4) (tmp + 3) env (fun _ => rfl) (by simp at hcur; omega) (by omega)
                        hblks' hagE ht0E htValE htTagE (hto.trans (.single hbr))
                exact hdispRun (k0 :: ks) #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))] (fr₂.label + 2) (baseTmp + 5) e2
                  (fun h => by cases h) (by dsimp only [slowLbl, dispLen, Lir.Label]; simp; omega) (by omega)
                  (fun j hj => hdispBlk j (by rw [hdispLen]; dsimp only [dispLen]; simp at hj; omega)) hag2 ht0E2 htValE2 (by simp [e2]) hto2
            · have hibF : Lir.Cond.holds .ult .w64 iUntag sz = false := by simpa using hib
              have hugeT : Lir.Cond.holds .uge .w64 iUntag sz = true := by rw [cond_uge_iff_not_ult, hibF]; rfl
              have hw2b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv4 } :: c₁' :: rest₁ } =
                  .next { mem, ctx, stack := { wFr0 with label := 1, pos := 0, env := wEnv4 } :: c₁' :: rest₁ } true := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (va := iUntag) (vb := sz) hr.wrapSet (wrapSetAdaptive_b2 (adaptiveFns l)) (by simp) rfl
                  (by simp only [Lir.Arg.eval, wEnv4]; rw [Lir.env_insert_ne _ _ (by decide)]; simp [wEnv3])
                  (by simp [Lir.Arg.eval, wEnv4])]
                rw [hibF]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapSetAdaptive_b1 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
              have hinl1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := trapLbl, pos := 0, env := e1 } :: rest₂ } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_br (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) hF' hb1 (by simp) rfl
                  (by simp [Lir.Arg.eval, ht0E1]; try rfl) (by simp [Lir.Arg.eval, e1]; try rfl)]
                rw [hugeT]; simp only [↓reduceIte]
                rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl)]
                simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(trapLbl ≤ fr₂.label + 1))]
              exact .sameTrap (c₁ := 2) (by omega)
                (.charge hraw1 (.free hw0 (.free hwShr (.free hwSz (.charge hw2b (.final (by rw [Lir.semStep, Lir.step_trap hr.wrapSet (wrapSetAdaptive_b1 (adaptiveFns l)) rfl rfl]; exact .trap)))))))
                (.free hinl0a (.free hinl0b (.free hinl0c (.free hinl1a (.free hinl1b (.final (by rw [Lir.semStep, Lir.step_trap (fr := { fr₂ with label := trapLbl, pos := 0, env := e1 }) hF' hbTrap rfl rfl]; exact .trap)))))))


/-- Helper: `Ops.push ops k` gets stuck in block 0 if any of `[arr+8]`, `[arr+16]`, `[arr+4]` fails to load. -/
private theorem opsPush_header_load_stuck {raw : Lir.Program} {pushFn : Lir.FunId}
    {ops : Ops.Fns} {k : ElemKind}
    {mem : X86.Memory} {ctx vArr vElem : Lir.Word}
    {caller : Lir.Frame} {rest : List Lir.Frame}
    (hfn : raw.funcs[pushFn]? = some (Ops.push ops k)) :
    let s0 : Lir.State := { mem, ctx, stack := { fn := pushFn, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 vElem } :: caller :: rest }
    Sem.Reaches (Lir.semStep raw) s0 0 .stuck ∨
    ∃ sz cap rc,
      Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) = some sz ∧
      Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 16) = some cap ∧
      Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) = some rc := by
  let pEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vElem
  let pFr0 : Lir.Frame := { fn := pushFn, label := 0, pos := 0, env := pEnv }
  have haddrSz : Lir.Addr.eval pEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
    addr_cell pEnv ctx 0 vArr 8 (by simp only [pEnv, Lir.env_insert_get]; try rfl)
  cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
  | none =>
    left
    have hstk : Lir.step raw { mem, ctx, stack := pFr0 :: caller :: rest } = .stuck :=
      step_stmt_none hfn (opsPush_b0 ops k) (by simp [pFr0]) rfl rfl
        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddrSz, hsz])
    exact .final (by rw [Lir.semStep, hstk]; exact .stuck)
  | some sz =>
    let pEnv1 := pEnv.insert 2 sz
    have hp0a : Lir.semStep raw { mem, ctx, stack := pFr0 :: caller :: rest } =
        .next { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: caller :: rest } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hfn (opsPush_b0 ops k) (by simp [pFr0]) rfl rfl
        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrSz, hsz, pFr0, pEnv1])
    have haddrCap : Lir.Addr.eval pEnv1 ctx (cellAddr 0 16) = some (vArr + Lir.dispWord 16) :=
      addr_cell pEnv1 ctx 0 vArr 16 (by simp only [pEnv1, pEnv, Lir.env_insert_get]; try rfl)
    cases hcap : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 16) with
    | none =>
      left
      have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: caller :: rest } = .stuck :=
        step_stmt_none hfn (opsPush_b0 ops k) (by simp) rfl rfl
          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrCap, hcap])
      exact .free hp0a (.final (by rw [Lir.semStep, hstk]; exact .stuck))
    | some cap =>
      let pEnv2 := pEnv1.insert 3 cap
      have hp0b : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: caller :: rest } =
          .next { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hfn (opsPush_b0 ops k) (by simp) rfl rfl
          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrCap, hcap, pEnv2])
      have haddrRc : Lir.Addr.eval pEnv2 ctx (cellAddr 0 4) = some (vArr + Lir.dispWord 4) :=
        addr_cell pEnv2 ctx 0 vArr 4 (by simp only [pEnv2, pEnv1, pEnv, Lir.env_insert_get]; try rfl)
      cases hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) with
      | none =>
        left
        have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: caller :: rest } = .stuck :=
          step_stmt_none hfn (opsPush_b0 ops k) (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRc, hrc])
        exact .free hp0a (.free hp0b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))
      | some rc =>
        exact .inr ⟨sz, cap, rc, rfl, rfl, rfl⟩

/-- Helper: `Ops.push ops k` on a unique array with room (`rc == 0 ∧ sz < cap`) either gets stuck
on one of the two stores, or updates memory and returns `[vArr]` in 0 charges. -/
private theorem opsPush_unique_room_cases {raw : Lir.Program} {pushFn : Lir.FunId}
    {ops : Ops.Fns} {k : ElemKind}
    {mem : X86.Memory} {ctx vArr vElem sz cap rc : Lir.Word}
    {caller : Lir.Frame} {rest : List Lir.Frame} {rDst : Lir.VReg}
    (hfn : raw.funcs[pushFn]? = some (Ops.push ops k))
    (hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) = some sz)
    (hcap : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 16) = some cap)
    (hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) = some rc)
    (huniq : Lir.Cond.holds .eq .w32 rc 0 = true)
    (hroom : Lir.Cond.holds .ult .w64 sz cap = true)
    (hcDsts : caller.dsts = [rDst]) :
    let s0 : Lir.State := { mem, ctx, stack := { fn := pushFn, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 vElem } :: caller :: rest }
    Sem.Reaches (Lir.semStep raw) s0 0 .stuck ∨
    ∃ mem1 mem2,
      mem.write? k.width (vArr + sz * k.scale.word + 24) vElem = .ok mem1 ∧
      mem1.write? .w64 (vArr + Lir.dispWord 8) (sz + 1) = .ok mem2 ∧
      Sem.Star (Lir.semStep raw) s0 0
        { mem := mem2, ctx, stack := { caller with env := caller.env.insert rDst vArr, dsts := [] } :: rest } := by
  let pEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vElem
  let pFr0 : Lir.Frame := { fn := pushFn, label := 0, pos := 0, env := pEnv }
  let pEnv1 := pEnv.insert 2 sz
  let pEnv2 := pEnv1.insert 3 cap
  let pEnv3 := pEnv2.insert 4 rc
  have haddrSz : Lir.Addr.eval pEnv ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
    addr_cell pEnv ctx 0 vArr 8 (by simp only [pEnv, Lir.env_insert_get]; try rfl)
  have hp0a : Lir.semStep raw { mem, ctx, stack := pFr0 :: caller :: rest } =
      .next { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt hfn (opsPush_b0 ops k) (by simp [pFr0]) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrSz, hsz, pFr0, pEnv1])
  have haddrCap : Lir.Addr.eval pEnv1 ctx (cellAddr 0 16) = some (vArr + Lir.dispWord 16) :=
    addr_cell pEnv1 ctx 0 vArr 16 (by simp only [pEnv1, pEnv, Lir.env_insert_get]; try rfl)
  have hp0b : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: caller :: rest } =
      .next { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt hfn (opsPush_b0 ops k) (by simp) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrCap, hcap, pEnv2])
  have haddrRc : Lir.Addr.eval pEnv2 ctx (cellAddr 0 4) = some (vArr + Lir.dispWord 4) :=
    addr_cell pEnv2 ctx 0 vArr 4 (by simp only [pEnv2, pEnv1, pEnv, Lir.env_insert_get]; try rfl)
  have hp0c : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: caller :: rest } =
      .next { mem, ctx, stack := { pFr0 with pos := 3, env := pEnv3 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt hfn (opsPush_b0 ops k) (by simp) rfl rfl
      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrRc, hrc, pEnv3])
  have hp0br : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 3, env := pEnv3 } :: caller :: rest } =
      .next { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv3 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (fr := { pFr0 with pos := 3, env := pEnv3 }) hfn (opsPush_b0 ops k) (by simp) rfl
      (by simp [Lir.Arg.eval, pEnv3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
    rw [huniq]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (opsPush_b1 ops k) (by simp [Lir.bindParams]; try rfl)]
    simp [pFr0]
  have hp1br : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv3 } :: caller :: rest } =
      .next { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv3 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_br (fr := { pFr0 with label := 1, pos := 0, env := pEnv3 }) hfn (opsPush_b1 ops k) rfl rfl
      (by simp only [Lir.Arg.eval, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; try rfl)
      (by simp only [Lir.Arg.eval, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; try rfl)]
    rw [hroom]; simp only [↓reduceIte]
    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (opsPush_b2 ops k) (by simp [Lir.bindParams]; try rfl)]
    simp [pFr0]
  have haddrElem : Lir.Addr.eval pEnv3 ctx (Ops.elemAt k 0 2) = some (vArr + sz * k.scale.word + 24) :=
    opsElemAtK_eval k pEnv3 ctx 0 2 vArr sz
      (by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; try rfl)
      (by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; try rfl)
  have hpEnv3_1 : pEnv3[1]? = some vElem := by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl
  cases hst1 : mem.write? k.width (vArr + sz * k.scale.word + 24) vElem with
  | error _ =>
    left
    have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv3 } :: caller :: rest } = .stuck :=
      step_stmt_none hfn (opsPush_b2 ops k) (by simp) rfl rfl
        (by simp [Lir.Stmt.exec, haddrElem, Lir.Arg.eval, hpEnv3_1, hst1])
    exact .free hp0a (.free hp0b (.free hp0c (.free hp0br (.free hp1br (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
  | ok mem1 =>
    have hp2a : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv3 } :: caller :: rest } =
        .next { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv3 } :: caller :: rest } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hfn (opsPush_b2 ops k) (by simp) rfl rfl
        (by simp [Lir.Stmt.exec, haddrElem, Lir.Arg.eval, hpEnv3_1, hst1])
    let newSz : Lir.Word := sz + 1
    let pEnv4 := pEnv3.insert 5 newSz
    have hpEnv3_2 : pEnv3[2]? = some sz := by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl
    have hp2b : Lir.semStep raw { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv3 } :: caller :: rest } =
        .next { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 2, env := pEnv4 } :: caller :: rest } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt hfn (opsPush_b2 ops k) (by simp) rfl rfl
        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hpEnv3_2, pEnv4, newSz])
    have haddrSz4 : Lir.Addr.eval pEnv4 ctx (cellAddr 0 8) = some (vArr + Lir.dispWord 8) :=
      addr_cell pEnv4 ctx 0 vArr 8 (by simp only [pEnv4, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; try rfl)
    cases hst2 : mem1.write? .w64 (vArr + Lir.dispWord 8) newSz with
    | error _ =>
      left
      have hstk : Lir.step raw { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 2, env := pEnv4 } :: caller :: rest } = .stuck :=
        step_stmt_none hfn (opsPush_b2 ops k) (by simp) rfl rfl
          (by simp [Lir.Stmt.exec, haddrSz4, Lir.Arg.eval, pEnv4, hst2])
      exact .free hp0a (.free hp0b (.free hp0c (.free hp0br (.free hp1br (.free hp2a (.free hp2b (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))
    | ok mem2 =>
      right
      have hp2c : Lir.semStep raw { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 2, env := pEnv4 } :: caller :: rest } =
          .next { mem := mem2, ctx, stack := { pFr0 with label := 2, pos := 3, env := pEnv4 } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hfn (opsPush_b2 ops k) (by simp) rfl rfl
          (by simp [Lir.Stmt.exec, haddrSz4, Lir.Arg.eval, pEnv4, hst2])
      have hp2r : Lir.semStep raw { mem := mem2, ctx, stack := { pFr0 with label := 2, pos := 3, env := pEnv4 } :: caller :: rest } =
          .next { mem := mem2, ctx, stack := { caller with env := caller.env.insert rDst vArr, dsts := [] } :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_ret_caller hfn (opsPush_b2 ops k) (by simp) rfl
          (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv4, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; try rfl)
          (by simp [hcDsts, Lir.bindParams]; try rfl)
      exact ⟨mem1, mem2, rfl, hst2, .free hp0a (.free hp0b (.free hp0c (.free hp0br (.free hp1br (.free hp2a (.free hp2b (.free hp2c (.single hp2r))))))))⟩

set_option maxHeartbeats 1200000 in
/-- Matched step for an inlined adaptive `arrPush dst arr val` site with arbitrary ordered dispatch list. -/
private theorem step_arrPush_site {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {val : Lir.Arg}
    {k0 : ArrKind} {ks : List ArrKind}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l (hints fr₁.fn) F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 5) [.v arr, val])
    (hcls : classify l (hints fr₁.fn) B.body[fr₁.pos] = some (.arrPush dst arr val k0 ks))
    (hnp : ∀ s2 rest2, B.body.toList.drop (fr₁.pos + 1) = s2 :: rest2 →
      classifyPair l (hints fr₁.fn) B.body[fr₁.pos] s2 = none)
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineProgramWith l hints raw
  let h := hints fr₁.fn
  have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
    rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
  have harrLt : (arr : Nat) < freshBase F := Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargsLt
  have hvalLt : argMax val 0 < freshBase F := by
    cases val with
    | imm _ => simp [argMax, freshBase]
    | v y => exact Nat.lt_of_le_of_lt (mem_le_argsMax (List.mem_cons_of_mem _ List.mem_cons_self)) hargsLt
  cases harr₁ : fr₁.env[arr]? with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    cases hval₁ : val.eval fr₁.env with
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval_v, harr₁, hval₁])
    | some vVal =>
      have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
      have hval₂ : val.eval fr₂.env = some vVal := (hagree.arg_eval hvalLt).symm.trans hval₁
      obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
        hcp.stmt_split hposLt hcls hnp
      simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
      let tVal := baseTmp; let tTag := baseTmp + 1; let tRes := baseTmp + 2
      let dispLen := pushDispatchBlocks (k0 :: ks)
      let slowLbl := fr₂.label + 1 + dispLen
      let joinLbl := slowLbl + 1
      let disp := mkPushDispatch arr tVal tTag B.cold slowLbl joinLbl
        #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))] (fr₂.label + 1) (baseTmp + 3) (k0 :: ks)
      have hdispLen : disp.length = dispLen := by simp [disp, dispLen, mkPushDispatch_length]
      have hjoinEq : joinLbl = fr₂.label + (2 + dispLen) := by
        dsimp only [joinLbl, slowLbl, Lir.Label]; omega
      have hjbGet' : (inlineFuncWith l h F).blocks[joinLbl]? = some jb := by rwa [hjoinEq]
      have hcpNext' : ChunkPos l h F fr₁.label B (fr₁.pos + 1) joinLbl 0 := by rwa [hjoinEq]
      have hpreAt : ∀ k, k < 2 + dispLen →
          (inlineFuncWith l h F).blocks[fr₂.label + k]? =
            (([({ params, body := (Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray,
                  term := .br .tnz .w64 (.v arr) (.imm 1) ⟨slowLbl, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } : Lir.Block)] ++ disp ++
              [{ body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 5) [.v arr, .v tVal]],
                 term := .jump ⟨joinLbl, [.v tRes]⟩, cold := true }]) : List Lir.Block)[k]? := by
        intro k hk; simpa [tVal, tTag, tRes, dispLen, slowLbl, joinLbl, disp] using hpre k hk
      have hb0 : (inlineFuncWith l h F).blocks[fr₂.label]? = some
          { params, body := (Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray,
            term := .br .tnz .w64 (.v arr) (.imm 1) ⟨slowLbl, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
        simpa using hpreAt 0 (by omega)
      have hbSlow : (inlineFuncWith l h F).blocks[slowLbl]? = some
          { body := #[Lir.Stmt.call [tRes] (arrOpWrapperId l 5) [.v arr, .v tVal]],
            term := .jump ⟨joinLbl, [.v tRes]⟩, cold := true } := by
        have h1 := hpreAt (1 + dispLen) (by omega)
        rw [show fr₂.label + (1 + dispLen) = slowLbl by dsimp only [slowLbl, Lir.Label]; omega] at h1
        rw [List.getElem?_append_right (by simp [hdispLen]; omega)] at h1
        simpa [hdispLen, show 1 + dispLen - (dispLen + 1) = 0 by omega] using h1
      have hdispBlk : ∀ j, j < disp.length → (inlineFuncWith l h F).blocks[fr₂.label + 1 + j]? = disp[j]? := by
        intro j hj
        have h1 := hpreAt (1 + j) (by omega)
        rw [show fr₂.label + (1 + j) = fr₂.label + 1 + j by dsimp only [Lir.Label]; omega] at h1
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)] at h1
        simpa using h1
      let e0 := fr₂.env.insert tVal vVal
      have hag0 : AgreeBelow (freshBase F) fr₁.env e0 := hagree.insert_ge hTmpGe vVal
      have harrE0 : e0[arr]? = some vArr := by rw [← hag0 arr harrLt]; exact harr₁
      have hb0S0 : (Lir.Stmt.assign tVal (.arg val) :: acc).reverse.toArray[fr₂.pos]'(by simp [hInPos]) =
          .assign tVal (.arg val) := by
        simp [hInPos, List.reverse_cons, List.getElem_append_right]
      have hinl0a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt hF' hb0 (by simp [hInPos]) hb0S0 rfl
          (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hval₂]; simp [e0])
      let wEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vVal
      let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 5, label := 0, pos := 0, env := wEnv }
      let c₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
      have hraw1 : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
          .next { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call (vs := [vArr, vVal]) hF hcp.hB hposLt hstmt
          (by simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil]; rw [hval₁]; simp [Lir.Arg.eval, harr₁])
          (by simp [Lir.enter, hr.wrapPush, wrapPushAdaptive, Lir.bindParams, wFr0, wEnv]; try rfl)
      have mkColdSync : ∀ (envS : Lir.Env),
          AgreeBelow (freshBase F) fr₁.env envS →
          envS[tVal]? = some vVal →
          Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } 0
            { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := envS } :: rest₂ } →
          MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
        intro envS hagS htValS htoSlow
        have harrS : envS[arr]? = some vArr := by rw [← hagS arr harrLt]; exact harr₁
        have hinlCall : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := envS } :: rest₂ } =
            .next { mem, ctx, stack := wFr0 :: { fr₂ with label := slowLbl, pos := 1, env := envS, dsts := [tRes] } :: rest₂ } true := by
          apply Lir.semStep_next.mpr
          exact Lir.step_call (vs := [vArr, vVal]) (fr := { fr₂ with label := slowLbl, pos := 0, env := envS }) hF' hbSlow (by simp) rfl
            (by simp [Lir.evalArgs, Lir.Arg.eval, harrS, htValS]; try rfl)
            (by dsimp only [inl]; simp [Lir.enter, inlineProgramWith_wrapPush l hints raw hr, wrapPushAdaptive, Lir.bindParams, wFr0, wEnv]; try rfl)
        exact .sync hraw1 (.refl _) hinl0a (htoSlow.trans (.single hinlCall)) (by simp)
          ⟨rfl, rfl, .cons (.runtime (by dsimp only [wFr0, arrOpWrapperId, arrBase, Layout.init, Layout.decProc, Layout.incProc, Layout.allocProc, Layout.decWrapper, Layout.incWrapper, Layout.allocWrapper]; omega))
            (.consColdRedirect hlt hfn hF rfl rfl (by dsimp only [tRes, Lir.VReg] at *; omega) ⟨rfl, rfl⟩ (by dsimp only [joinLbl, slowLbl, Lir.Label]; omega) hbSlow rfl rfl ⟨jb, hjbGet', hjbParams⟩ hcpNext' hagS hrest),
            fun _ _ h => by cases h; rfl⟩
      by_cases hodd : (vArr &&& 1) ≠ 0
      · have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e0 } :: rest₂ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 (by simp [hInPos]) rfl
            (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
          rw [cond_tnz_one, decide_eq_true hodd]; simp only [↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
          simp [decide_eq_false (by dsimp only [slowLbl, Lir.Label] at *; omega : ¬(slowLbl ≤ fr₂.label))]
        exact mkColdSync e0 hag0 (by simp [e0]) (.single hinl0b)
      · have hw0 : Lir.semStep raw { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 6, pos := 0 } :: c₁' :: rest₁ } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_br (va := vArr) (vb := 1) hr.wrapPush (wrapPushAdaptive_b0 (adaptiveFns l)) rfl rfl
            (by simp only [Lir.Arg.eval, wFr0, wEnv]; rw [Lir.env_insert_ne _ _ (by decide)]; simp) (by simp [Lir.Arg.eval]; try rfl)]
          rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapPushAdaptive_b6 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
        have haddrW6 : Lir.Addr.eval wEnv ctx (cellAddr 0 2) = some (vArr + Lir.dispWord 2) :=
          addr_cell wEnv ctx 0 vArr 2 (by simp only [wEnv]; rw [Lir.env_insert_ne _ _ (by decide)]; simp)
        cases htag : Lir.loadWord mem .w16 .zero (vArr + Lir.dispWord 2) with
        | none =>
          have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 6, pos := 0 } :: c₁' :: rest₁ } = .stuck :=
            step_stmt_none hr.wrapPush (wrapPushAdaptive_b6 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, wFr0, haddrW6, htag])
          exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hraw1 (.free hw0 (.final (by rw [Lir.semStep, hstk]; exact .stuck))))
        | some vTag =>
          let wEnv9 := wEnv.insert 9 vTag
          have hw6a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 6, pos := 0 } :: c₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 6, pos := 1, env := wEnv9 } :: c₁' :: rest₁ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hr.wrapPush (wrapPushAdaptive_b6 (adaptiveFns l)) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, wFr0, haddrW6, htag, wEnv9])
          have hrawTo6 : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 0
              { mem, ctx, stack := { wFr0 with label := 6, pos := 1, env := wEnv9 } :: c₁' :: rest₁ } :=
            .free hw0 (.single hw6a)
          have hk0pos : 0 < pushKindBlocks k0 := by cases k0 <;> decide
          have hblk1 : (inlineFuncWith l h F).blocks[fr₂.label + 1]? = some
              { body := #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))],
                term := .br .ne .w64 (.v tTag) (.imm k0.tagWord) ⟨fr₂.label + 1 + pushKindBlocks k0, []⟩ ⟨fr₂.label + 1 + 1, []⟩,
                cold := B.cold } := by
            have h1 := hdispBlk 0 (by rw [hdispLen]; simp [dispLen, pushDispatchBlocks]; omega)
            cases k0 <;> simpa [disp, mkPushDispatch, mkPushKindBlocks, pushKindBlocks] using h1
          have hinl0b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_br (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) hF' hb0 (by simp [hInPos]) rfl
              (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
            rw [cond_tnz_one, decide_eq_false hodd]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hblk1 (by simp [Lir.bindParams]; try rfl)]
            simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(fr₂.label + 1 ≤ fr₂.label))]
          let e1 := e0.insert tTag vTag
          have hag1 : AgreeBelow (freshBase F) fr₁.env e1 := hag0.insert_ge (by dsimp only [Lir.VReg] at *; omega) vTag
          have htValE1 : e1[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
          have haddrE0 : Lir.Addr.eval e0 ctx (cellAddr arr 2) = some (vArr + Lir.dispWord 2) :=
            addr_cell e0 ctx arr vArr 2 harrE0
          have hinl1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt hF' hblk1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrE0, htag, e1])
          have hto1 : Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } 0
              { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } :=
            .free hinl0b (.single hinl1a)
          have hw9_0 : wEnv9[0]? = some vArr := by
            simp only [wEnv9, wEnv]; rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; simp
          have hw9_1 : wEnv9[1]? = some vVal := by
            simp only [wEnv9, wEnv]; rw [Lir.env_insert_ne _ _ (by decide)]; simp
          have hw9_9 : wEnv9[9]? = some vTag := by simp [wEnv9]
          -- Inductive dispatch walk over `kList : List ArrKind`
          have hdispRun : ∀ (kList : List ArrKind) (pre : Array Lir.Stmt) (cur tmp : Nat) (env : Lir.Env),
              (kList = [] → pre = #[]) →
              cur + pushDispatchBlocks kList = slowLbl →
              baseTmp + 3 ≤ tmp →
              (∀ j, j < pushDispatchBlocks kList →
                (inlineFuncWith l h F).blocks[cur + j]? = (mkPushDispatch arr tVal tTag B.cold slowLbl joinLbl pre cur tmp kList)[j]?) →
              AgreeBelow (freshBase F) fr₁.env env →
              env[tVal]? = some vVal →
              env[tTag]? = some vTag →
              Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } 0
                { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } →
              MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
            intro kList
            induction kList with
            | nil =>
              intro pre cur tmp env hpreNil hcur _ _ hagE htValE _ hto
              have hcurEq : cur = slowLbl := by simp [pushDispatchBlocks] at hcur; omega
              have hpreEq : pre = #[] := hpreNil rfl
              subst hcurEq; subst hpreEq
              exact mkColdSync env hagE htValE hto
            | cons k rest ih =>
              intro pre cur tmp env _ hcur htmpBase hblks hagE htValE htTagE hto
              have htmpGe : freshBase F ≤ tmp := by omega
              have hcur' : cur + pushKindBlocks k + pushDispatchBlocks rest = slowLbl := by
                simp only [pushDispatchBlocks] at hcur; omega
              have hkpos : 0 < pushKindBlocks k := by cases k <;> decide
              have hCheck : (inlineFuncWith l h F).blocks[cur]? = some
                  { body := pre, term := .br .ne .w64 (.v tTag) (.imm k.tagWord) ⟨cur + pushKindBlocks k, []⟩ ⟨cur + 1, []⟩, cold := B.cold } := by
                have h0 := hblks 0 (by simp [pushDispatchBlocks]; omega)
                cases k <;> simpa [mkPushDispatch, mkPushKindBlocks, pushKindBlocks] using h0
              have hNextBlk : ∃ nb, (inlineFuncWith l h F).blocks[cur + pushKindBlocks k]? = some nb ∧ nb.params = [] := by
                cases rest with
                | nil =>
                  have : cur + pushKindBlocks k = slowLbl := by simp [pushDispatchBlocks] at hcur; omega
                  rw [this]; exact ⟨_, hbSlow, rfl⟩
                | cons k2 rest2 =>
                  have hk2pos : 0 < pushKindBlocks k2 := by cases k2 <;> decide
                  have h2 := hblks (pushKindBlocks k) (by simp [pushDispatchBlocks]; omega)
                  rw [mkPushDispatch, List.getElem?_append_right (by simp [mkPushKindBlocks_length]),
                    mkPushKindBlocks_length, Nat.sub_self] at h2
                  cases k2 <;> (simp only [mkPushDispatch, mkPushKindBlocks, List.cons_append, List.getElem?_cons_zero] at h2; exact ⟨_, h2, rfl⟩)
              have harrE : env[arr]? = some vArr := by rw [← hagE arr harrLt]; exact harr₁
              by_cases hmatch : vTag = k.tagWord
              · have hneF : Lir.Cond.holds .ne .w64 vTag k.tagWord = false := by
                  simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch]
                cases k with
                | u8 =>
                  have hChk : (inlineFuncWith l h F).blocks[cur + 1]? = some
                      { body := #[.assign tmp (.bin .and .w64 (.v tVal) (.imm maskNotU8))],
                        term := .br .ne .w64 (.v tmp) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩, cold := B.cold } := by
                    have h1 := hblks 1 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks, ArrKind.fitMask] using h1
                  have hRc : (inlineFuncWith l h F).blocks[cur + 2]? = some
                      { body := #[.assign (tmp + 1) (.load .w64 .zero (cellAddr arr 8)),
                                  .assign (tmp + 2) (.load .w64 .zero (cellAddr arr 16)),
                                  .assign (tmp + 3) (.load .w32 .zero (cellAddr arr 4))],
                        term := .br .ne .w32 (.v (tmp + 3)) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩, cold := B.cold } := by
                    have h2 := hblks 2 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks] using h2
                  have hCap : (inlineFuncWith l h F).blocks[cur + 3]? = some
                      { body := #[], term := .br .uge .w64 (.v (tmp + 1)) (.v (tmp + 2)) ⟨slowLbl, []⟩ ⟨cur + 4, []⟩, cold := B.cold } := by
                    have h3 := hblks 3 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks] using h3
                  have hStore : (inlineFuncWith l h F).blocks[cur + 4]? = some
                      { body := #[.assign (tmp + 4) (.bin .shr .w64 (.v tVal) (.imm 1)),
                                  .store .w8 (elemAddrK (.packed .w8) arr (tmp + 1)) (.v (tmp + 4)),
                                  .assign (tmp + 5) (.bin .add .w64 (.v (tmp + 1)) (.imm 1)),
                                  .store .w64 (cellAddr arr 8) (.v (tmp + 5))],
                        term := .jump ⟨joinLbl, [.v arr]⟩, cold := B.cold } := by
                    have h4 := hblks 4 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks, ArrKind.width, ArrKind.toElemKind] using h4
                  have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                      .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                    rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hChk (by simp [Lir.bindParams]; try rfl)]
                    simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                  let vChk : Lir.Word := vVal &&& maskNotU8
                  let e3 := env.insert tmp vChk
                  have hag3 : AgreeBelow (freshBase F) fr₁.env e3 := hagE.insert_ge htmpGe vChk
                  have htVal3 : e3[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega)]; exact htValE
                  have harr3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                  have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                      .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_stmt hF' hChk (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htValE, e3, vChk])
                  by_cases hfit : Lir.Cond.holds .eq .w64 vChk 1 = true
                  · have hfitNeF : Lir.Cond.holds .ne .w64 vChk 1 = false := by rw [cond_ne_iff_not_eq, hfit]; rfl
                    have hu8 : Lir.Cond.holds .eq .w64 vTag tagU8Word = true := by
                      simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord]
                    have hw6b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 6, pos := 1, env := wEnv9 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { wFr0 with label := 7, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br hr.wrapPush (wrapPushAdaptive_b6 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, hw9_9]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hu8]; simp only [↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapPushAdaptive_b7 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                    let wEnv10 := wEnv9.insert 10 vChk
                    have hw7a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 7, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { wFr0 with label := 7, pos := 1, env := wEnv10 } :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      exact Lir.step_stmt hr.wrapPush (wrapPushAdaptive_b7 (adaptiveFns l)) (by simp) rfl rfl
                        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hw9_1, wEnv10, vChk])
                    have hw7b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 7, pos := 1, env := wEnv10 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { wFr0 with label := 8, pos := 0, env := wEnv10 } :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br hr.wrapPush (wrapPushAdaptive_b7 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, wEnv10]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hfit]; simp only [↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapPushAdaptive_b8 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                    let vRaw : Lir.Word := vVal >>> 1
                    let wEnv11 := wEnv10.insert 11 vRaw
                    have hw8a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 8, pos := 0, env := wEnv10 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { wFr0 with label := 8, pos := 1, env := wEnv11 } :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                      have hw10_1 : wEnv10[1]? = some vVal := by rw [Lir.env_insert_ne _ _ (by decide)]; exact hw9_1
                      exact Lir.step_stmt hr.wrapPush (wrapPushAdaptive_b8 (adaptiveFns l)) (by simp) rfl rfl
                        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hw10_1, wEnv11, vRaw, h63])
                    let pFr0 : Lir.Frame := { fn := (adaptiveFns l).u8.push, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 vRaw }
                    let wFr8 : Lir.Frame := { wFr0 with label := 8, pos := 2, env := wEnv11, dsts := [12] }
                    have hw8c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 8, pos := 1, env := wEnv11 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := pFr0 :: wFr8 :: c₁' :: rest₁ } true := by
                      apply Lir.semStep_next.mpr
                      have hw11_0 : wEnv11[0]? = some vArr := by rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; exact hw9_0
                      exact Lir.step_call (vs := [vArr, vRaw]) hr.wrapPush (wrapPushAdaptive_b8 (adaptiveFns l)) (by simp) rfl
                        (by simp [Lir.evalArgs, Lir.Arg.eval, hw11_0, wEnv11]; try rfl)
                        (by simp [Lir.enter, adaptiveFns, hr.opsPushU8, Ops.push, Lir.bindParams, pFr0])
                    have hrawToPush : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 1
                        { mem, ctx, stack := pFr0 :: wFr8 :: c₁' :: rest₁ } :=
                      hrawTo6.trans (.free hw6b (.free hw7a (.free hw7b (.free hw8a (.single hw8c)))))
                    rcases opsPush_header_load_stuck (mem := mem) (ctx := ctx) (vArr := vArr) (vElem := vRaw)
                      (caller := wFr8) (rest := c₁' :: rest₁) hr.opsPushU8 with hstk | ⟨sz, cap, rc, hsz, hcap, hrc⟩
                    · exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToPush hstk))
                    · have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hChk (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                        rw [hfitNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hRc (by simp [Lir.bindParams]; try rfl)]
                        simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 2 ≤ cur + 1))]
                      let e4a := e3.insert (tmp + 1) sz
                      let e4b := e4a.insert (tmp + 2) cap
                      let e4 := e4b.insert (tmp + 3) rc
                      have hag4a : AgreeBelow (freshBase F) fr₁.env e4a := hag3.insert_ge (by dsimp only [Lir.VReg] at *; omega) sz
                      have hag4b : AgreeBelow (freshBase F) fr₁.env e4b := hag4a.insert_ge (by dsimp only [Lir.VReg] at *; omega) cap
                      have hag4 : AgreeBelow (freshBase F) fr₁.env e4 := hag4b.insert_ge (by dsimp only [Lir.VReg] at *; omega) rc
                      have harr4a : e4a[arr]? = some vArr := by rw [← hag4a arr harrLt]; exact harr₁
                      have harr4b : e4b[arr]? = some vArr := by rw [← hag4b arr harrLt]; exact harr₁
                      have harr4 : e4[arr]? = some vArr := by rw [← hag4 arr harrLt]; exact harr₁
                      have htVal4 : e4[tVal]? = some vVal := by
                        rw [Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega)]; exact htVal3
                      have hsz4 : e4[tmp + 1]? = some sz := by
                        rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e4a]
                      have hcap4 : e4[tmp + 2]? = some cap := by
                        rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e4b]
                      have haddrSz3 := addr_cell e3 ctx arr vArr 8 harr3
                      have hs2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4a } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hRc (by simp) rfl rfl (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrSz3, hsz, e4a])
                      have haddrCap4a := addr_cell e4a ctx arr vArr 16 harr4a
                      have hs2b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4a } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 2, env := e4b } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hRc (by simp) rfl rfl (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrCap4a, hcap, e4b])
                      have haddrRc4b := addr_cell e4b ctx arr vArr 4 harr4b
                      have hs2c : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 2, env := e4b } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 3, env := e4 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hRc (by simp) rfl rfl (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrRc4b, hrc, e4])
                      by_cases huniq : Lir.Cond.holds .eq .w32 rc 0 = true
                      · have huniqNeF : Lir.Cond.holds .ne .w32 rc 0 = false := by rw [cond_ne_iff_not_eq, huniq]; rfl
                        have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 3, env := e4 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 3, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [huniqNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hCap (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 3 ≤ cur + 2))]
                        by_cases hroom : Lir.Cond.holds .ult .w64 sz cap = true
                        · have hugeF : Lir.Cond.holds .uge .w64 sz cap = false := by rw [cond_uge_iff_not_ult, hroom]; rfl
                          rcases opsPush_unique_room_cases (ctx := ctx) (rest := c₁' :: rest₁) (caller := wFr8) (rDst := 12) hr.opsPushU8 hsz hcap hrc huniq hroom rfl with hstk | ⟨mem1, mem2, hwr1, hwr2, hstarP⟩
                          · exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToPush hstk))
                          · have hw8r : Lir.semStep raw { mem := mem2, ctx, stack := { wFr8 with env := wEnv11.insert 12 vArr, dsts := [] } :: c₁' :: rest₁ } =
                                .next { mem := mem2, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_ret_caller hr.wrapPush (wrapPushAdaptive_b8 (adaptiveFns l)) (by simp [wFr8]) rfl
                                (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [c₁', Lir.bindParams]; try rfl)
                            have hbr3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 0, env := e4 } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              rw [Lir.step_br (fr := { fr₂ with label := cur + 3, pos := 0, env := e4 }) hF' hCap rfl rfl (by simp [Lir.Arg.eval, hsz4]; try rfl) (by simp [Lir.Arg.eval, hcap4]; try rfl)]
                              rw [hugeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hStore (by simp [Lir.bindParams]; try rfl)]
                              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 4 ≤ cur + 3))]
                            let e5a := e4.insert (tmp + 4) vRaw
                            let e5b := e5a.insert (tmp + 5) (sz + 1)
                            have hag5a : AgreeBelow (freshBase F) fr₁.env e5a := hag4.insert_ge (by dsimp only [Lir.VReg] at *; omega) vRaw
                            have hag5b : AgreeBelow (freshBase F) fr₁.env e5b := hag5a.insert_ge (by dsimp only [Lir.VReg] at *; omega) (sz + 1)
                            have harr5a : e5a[arr]? = some vArr := by rw [← hag5a arr harrLt]; exact harr₁
                            have harr5b : e5b[arr]? = some vArr := by rw [← hag5b arr harrLt]; exact harr₁
                            have hsz5a : e5a[tmp + 1]? = some sz := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact hsz4
                            have hs4a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 0, env := e4 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 1, env := e5a } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                              exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htVal4, e5a, vRaw, h63])
                            have haddrElem5a := elemAddrK_eval (.packed .w8) e5a ctx arr (tmp + 1) vArr sz harr5a hsz5a
                            have hs4b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 1, env := e5a } :: rest₂ } =
                                .next { mem := mem1, ctx, stack := { fr₂ with label := cur + 4, pos := 2, env := e5a } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                (by simp [Lir.Stmt.exec, haddrElem5a, Lir.Arg.eval, e5a, ElemKind.width] at hwr1 ⊢; simp [hwr1])
                            have hs4c : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := cur + 4, pos := 2, env := e5a } :: rest₂ } =
                                .next { mem := mem1, ctx, stack := { fr₂ with label := cur + 4, pos := 3, env := e5b } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hsz5a, e5b])
                            have haddrSz5b := addr_cell e5b ctx arr vArr 8 harr5b
                            have hs4d : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := cur + 4, pos := 3, env := e5b } :: rest₂ } =
                                .next { mem := mem2, ctx, stack := { fr₂ with label := cur + 4, pos := 4, env := e5b } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                (by simp [cellAddr, Lir.Stmt.exec, haddrSz5b, Lir.Arg.eval, e5b, hwr2])
                            have hs4j : Lir.semStep inl { mem := mem2, ctx, stack := { fr₂ with label := cur + 4, pos := 4, env := e5b } :: rest₂ } =
                                .next { mem := mem2, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e5b.insert dst vArr } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              rw [step_jump_ok (fr := { fr₂ with label := cur + 4, pos := 4, env := e5b }) (vals := [vArr]) (ρ' := e5b.insert dst vArr) hF' hStore (by simp) rfl
                                (by simp [Lir.evalArgs, Lir.Arg.eval, harr5b]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                              simp [decide_eq_false (by dsimp only [joinLbl, slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(joinLbl ≤ cur + 4))]
                            exact .sync hraw1 (hrawToPush.trans (hstarP.trans (.single hw8r))) hinl0a
                              (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2a (.free hs2b (.free hs2c (.free hbr2 (.free hbr3 (.free hs4a (.free hs4b (.free hs4c (.free hs4d (.single hs4j)))))))))))))) (by simp)
                              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag5b.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                        · have hugeT : Lir.Cond.holds .uge .w64 sz cap = true := by rw [cond_uge_iff_not_ult]; simp [hroom]
                          have hbr3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } =
                              .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e4 } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br (fr := { fr₂ with label := cur + 3, pos := 0, env := e4 }) hF' hCap rfl rfl (by simp [Lir.Arg.eval, hsz4]; try rfl) (by simp [Lir.Arg.eval, hcap4]; try rfl)]
                            rw [hugeT]; simp only [↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                            simp [decide_eq_false (by dsimp only [slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 3))]
                          exact mkColdSync e4 hag4 htVal4 (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2a (.free hs2b (.free hs2c (.free hbr2 (.single hbr3)))))))))
                      · have huniqNeT : Lir.Cond.holds .ne .w32 rc 0 = true := by rw [cond_ne_iff_not_eq]; simp [huniq]
                        have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 3, env := e4 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e4 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 3, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [huniqNeT]; simp only [↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 2))]
                        exact mkColdSync e4 hag4 htVal4 (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2a (.free hs2b (.free hs2c (.single hbr2))))))))
                  · have hfitNeT : Lir.Cond.holds .ne .w64 vChk 1 = true := by rw [cond_ne_iff_not_eq]; simp [hfit]
                    have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                        .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e3 } :: rest₂ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hChk (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hfitNeT]; simp only [↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                      simp [decide_eq_false (by dsimp only [slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 1))]
                    exact mkColdSync e3 hag3 htVal3 (hto.trans (.free hbr (.free hs1 (.single hbr1))))
                | u32 =>
                  have hChk : (inlineFuncWith l h F).blocks[cur + 1]? = some
                      { body := #[.assign tmp (.bin .and .w64 (.v tVal) (.imm maskNotU32))],
                        term := .br .ne .w64 (.v tmp) (.imm 1) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩, cold := B.cold } := by
                    have h1 := hblks 1 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks, ArrKind.fitMask] using h1
                  have hRc : (inlineFuncWith l h F).blocks[cur + 2]? = some
                      { body := #[.assign (tmp + 1) (.load .w64 .zero (cellAddr arr 8)),
                                  .assign (tmp + 2) (.load .w64 .zero (cellAddr arr 16)),
                                  .assign (tmp + 3) (.load .w32 .zero (cellAddr arr 4))],
                        term := .br .ne .w32 (.v (tmp + 3)) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩, cold := B.cold } := by
                    have h2 := hblks 2 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks] using h2
                  have hCap : (inlineFuncWith l h F).blocks[cur + 3]? = some
                      { body := #[], term := .br .uge .w64 (.v (tmp + 1)) (.v (tmp + 2)) ⟨slowLbl, []⟩ ⟨cur + 4, []⟩, cold := B.cold } := by
                    have h3 := hblks 3 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks] using h3
                  have hStore : (inlineFuncWith l h F).blocks[cur + 4]? = some
                      { body := #[.assign (tmp + 4) (.bin .shr .w64 (.v tVal) (.imm 1)),
                                  .store .w32 (elemAddrK (.packed .w32) arr (tmp + 1)) (.v (tmp + 4)),
                                  .assign (tmp + 5) (.bin .add .w64 (.v (tmp + 1)) (.imm 1)),
                                  .store .w64 (cellAddr arr 8) (.v (tmp + 5))],
                        term := .jump ⟨joinLbl, [.v arr]⟩, cold := B.cold } := by
                    have h4 := hblks 4 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks, ArrKind.width, ArrKind.toElemKind] using h4
                  have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                      .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                    rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hChk (by simp [Lir.bindParams]; try rfl)]
                    simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                  let vChk : Lir.Word := vVal &&& maskNotU32
                  let e3 := env.insert tmp vChk
                  have hag3 : AgreeBelow (freshBase F) fr₁.env e3 := hagE.insert_ge htmpGe vChk
                  have htVal3 : e3[tVal]? = some vVal := by rw [Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega)]; exact htValE
                  have harr3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                  have hs1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                      .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } false := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_stmt hF' hChk (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htValE, e3, vChk])
                  by_cases hfit : Lir.Cond.holds .eq .w64 vChk 1 = true
                  · have hfitNeF : Lir.Cond.holds .ne .w64 vChk 1 = false := by rw [cond_ne_iff_not_eq, hfit]; rfl
                    have hu8F : Lir.Cond.holds .eq .w64 vTag tagU8Word = false := by
                      simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord, tag_u8_ne_u32.symm]
                    have hu32 : Lir.Cond.holds .eq .w64 vTag tagU32Word = true := by
                      simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord]
                    have hw6b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 6, pos := 1, env := wEnv9 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { wFr0 with label := 12, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br hr.wrapPush (wrapPushAdaptive_b6 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, hw9_9]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hu8F]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapPushAdaptive_b12 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                    have hw12b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 12, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { wFr0 with label := 13, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br hr.wrapPush (wrapPushAdaptive_b12 (adaptiveFns l)) rfl rfl (by simp [Lir.Arg.eval, hw9_9]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hu32]; simp only [↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapPushAdaptive_b13 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                    let wEnv21 := wEnv9.insert 21 vChk
                    have hw13a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 13, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { wFr0 with label := 13, pos := 1, env := wEnv21 } :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      exact Lir.step_stmt hr.wrapPush (wrapPushAdaptive_b13 (adaptiveFns l)) (by simp) rfl rfl
                        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hw9_1, wEnv21, vChk])
                    have hw13b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 13, pos := 1, env := wEnv21 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { wFr0 with label := 14, pos := 0, env := wEnv21 } :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br hr.wrapPush (wrapPushAdaptive_b13 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, wEnv21]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hfit]; simp only [↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapPushAdaptive_b14 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                    let vRaw : Lir.Word := vVal >>> 1
                    let wEnv22 := wEnv21.insert 22 vRaw
                    have hw14a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 14, pos := 0, env := wEnv21 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := { wFr0 with label := 14, pos := 1, env := wEnv22 } :: c₁' :: rest₁ } false := by
                      apply Lir.semStep_next.mpr
                      have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                      have hw21_1 : wEnv21[1]? = some vVal := by rw [Lir.env_insert_ne _ _ (by decide)]; exact hw9_1
                      exact Lir.step_stmt hr.wrapPush (wrapPushAdaptive_b14 (adaptiveFns l)) (by simp) rfl rfl
                        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hw21_1, wEnv22, vRaw, h63])
                    let pFr0 : Lir.Frame := { fn := (adaptiveFns l).u32.push, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 vRaw }
                    let wFr14 : Lir.Frame := { wFr0 with label := 14, pos := 2, env := wEnv22, dsts := [23] }
                    have hw14c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 14, pos := 1, env := wEnv22 } :: c₁' :: rest₁ } =
                        .next { mem, ctx, stack := pFr0 :: wFr14 :: c₁' :: rest₁ } true := by
                      apply Lir.semStep_next.mpr
                      have hw22_0 : wEnv22[0]? = some vArr := by rw [Lir.env_insert_ne _ _ (by decide), Lir.env_insert_ne _ _ (by decide)]; exact hw9_0
                      exact Lir.step_call (vs := [vArr, vRaw]) hr.wrapPush (wrapPushAdaptive_b14 (adaptiveFns l)) (by simp) rfl
                        (by simp [Lir.evalArgs, Lir.Arg.eval, hw22_0, wEnv22]; try rfl)
                        (by simp [Lir.enter, adaptiveFns, hr.opsPushU32, Ops.push, Lir.bindParams, pFr0])
                    have hrawToPush : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 1
                        { mem, ctx, stack := pFr0 :: wFr14 :: c₁' :: rest₁ } :=
                      hrawTo6.trans (.free hw6b (.free hw12b (.free hw13a (.free hw13b (.free hw14a (.single hw14c))))))
                    rcases opsPush_header_load_stuck (mem := mem) (ctx := ctx) (vArr := vArr) (vElem := vRaw)
                      (caller := wFr14) (rest := c₁' :: rest₁) hr.opsPushU32 with hstk | ⟨sz, cap, rc, hsz, hcap, hrc⟩
                    · exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToPush hstk))
                    · have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hChk (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                        rw [hfitNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hRc (by simp [Lir.bindParams]; try rfl)]
                        simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 2 ≤ cur + 1))]
                      let e4a := e3.insert (tmp + 1) sz
                      let e4b := e4a.insert (tmp + 2) cap
                      let e4 := e4b.insert (tmp + 3) rc
                      have hag4a : AgreeBelow (freshBase F) fr₁.env e4a := hag3.insert_ge (by dsimp only [Lir.VReg] at *; omega) sz
                      have hag4b : AgreeBelow (freshBase F) fr₁.env e4b := hag4a.insert_ge (by dsimp only [Lir.VReg] at *; omega) cap
                      have hag4 : AgreeBelow (freshBase F) fr₁.env e4 := hag4b.insert_ge (by dsimp only [Lir.VReg] at *; omega) rc
                      have harr4a : e4a[arr]? = some vArr := by rw [← hag4a arr harrLt]; exact harr₁
                      have harr4b : e4b[arr]? = some vArr := by rw [← hag4b arr harrLt]; exact harr₁
                      have harr4 : e4[arr]? = some vArr := by rw [← hag4 arr harrLt]; exact harr₁
                      have htVal4 : e4[tVal]? = some vVal := by
                        rw [Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega)]; exact htVal3
                      have hsz4 : e4[tmp + 1]? = some sz := by
                        rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e4a]
                      have hcap4 : e4[tmp + 2]? = some cap := by
                        rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e4b]
                      have haddrSz3 := addr_cell e3 ctx arr vArr 8 harr3
                      have hs2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4a } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hRc (by simp) rfl rfl (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrSz3, hsz, e4a])
                      have haddrCap4a := addr_cell e4a ctx arr vArr 16 harr4a
                      have hs2b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 1, env := e4a } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 2, env := e4b } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hRc (by simp) rfl rfl (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrCap4a, hcap, e4b])
                      have haddrRc4b := addr_cell e4b ctx arr vArr 4 harr4b
                      have hs2c : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 2, env := e4b } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 3, env := e4 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        exact Lir.step_stmt hF' hRc (by simp) rfl rfl (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrRc4b, hrc, e4])
                      by_cases huniq : Lir.Cond.holds .eq .w32 rc 0 = true
                      · have huniqNeF : Lir.Cond.holds .ne .w32 rc 0 = false := by rw [cond_ne_iff_not_eq, huniq]; rfl
                        have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 3, env := e4 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 3, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [huniqNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hCap (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 3 ≤ cur + 2))]
                        by_cases hroom : Lir.Cond.holds .ult .w64 sz cap = true
                        · have hugeF : Lir.Cond.holds .uge .w64 sz cap = false := by rw [cond_uge_iff_not_ult, hroom]; rfl
                          rcases opsPush_unique_room_cases (ctx := ctx) (rest := c₁' :: rest₁) (caller := wFr14) (rDst := 23) hr.opsPushU32 hsz hcap hrc huniq hroom rfl with hstk | ⟨mem1, mem2, hwr1, hwr2, hstarP⟩
                          · exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToPush hstk))
                          · have hw14r : Lir.semStep raw { mem := mem2, ctx, stack := { wFr14 with env := wEnv22.insert 23 vArr, dsts := [] } :: c₁' :: rest₁ } =
                                .next { mem := mem2, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_ret_caller hr.wrapPush (wrapPushAdaptive_b14 (adaptiveFns l)) (by simp [wFr14]) rfl
                                (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [c₁', Lir.bindParams]; try rfl)
                            have hbr3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 0, env := e4 } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              rw [Lir.step_br (fr := { fr₂ with label := cur + 3, pos := 0, env := e4 }) hF' hCap rfl rfl (by simp [Lir.Arg.eval, hsz4]; try rfl) (by simp [Lir.Arg.eval, hcap4]; try rfl)]
                              rw [hugeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                              rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hStore (by simp [Lir.bindParams]; try rfl)]
                              simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 4 ≤ cur + 3))]
                            let e5a := e4.insert (tmp + 4) vRaw
                            let e5b := e5a.insert (tmp + 5) (sz + 1)
                            have hag5a : AgreeBelow (freshBase F) fr₁.env e5a := hag4.insert_ge (by dsimp only [Lir.VReg] at *; omega) vRaw
                            have hag5b : AgreeBelow (freshBase F) fr₁.env e5b := hag5a.insert_ge (by dsimp only [Lir.VReg] at *; omega) (sz + 1)
                            have harr5a : e5a[arr]? = some vArr := by rw [← hag5a arr harrLt]; exact harr₁
                            have harr5b : e5b[arr]? = some vArr := by rw [← hag5b arr harrLt]; exact harr₁
                            have hsz5a : e5a[tmp + 1]? = some sz := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact hsz4
                            have hs4a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 0, env := e4 } :: rest₂ } =
                                .next { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 1, env := e5a } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              have h63 : ((1 : Lir.Word) &&& 63) = 1 := rfl
                              exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htVal4, e5a, vRaw, h63])
                            have haddrElem5a := elemAddrK_eval (.packed .w32) e5a ctx arr (tmp + 1) vArr sz harr5a hsz5a
                            have hs4b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 4, pos := 1, env := e5a } :: rest₂ } =
                                .next { mem := mem1, ctx, stack := { fr₂ with label := cur + 4, pos := 2, env := e5a } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                (by simp [Lir.Stmt.exec, haddrElem5a, Lir.Arg.eval, e5a, ElemKind.width] at hwr1 ⊢; simp [hwr1])
                            have hs4c : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := cur + 4, pos := 2, env := e5a } :: rest₂ } =
                                .next { mem := mem1, ctx, stack := { fr₂ with label := cur + 4, pos := 3, env := e5b } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hsz5a, e5b])
                            have haddrSz5b := addr_cell e5b ctx arr vArr 8 harr5b
                            have hs4d : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := cur + 4, pos := 3, env := e5b } :: rest₂ } =
                                .next { mem := mem2, ctx, stack := { fr₂ with label := cur + 4, pos := 4, env := e5b } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                                (by simp [cellAddr, Lir.Stmt.exec, haddrSz5b, Lir.Arg.eval, e5b, hwr2])
                            have hs4j : Lir.semStep inl { mem := mem2, ctx, stack := { fr₂ with label := cur + 4, pos := 4, env := e5b } :: rest₂ } =
                                .next { mem := mem2, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e5b.insert dst vArr } :: rest₂ } false := by
                              apply Lir.semStep_next.mpr
                              rw [step_jump_ok (fr := { fr₂ with label := cur + 4, pos := 4, env := e5b }) (vals := [vArr]) (ρ' := e5b.insert dst vArr) hF' hStore (by simp) rfl
                                (by simp [Lir.evalArgs, Lir.Arg.eval, harr5b]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                              simp [decide_eq_false (by dsimp only [joinLbl, slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(joinLbl ≤ cur + 4))]
                            exact .sync hraw1 (hrawToPush.trans (hstarP.trans (.single hw14r))) hinl0a
                              (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2a (.free hs2b (.free hs2c (.free hbr2 (.free hbr3 (.free hs4a (.free hs4b (.free hs4c (.free hs4d (.single hs4j)))))))))))))) (by simp)
                              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag5b.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                        · have hugeT : Lir.Cond.holds .uge .w64 sz cap = true := by rw [cond_uge_iff_not_ult]; simp [hroom]
                          have hbr3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e4 } :: rest₂ } =
                              .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e4 } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br (fr := { fr₂ with label := cur + 3, pos := 0, env := e4 }) hF' hCap rfl rfl (by simp [Lir.Arg.eval, hsz4]; try rfl) (by simp [Lir.Arg.eval, hcap4]; try rfl)]
                            rw [hugeT]; simp only [↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                            simp [decide_eq_false (by dsimp only [slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 3))]
                          exact mkColdSync e4 hag4 htVal4 (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2a (.free hs2b (.free hs2c (.free hbr2 (.single hbr3)))))))))
                      · have huniqNeT : Lir.Cond.holds .ne .w32 rc 0 = true := by rw [cond_ne_iff_not_eq]; simp [huniq]
                        have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 3, env := e4 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e4 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 3, env := e4 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                          rw [huniqNeT]; simp only [↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 2))]
                        exact mkColdSync e4 hag4 htVal4 (hto.trans (.free hbr (.free hs1 (.free hbr1 (.free hs2a (.free hs2b (.free hs2c (.single hbr2))))))))
                  · have hfitNeT : Lir.Cond.holds .ne .w64 vChk 1 = true := by rw [cond_ne_iff_not_eq]; simp [hfit]
                    have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3 } :: rest₂ } =
                        .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e3 } :: rest₂ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 1, env := e3 }) hF' hChk (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hfitNeT]; simp only [↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                      simp [decide_eq_false (by dsimp only [slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 1))]
                    exact mkColdSync e3 hag3 htVal3 (hto.trans (.free hbr (.free hs1 (.single hbr1))))
                | boxed =>
                  have hRc : (inlineFuncWith l h F).blocks[cur + 1]? = some
                      { body := #[.assign tmp (.load .w64 .zero (cellAddr arr 8)),
                                  .assign (tmp + 1) (.load .w64 .zero (cellAddr arr 16)),
                                  .assign (tmp + 2) (.load .w32 .zero (cellAddr arr 4))],
                        term := .br .ne .w32 (.v (tmp + 2)) (.imm 0) ⟨slowLbl, []⟩ ⟨cur + 2, []⟩, cold := B.cold } := by
                    have h1 := hblks 1 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks] using h1
                  have hCap : (inlineFuncWith l h F).blocks[cur + 2]? = some
                      { body := #[], term := .br .uge .w64 (.v tmp) (.v (tmp + 1)) ⟨slowLbl, []⟩ ⟨cur + 3, []⟩, cold := B.cold } := by
                    have h2 := hblks 2 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks] using h2
                  have hStore : (inlineFuncWith l h F).blocks[cur + 3]? = some
                      { body := #[.store .w64 (elemAddr arr tmp) (.v tVal),
                                  .assign (tmp + 3) (.bin .add .w64 (.v tmp) (.imm 1)),
                                  .store .w64 (cellAddr arr 8) (.v (tmp + 3))],
                        term := .jump ⟨joinLbl, [.v arr]⟩, cold := B.cold } := by
                    have h3 := hblks 3 (by simp [pushDispatchBlocks, pushKindBlocks]; omega); simpa [mkPushDispatch, mkPushKindBlocks] using h3
                  have hu8F : Lir.Cond.holds .eq .w64 vTag tagU8Word = false := by
                    simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord, tag_boxed_ne_u8]
                  have hu32F : Lir.Cond.holds .eq .w64 vTag tagU32Word = false := by
                    simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch, ArrKind.tagWord, tag_boxed_ne_u32]
                  have hw6b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 6, pos := 1, env := wEnv9 } :: c₁' :: rest₁ } =
                      .next { mem, ctx, stack := { wFr0 with label := 12, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_br hr.wrapPush (wrapPushAdaptive_b6 (adaptiveFns l)) (by simp) rfl (by simp [Lir.Arg.eval, hw9_9]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                    rw [hu8F]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapPushAdaptive_b12 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                  have hw12b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 12, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } =
                      .next { mem, ctx, stack := { wFr0 with label := 16, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_br hr.wrapPush (wrapPushAdaptive_b12 (adaptiveFns l)) rfl rfl (by simp [Lir.Arg.eval, hw9_9]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                    rw [hu32F]; simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) (wrapPushAdaptive_b16 (adaptiveFns l)) (by simp [Lir.bindParams]; try rfl)]; simp [wFr0]
                  let pFr0 : Lir.Frame := { fn := (adaptiveFns l).boxed.push, label := 0, pos := 0, env := (({} : Lir.Env).insert 0 vArr).insert 1 vVal }
                  let wFr16 : Lir.Frame := { wFr0 with label := 16, pos := 1, env := wEnv9, dsts := [27] }
                  have hw16c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 16, pos := 0, env := wEnv9 } :: c₁' :: rest₁ } =
                      .next { mem, ctx, stack := pFr0 :: wFr16 :: c₁' :: rest₁ } true := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_call (fr := { wFr0 with label := 16, pos := 0, env := wEnv9 }) (vs := [vArr, vVal]) hr.wrapPush (wrapPushAdaptive_b16 (adaptiveFns l)) (by simp) rfl
                      (by simp [Lir.evalArgs, Lir.Arg.eval, hw9_0, hw9_1]; try rfl)
                      (by simp [Lir.enter, adaptiveFns, hr.opsPush, Ops.push, Lir.bindParams, pFr0])
                  have hrawToPush : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: c₁' :: rest₁ } 1
                      { mem, ctx, stack := pFr0 :: wFr16 :: c₁' :: rest₁ } :=
                    hrawTo6.trans (.free hw6b (.free hw12b (.single hw16c)))
                  rcases opsPush_header_load_stuck (mem := mem) (ctx := ctx) (vArr := vArr) (vElem := vVal)
                    (caller := wFr16) (rest := c₁' :: rest₁) hr.opsPush with hstk | ⟨sz, cap, rc, hsz, hcap, hrc⟩
                  · exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToPush hstk))
                  · have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                        .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } false := by
                      apply Lir.semStep_next.mpr
                      rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                      rw [hneF]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hRc (by simp [Lir.bindParams]; try rfl)]
                      simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 1 ≤ cur))]
                    let e3a := env.insert tmp sz
                    let e3b := e3a.insert (tmp + 1) cap
                    let e3 := e3b.insert (tmp + 2) rc
                    have hag3a : AgreeBelow (freshBase F) fr₁.env e3a := hagE.insert_ge htmpGe sz
                    have hag3b : AgreeBelow (freshBase F) fr₁.env e3b := hag3a.insert_ge (by dsimp only [Lir.VReg] at *; omega) cap
                    have hag3 : AgreeBelow (freshBase F) fr₁.env e3 := hag3b.insert_ge (by dsimp only [Lir.VReg] at *; omega) rc
                    have harr3a : e3a[arr]? = some vArr := by rw [← hag3a arr harrLt]; exact harr₁
                    have harr3b : e3b[arr]? = some vArr := by rw [← hag3b arr harrLt]; exact harr₁
                    have harr3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                    have htVal3 : e3[tVal]? = some vVal := by
                      rw [Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [tVal, Lir.VReg] at *; omega)]; exact htValE
                    have hsz3 : e3[tmp]? = some sz := by
                      rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e3a]
                    have hcap3 : e3[tmp + 1]? = some cap := by
                      rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e3b]
                    have haddrSzE := addr_cell env ctx arr vArr 8 harrE
                    have hs1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 0, env } :: rest₂ } =
                        .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3a } :: rest₂ } false := by
                      apply Lir.semStep_next.mpr
                      exact Lir.step_stmt hF' hRc (by simp) rfl rfl (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrSzE, hsz, e3a])
                    have haddrCap3a := addr_cell e3a ctx arr vArr 16 harr3a
                    have hs1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 1, env := e3a } :: rest₂ } =
                        .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e3b } :: rest₂ } false := by
                      apply Lir.semStep_next.mpr
                      exact Lir.step_stmt hF' hRc (by simp) rfl rfl (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrCap3a, hcap, e3b])
                    have haddrRc3b := addr_cell e3b ctx arr vArr 4 harr3b
                    have hs1c : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 2, env := e3b } :: rest₂ } =
                        .next { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e3 } :: rest₂ } false := by
                      apply Lir.semStep_next.mpr
                      exact Lir.step_stmt hF' hRc (by simp) rfl rfl (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrRc3b, hrc, e3])
                    by_cases huniq : Lir.Cond.holds .eq .w32 rc 0 = true
                    · have huniqNeF : Lir.Cond.holds .ne .w32 rc 0 = false := by rw [cond_ne_iff_not_eq, huniq]; rfl
                      have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e3 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 3, env := e3 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                        rw [huniqNeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hCap (by simp [Lir.bindParams]; try rfl)]
                        simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 2 ≤ cur + 1))]
                      by_cases hroom : Lir.Cond.holds .ult .w64 sz cap = true
                      · have hugeF : Lir.Cond.holds .uge .w64 sz cap = false := by rw [cond_uge_iff_not_ult, hroom]; rfl
                        rcases opsPush_unique_room_cases (ctx := ctx) (rest := c₁' :: rest₁) (caller := wFr16) (rDst := 27) hr.opsPush hsz hcap hrc huniq hroom rfl with hstk | ⟨mem1, mem2, hwr1, hwr2, hstarP⟩
                        · exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hraw1 (reaches_of_star_reaches hrawToPush hstk))
                        · have hw16r : Lir.semStep raw { mem := mem2, ctx, stack := { wFr16 with env := wEnv9.insert 27 vArr, dsts := [] } :: c₁' :: rest₁ } =
                              .next { mem := mem2, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false := by
                            apply Lir.semStep_next.mpr
                            exact Lir.step_ret_caller (vals := [vArr]) hr.wrapPush (wrapPushAdaptive_b16 (adaptiveFns l)) (by simp [wFr16]) rfl
                              (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [c₁', Lir.bindParams]; try rfl)
                          have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } =
                              .next { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e3 } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 0, env := e3 }) hF' hCap rfl rfl (by simp [Lir.Arg.eval, hsz3]; try rfl) (by simp [Lir.Arg.eval, hcap3]; try rfl)]
                            rw [hugeF]; simp only [Bool.false_eq_true, ↓reduceIte]
                            rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hStore (by simp [Lir.bindParams]; try rfl)]
                            simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + 3 ≤ cur + 2))]
                          let e4 := e3.insert (tmp + 3) (sz + 1)
                          have hag4 : AgreeBelow (freshBase F) fr₁.env e4 := hag3.insert_ge (by dsimp only [Lir.VReg] at *; omega) (sz + 1)
                          have harr4 : e4[arr]? = some vArr := by rw [← hag4 arr harrLt]; exact harr₁
                          have haddrElem3 := elemAddr_eval e3 ctx arr tmp vArr sz harr3 hsz3
                          have hs3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 3, pos := 0, env := e3 } :: rest₂ } =
                              .next { mem := mem1, ctx, stack := { fr₂ with label := cur + 3, pos := 1, env := e3 } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                              (by simp [Lir.Stmt.exec, haddrElem3, Lir.Arg.eval, htVal3, ElemKind.scale, X86.Scale.word] at hwr1 ⊢; simp [hwr1])
                          have hs3b : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := cur + 3, pos := 1, env := e3 } :: rest₂ } =
                              .next { mem := mem1, ctx, stack := { fr₂ with label := cur + 3, pos := 2, env := e4 } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hsz3, e4])
                          have haddrSz4 := addr_cell e4 ctx arr vArr 8 harr4
                          have hs3c : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := cur + 3, pos := 2, env := e4 } :: rest₂ } =
                              .next { mem := mem2, ctx, stack := { fr₂ with label := cur + 3, pos := 3, env := e4 } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            exact Lir.step_stmt hF' hStore (by simp) rfl rfl
                              (by simp [cellAddr, Lir.Stmt.exec, haddrSz4, Lir.Arg.eval, e4, hwr2])
                          have hs3j : Lir.semStep inl { mem := mem2, ctx, stack := { fr₂ with label := cur + 3, pos := 3, env := e4 } :: rest₂ } =
                              .next { mem := mem2, ctx, stack := { fr₂ with label := joinLbl, pos := 0, env := e4.insert dst vArr } :: rest₂ } false := by
                            apply Lir.semStep_next.mpr
                            rw [step_jump_ok (fr := { fr₂ with label := cur + 3, pos := 3, env := e4 }) (vals := [vArr]) (ρ' := e4.insert dst vArr) hF' hStore (by simp) rfl
                              (by simp [Lir.evalArgs, Lir.Arg.eval, harr4]; try rfl) hjbGet' (by simp [hjbParams, Lir.bindParams]; try rfl)]
                            simp [decide_eq_false (by dsimp only [joinLbl, slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(joinLbl ≤ cur + 3))]
                          exact .sync hraw1 (hrawToPush.trans (hstarP.trans (.single hw16r))) hinl0a
                            (hto.trans (.free hbr (.free hs1a (.free hs1b (.free hs1c (.free hbr1 (.free hbr2 (.free hs3a (.free hs3b (.free hs3c (.single hs3j))))))))))) (by simp)
                            ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag4.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                      · have hugeT : Lir.Cond.holds .uge .w64 sz cap = true := by rw [cond_uge_iff_not_ult]; simp [hroom]
                        have hbr2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 2, pos := 0, env := e3 } :: rest₂ } =
                            .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e3 } :: rest₂ } false := by
                          apply Lir.semStep_next.mpr
                          rw [Lir.step_br (fr := { fr₂ with label := cur + 2, pos := 0, env := e3 }) hF' hCap rfl rfl (by simp [Lir.Arg.eval, hsz3]; try rfl) (by simp [Lir.Arg.eval, hcap3]; try rfl)]
                          rw [hugeT]; simp only [↓reduceIte]
                          rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                          simp [decide_eq_false (by dsimp only [slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 2))]
                        exact mkColdSync e3 hag3 htVal3 (hto.trans (.free hbr (.free hs1a (.free hs1b (.free hs1c (.free hbr1 (.single hbr2)))))))
                    · have huniqNeT : Lir.Cond.holds .ne .w32 rc 0 = true := by rw [cond_ne_iff_not_eq]; simp [huniq]
                      have hbr1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur + 1, pos := 3, env := e3 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := slowLbl, pos := 0, env := e3 } :: rest₂ } false := by
                        apply Lir.semStep_next.mpr
                        rw [Lir.step_br (fr := { fr₂ with label := cur + 1, pos := 3, env := e3 }) hF' hRc (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                        rw [huniqNeT]; simp only [↓reduceIte]
                        rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl)]
                        simp [decide_eq_false (by dsimp only [slowLbl, pushKindBlocks, Lir.Label] at hcur' ⊢; omega : ¬(slowLbl ≤ cur + 1))]
                      exact mkColdSync e3 hag3 htVal3 (hto.trans (.free hbr (.free hs1a (.free hs1b (.free hs1c (.single hbr1))))))
              · have hneT : Lir.Cond.holds .ne .w64 vTag k.tagWord = true := by
                  simp [Lir.Cond.holds, X86.Encode.truncate64, hmatch]
                obtain ⟨nb, hnb, hnbP⟩ := hNextBlk
                have hbr : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := cur, pos := pre.size, env } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := cur + pushKindBlocks k, pos := 0, env } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_br (fr := { fr₂ with label := cur, pos := pre.size, env }) hF' hCheck rfl rfl (by simp [Lir.Arg.eval, htTagE]; try rfl) (by simp [Lir.Arg.eval]; try rfl)]
                  rw [hneT]; simp only [↓reduceIte]
                  rw [Lir.takeEdge_ok (by simp [Lir.evalArgs]; try rfl) hnb (by simp [hnbP, Lir.bindParams]; try rfl)]
                  simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(cur + pushKindBlocks k ≤ cur))]
                have hblks' : ∀ j, j < pushDispatchBlocks rest →
                    (inlineFuncWith l h F).blocks[cur + pushKindBlocks k + j]? =
                      (mkPushDispatch arr tVal tTag B.cold slowLbl joinLbl #[] (cur + pushKindBlocks k) (tmp + 6) rest)[j]? := by
                  intro j hj
                  have h2 := hblks (pushKindBlocks k + j) (by simp [pushDispatchBlocks]; omega)
                  rw [show cur + (pushKindBlocks k + j) = cur + pushKindBlocks k + j by omega] at h2
                  rw [mkPushDispatch, List.getElem?_append_right (by simp [mkPushKindBlocks_length]),
                    mkPushKindBlocks_length, Nat.add_sub_cancel_left] at h2
                  exact h2
                exact ih #[] (cur + pushKindBlocks k) (tmp + 6) env (fun _ => rfl) (by simp [pushDispatchBlocks] at hcur; omega) (by omega)
                  hblks' hagE htValE htTagE (hto.trans (.single hbr))
          exact hdispRun (k0 :: ks) #[Lir.Stmt.assign tTag (.load .w16 .zero (cellAddr arr 2))] (fr₂.label + 1) (baseTmp + 3) e1
            (fun h => by cases h) rfl (by omega)
            (fun j hj => hdispBlk j (by rw [hdispLen]; exact hj)) hag1 htValE1 (by simp [e1]) hto1


/-! ## Section 7: Whole-Program Step Matching (`step_match`) -/

private theorem takeEdge_match {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    {F : Lir.Func} {B : Lir.Block}
    {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame} {mem : X86.Memory} {ctx : Lir.Word}
    {env₁ env₂ : Lir.Env} {e : Lir.Edge}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hB : F.blocks[fr₁.label]? = some B)
    (hlblEnd : fr₂.label = newLabel l (hints fr₁.fn) F fr₁.label + blockExtra l (hints fr₁.fn) B)
    (hagree : AgreeBelow (freshBase F) env₁ env₂)
    (hdsts : fr₂.dsts = fr₁.dsts) (hdst0 : fr₁.dsts = [])
    (heLt : edgeMax e 0 < freshBase F)
    (hstep₁ : Lir.step raw { mem, ctx, stack := fr₁ :: rest₁ } =
      Lir.takeEdge F { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ env₁ e)
    (hstep₂ : Lir.step (inlineProgramWith l hints raw) { mem, ctx, stack := fr₂ :: rest₂ } =
      Lir.takeEdge (inlineFuncWith l (hints fr₁.fn) F) { mem, ctx, stack := fr₂ :: rest₂ } fr₂ rest₂ env₂
        (relabelEdge (newLabel l (hints fr₁.fn) F) e))
    (hrest : StackRel l hints raw rest₁ rest₂) :
    MatchedStep l hints raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let h := hints fr₁.fn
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
        obtain ⟨T', hT', hT'p⟩ := ChunkPos.entry_params l h F hT
        have hchg : decide (newLabel l h F e.target ≤ fr₂.label) = decide (e.target ≤ fr₁.label) := by
          rw [hlblEnd]; exact newLabel_end_le_iff l h F hB
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
            .next { mem, ctx, stack := { fr₁ with label := e.target, pos := 0, env := env₁' } :: rest₁ }
              (decide (e.target ≤ fr₁.label)) :=
          Lir.semStep_next.mpr (by rw [hstep₁]; exact Lir.takeEdge_ok hargs hT hbp₁)
        have hs₂ : Lir.semStep (inlineProgramWith l hints raw) { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := newLabel l h F e.target, pos := 0, env := env₂' } :: rest₂ }
              (decide (e.target ≤ fr₁.label)) := by
          apply Lir.semStep_next.mpr
          rw [hstep₂, ← hchg]
          exact Lir.takeEdge_ok (s := { mem, ctx, stack := fr₂ :: rest₂ }) (vals := vs)
            (by simp [relabelEdge, ← hargsEq, hargs]) hT' (by rw [hT'p]; exact hbp₂)
        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
          ⟨rfl, rfl, .cons (.source hlt hfn hF (ChunkPos.entry l h F hT) hag' hdsts) hrest,
            fun _ _ h => by cases h; exact hdst0⟩

set_option maxHeartbeats 800000 in
/-- Every step from a related state pair matches (`MatchedStep`). -/
theorem step_match {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw)
    {s₁ s₂ : Lir.State} (hrel : StateRel l hints raw s₁ s₂) :
    MatchedStep l hints raw s₁ s₂ := by
  let inl := inlineProgramWith l hints raw
  obtain ⟨mem₁, ctx₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, stack₂⟩ := s₂
  obtain ⟨hmem, hctx, hstack, htop⟩ := hrel
  dsimp only at hmem hctx hstack htop
  subst hmem; subst hctx
  cases hstack with
  | nil => exact .rawStuck (by simp [Lir.step])
  | consDecSlow hwrap =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst x inLbl hlt hfn hF hdsts₁ hdsts₂ hfree hfreeBlk hjoinBlk hcpNext hagree hrest'
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, _⟩
    rcases hfree with ⟨hfLbl, hfPos⟩
    obtain ⟨jb, hjbGet, hjbParams, hjbSz, hjbStmt⟩ := hjoinBlk
    have hF' : inl.funcs[c₂.fn]? = some (inlineFuncWith l (hints c₁.fn) F) := by
      rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
    have hrawRet : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := wrapFr :: c₁ :: rs₁ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₁ with env := c₁.env.insert dst 1, dsts := [] } :: rs₁ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_ret_caller (p := raw) (by rw [hwFn]; exact hr.decWrap) (by rw [hwLbl]; exact decWrap_b0 l.decProc)
        (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [hdsts₁, Lir.bindParams]; try rfl)
    have hinlJmp : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := c₂ :: rs₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := inLbl + 5, pos := 0 } :: rs₂ } false := by
      apply Lir.semStep_next.mpr
      rw [step_jump_ok (p := inl) (vals := []) (ρ' := c₂.env) hF' (by rw [hfLbl]; exact hfreeBlk)
        (by simp [hfPos]) rfl (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
      rw [hfLbl]; simp [decide_eq_false (by dsimp only [Lir.Label] at *; omega : ¬(inLbl + 5 ≤ inLbl + 4))]
    have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
      rw [Array.getElem?_eq_getElem hjbSz] at hjbStmt; exact Option.some.inj hjbStmt
    have hinlAsgn : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := inLbl + 5, pos := 0 } :: rs₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := inLbl + 5, pos := 1, env := c₂.env.insert dst 1 } :: rs₂ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt (p := inl) hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval])
    exact .sync hrawRet (.refl _) hinlJmp (.single hinlAsgn) (by simp)
      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdsts₂) hrest',
        fun _ _ h => by cases h; rfl⟩
  | consArrSetDec hwrap =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst arr tOld vArr decLbl joinLbl hlt hfn hF hdsts₁ hdsts₂ hdecPos hltLbl hdecBlk harr hjoinBlk hcpNext hagree hrest'
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, _, hw17⟩
    rcases hdecPos with ⟨hdLbl, hdPos⟩
    obtain ⟨jb, hjbGet, hjbParams⟩ := hjoinBlk
    have hF' : inl.funcs[c₂.fn]? = some (inlineFuncWith l (hints c₁.fn) F) := by
      rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
    have hrawRet : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := wrapFr :: c₁ :: rs₁ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₁ with env := c₁.env.insert dst vArr, dsts := [] } :: rs₁ } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_ret_caller (p := raw) (by rw [hwFn]; exact hr.wrapSet) (by rw [hwLbl]; exact wrapSetAdaptive_b13 (adaptiveFns l))
        (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, hw17]; try rfl) (by simp [hdsts₁, Lir.bindParams]; try rfl)
    have hinlJmp : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := c₂ :: rs₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := joinLbl, pos := 0, env := c₂.env.insert dst vArr } :: rs₂ } false := by
      apply Lir.semStep_next.mpr
      rw [step_jump_ok (p := inl) (vals := [vArr]) (ρ' := c₂.env.insert dst vArr) hF'
        (by rw [hdLbl]; exact hdecBlk) (by simp [hdPos]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, harr]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)]
      rw [hdLbl]; simp [decide_eq_false (Nat.not_le.mpr hltLbl)]
    exact .sync hrawRet (.refl _) hinlJmp (.refl _) (by simp)
      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst vArr) hdsts₂) hrest',
        fun _ _ h => by cases h; rfl⟩
  | consColdRedirect _ _ _ hdsts₁ =>
    have h0 := htop _ _ rfl
    rw [hdsts₁] at h0; cases h0
  | consColdGetInc _ _ _ _ _ _ _ hdsts₁ =>
    have h0 := htop _ _ rfl
    rw [hdsts₁] at h0; cases h0
  | cons hfr hrest =>
    rename_i fr₁ fr₂ rest₁ rest₂
    have hdst0 : fr₁.dsts = [] := htop _ _ rfl
    cases hfr with
    | runtime hge =>
      have hget := inlineProgramWith_get_ge l hints raw hge
      cases hF : raw.funcs[fr₁.fn]? with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF])
      | some F =>
        have hF' : inl.funcs[fr₁.fn]? = some F := by rw [hget, hF]
        cases hB : F.blocks[fr₁.label]? with
        | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB])
        | some B =>
          by_cases hpos : fr₁.pos < B.body.size
          · cases hs : B.body[fr₁.pos] with
            | call dsts g as =>
              cases hargs : Lir.evalArgs fr₁.env as with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hs, hargs])
              | some vs =>
                obtain ⟨heFwd, _⟩ := enter_rel l hints raw (g := g) (vs := vs)
                cases hent : Lir.enter raw g vs with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hs, hargs, hent])
                | some callee₁ =>
                  obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
                  have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                      .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: { fr₁ with pos := fr₁.pos + 1, dsts } :: rest₁ } true :=
                    Lir.semStep_next.mpr (Lir.step_call hF hB hpos hs hargs hent)
                  have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                      .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: { fr₁ with pos := fr₁.pos + 1, dsts } :: rest₂ } true :=
                    Lir.semStep_next.mpr (Lir.step_call hF' hB hpos hs hargs hent₂)
                  exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
                    ⟨rfl, rfl, .cons hfrC (.cons (.runtime hge) hrest), fun _ _ h => by cases h; exact hdstC⟩
            | assign _ _ | limb _ _ _ | store _ _ _ =>
              have hnc : B.body[fr₁.pos].isCall = false := by simp [hs, Lir.Stmt.isCall]
              cases hex : B.body[fr₁.pos].exec fr₁.env mem₁ ctx₁ with
              | none => exact .rawStuck (step_stmt_none hF hB hpos rfl hnc hex)
              | some pair =>
                have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                    .next { mem := pair.2, ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := pair.1 } :: rest₁ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF hB hpos rfl hnc hex)
                have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                    .next { mem := pair.2, ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := pair.1 } :: rest₂ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF' hB hpos rfl hnc hex)
                exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
                  ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; exact hdst0⟩
          · have takeEdgeRt : ∀ (env' : Lir.Env) (e : Lir.Edge),
                Lir.step raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                  Lir.takeEdge F { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } fr₁ rest₁ env' e →
                Lir.step inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                  Lir.takeEdge F { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } fr₁ rest₂ env' e →
                MatchedStep l hints raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                  { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } := by
              intro env' e h1 h2
              cases hargs : Lir.evalArgs env' e.args with
              | none => exact .rawStuck (by rw [h1]; unfold Lir.takeEdge; simp [hargs])
              | some vs =>
                cases hT : F.blocks[e.target]? with
                | none => exact .rawStuck (by rw [h1]; unfold Lir.takeEdge; simp [hargs, hT])
                | some T =>
                  cases hbp : Lir.bindParams env' T.params vs with
                  | none => exact .rawStuck (by rw [h1]; unfold Lir.takeEdge; simp [hargs, hT, hbp])
                  | some env'' =>
                    have hs₁ : Lir.semStep raw _ =
                        .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := env'' } :: rest₁ }
                          (decide (e.target ≤ fr₁.label)) :=
                      Lir.semStep_next.mpr (by rw [h1]; exact Lir.takeEdge_ok hargs hT hbp)
                    have hs₂ : Lir.semStep inl _ =
                        .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := env'' } :: rest₂ }
                          (decide (e.target ≤ fr₁.label)) :=
                      Lir.semStep_next.mpr (by rw [h2]; exact Lir.takeEdge_ok hargs hT hbp)
                    exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
                      ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; exact hdst0⟩
            cases ht : B.term with
            | jump e =>
              exact takeEdgeRt fr₁.env e (by unfold Lir.step; simp [hF, hB, hpos, ht]) (by unfold Lir.step; simp [hF', hB, hpos, ht])
            | br c w a b' yes no =>
              cases ha : a.eval fr₁.env with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha])
              | some va =>
                cases hb : b'.eval fr₁.env with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb])
                | some vb =>
                  by_cases hc : c.holds w va vb
                  · exact takeEdgeRt fr₁.env yes (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, hc]) (by unfold Lir.step; simp [hF', hB, hpos, ht, ha, hb, hc])
                  · exact takeEdgeRt fr₁.env no (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, hc]) (by unfold Lir.step; simp [hF', hB, hpos, ht, ha, hb, hc])
            | brOvf op x a b' ok ovf =>
              cases ha : a.eval fr₁.env with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha])
              | some va =>
                cases hb : b'.eval fr₁.env with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb])
                | some vb =>
                  cases hres : op.eval va vb with
                  | mk val ovfFlag =>
                    cases ovfFlag with
                    | true => exact takeEdgeRt (fr₁.env.insert x val) ovf (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, hres]) (by unfold Lir.step; simp [hF', hB, hpos, ht, ha, hb, hres])
                    | false => exact takeEdgeRt (fr₁.env.insert x val) ok (by unfold Lir.step; simp [hF, hB, hpos, ht, ha, hb, hres]) (by unfold Lir.step; simp [hF', hB, hpos, ht, ha, hb, hres])
            | ret as =>
              cases hargs : Lir.evalArgs fr₁.env as with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs])
              | some vs =>
                exact finish_ret_step (hr := hr) (vs := vs)
                  (by unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte, ht, hargs]; try rfl)
                  (by change Lir.step inl _ = _; unfold Lir.step; simp only [hF', hB, hpos, ↓reduceDIte, ht, hargs]; try rfl) hrest
            | tail g as =>
              cases hargs : Lir.evalArgs fr₁.env as with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs])
              | some vs =>
                obtain ⟨heFwd, _⟩ := enter_rel l hints raw (g := g) (vs := vs)
                cases hent : Lir.enter raw g vs with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs, hent])
                | some callee₁ =>
                  obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
                  have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } = .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: rest₁ } true := by
                    apply Lir.semStep_next.mpr; unfold Lir.step; simp [hF, hB, hpos, ht, hargs, hent]
                  have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } = .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: rest₂ } true := by
                    apply Lir.semStep_next.mpr; unfold Lir.step; simp only [hF', hB, hpos, ↓reduceDIte, ht, hargs, Option.bind_eq_bind, Option.bind_some]; dsimp only [inl]; rw [hent₂]
                  exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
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
      let h := hints fr₁.fn
      have hF' : inl.funcs[fr₂.fn]? = some (inlineFuncWith l h F) := by
        rw [hfn, inlineProgramWith_get_lt l hints raw hlt, hF]; rfl
      have hdst₂ : fr₂.dsts = [] := hdsts.trans hdst0
      by_cases hpos : fr₁.pos < B.body.size
      · -- First check whether `(B.body[fr₁.pos], B.body[fr₁.pos + 1])` forms a fused pair!
        have hSingleOrPair :
            (∃ (hpos2 : fr₁.pos + 1 < B.body.size) (fp : ArrPair),
              classifyPair l h B.body[fr₁.pos] B.body[fr₁.pos + 1] = some fp) ∨
            (∀ s2 rest2, B.body.toList.drop (fr₁.pos + 1) = s2 :: rest2 →
              classifyPair l h B.body[fr₁.pos] s2 = none) := by
          by_cases hpos2 : fr₁.pos + 1 < B.body.size
          · cases hcpair : classifyPair l h B.body[fr₁.pos] B.body[fr₁.pos + 1] with
            | some fp => exact Or.inl ⟨hpos2, fp, hcpair⟩
            | none =>
              right
              intro s2 rest2 hdrop
              rw [drop_cons_of_lt hpos2] at hdrop
              cases hdrop; exact hcpair
          · right
            intro s2 rest2 hdrop
            have hge : B.body.toList.length ≤ fr₁.pos + 1 := by simp; omega
            rw [List.drop_eq_nil_of_le hge] at hdrop
            cases hdrop
        rcases hSingleOrPair with ⟨hpos2, fp, hcpair⟩ | hnp
        · cases fp with
          | arrGetInc dst incDst arr idx k0 ks =>
            obtain ⟨wLit, hst1, hst2, hne⟩ := classifyPair_eq_some hcpair
            exact step_arrGetInc_pair hr hlt hfn hF hcp hagree hdst₂ hpos2 hne hst1 hst2 hcpair hrest
        · cases hcls : classify l h B.body[fr₁.pos] with
          | none =>
            obtain ⟨⟨blk, hblk, hinPosLt, hstmt2⟩, hcpNext⟩ := hcp.stmt_none hpos hcls hnp
            have hstmt2' : blk.body[fr₂.pos] = B.body[fr₁.pos] := by
              rw [Array.getElem?_eq_getElem hinPosLt] at hstmt2; exact Option.some.inj hstmt2
            have hstmtLt : stmtMax B.body[fr₁.pos] 0 < freshBase F := by
              have := stmt_le_maxVReg hcp.hB (Array.mem_toList_iff.mpr (Array.getElem_mem hpos))
              unfold freshBase; omega
            have stepLocalSrc : B.body[fr₁.pos].isCall = false →
                MatchedStep l hints raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                  { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } := by
              intro hnc
              cases hexec₁ : B.body[fr₁.pos].exec fr₁.env mem₁ ctx₁ with
              | none => exact .rawStuck (step_stmt_none hF hcp.hB hpos rfl hnc hexec₁)
              | some pair =>
                obtain ⟨env₂', hexec₂, hag'⟩ := (hagree.stmt_exec hstmtLt mem₁ ctx₁).1 pair.1 pair.2 hexec₁
                have hs₁ : Lir.semStep raw _ = .next { mem := pair.2, ctx := ctx₁, stack := { fr₁ with pos := fr₁.pos + 1, env := pair.1 } :: rest₁ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF hcp.hB hpos rfl hnc hexec₁)
                have hs₂ : Lir.semStep inl _ = .next { mem := pair.2, ctx := ctx₁, stack := { fr₂ with pos := fr₂.pos + 1, env := env₂' } :: rest₂ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF' hblk hinPosLt hstmt2' hnc hexec₂)
                exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
                  ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdsts) hrest, fun _ _ h => by cases h; exact hdst0⟩
            cases hs : B.body[fr₁.pos] with
            | assign _ _ => exact stepLocalSrc (by simp [hs, Lir.Stmt.isCall])
            | limb _ _ _ => exact stepLocalSrc (by simp [hs, Lir.Stmt.isCall])
            | store _ _ _ => exact stepLocalSrc (by simp [hs, Lir.Stmt.isCall])
            | call dsts g as =>
              have hargsLt : argsMax as 0 < freshBase F :=
                call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hs]; exact Array.getElem_mem hpos))
              have hargsEq : Lir.evalArgs fr₁.env as = Lir.evalArgs fr₂.env as := hagree.evalArgs_eq hargsLt
              cases hargs : Lir.evalArgs fr₁.env as with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, hs, hargs])
              | some vs =>
                obtain ⟨heFwd, _⟩ := enter_rel l hints raw (g := g) (vs := vs)
                cases hent : Lir.enter raw g vs with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, hs, hargs, hent])
                | some callee₁ =>
                  obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
                  have hs₁ : Lir.semStep raw _ = .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: { fr₁ with pos := fr₁.pos + 1, dsts } :: rest₁ } true :=
                    Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hpos hs hargs hent)
                  have hs₂ : Lir.semStep inl _ = .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: { fr₂ with pos := fr₂.pos + 1, dsts } :: rest₂ } true :=
                    Lir.semStep_next.mpr (Lir.step_call hF' hblk hinPosLt (hstmt2'.trans hs) (hargsEq.symm.trans hargs) hent₂)
                  exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
                    ⟨rfl, rfl, .cons hfrC (.cons (.source hlt hfn hF hcpNext hagree rfl) hrest), fun _ _ h => by cases h; exact hdstC⟩
          | some site =>
            have hcs := classify_eq_some hcls
            cases site with
            | inc dst x =>
              obtain ⟨wLit, hstmt⟩ := hcs
              exact step_inc_site hr hlt hfn hF hcp hagree hdst₂ hpos hstmt hcls hnp hrest
            | dec dst x =>
              exact step_dec_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hnp hrest
            | alloc dst idx lay cls args =>
              obtain ⟨c, hc, hlay, hclsOpt, hlen, hok, hnoDst, hstmt⟩ := hcs
              exact step_alloc_site hr hlt hfn hF hcp hagree hdst₂ hpos hc hlay hclsOpt hok hlen hnoDst hstmt hcls hnp hrest
            | arrEmpty dst cap =>
              exact step_arrEmpty_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hnp hrest
            | arrSize dst arr =>
              exact step_arrSize_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hnp hrest
            | arrGet dst arr idx k0 ks =>
              exact step_arrGet_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hnp hrest
            | arrSet dst arr idx val k0 ks =>
              exact step_arrSet_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hnp hrest
            | arrPush dst arr val k0 ks =>
              exact step_arrPush_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hnp hrest
      · -- At block terminator (`fr₁.pos ≥ B.body.size`)
        obtain ⟨blk, hblk, hlblEnd, hinPosEq, htermEq⟩ := hcp.end_block (Nat.le_of_not_lt hpos)
        have htermLt : termMax B.term 0 < freshBase F := by
          have := term_le_maxVReg hcp.hB; unfold freshBase; omega
        cases ht : B.term with
        | jump e =>
          rw [ht] at htermLt
          exact takeEdge_match hlt hfn hF hcp.hB hlblEnd hagree hdsts hdst0 htermLt
            (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht])
            (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]) hrest
        | br c w a b' yes no =>
          rw [ht] at htermLt
          have haLt : argMax a 0 < freshBase F :=
            Nat.lt_of_le_of_lt (Nat.le_trans (le_argMax b' _) (Nat.le_trans (le_edgeMax yes _) (le_edgeMax no _))) htermLt
          have hbLt : argMax b' 0 < freshBase F := by
            have h1 : argMax b' 0 ≤ argMax b' (argMax a 0) := by cases b' <;> simp [argMax] <;> omega
            exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans (le_edgeMax yes _) (le_edgeMax no _))) htermLt
          have haEq : a.eval fr₁.env = a.eval fr₂.env := hagree.arg_eval haLt
          have hbEq : b'.eval fr₁.env = b'.eval fr₂.env := hagree.arg_eval hbLt
          cases ha : a.eval fr₁.env with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha])
          | some va =>
            cases hb : b'.eval fr₁.env with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb])
            | some vb =>
              have hyesLt : edgeMax yes 0 < freshBase F :=
                (edge_lt_of_chain (Nat.lt_of_le_of_lt (le_edgeMax no _) htermLt)).1
              have hnoLt : edgeMax no 0 < freshBase F := (edge_lt_of_chain htermLt).1
              by_cases hc : c.holds w va vb
              · exact takeEdge_match hlt hfn hF hcp.hB hlblEnd hagree hdsts hdst0 hyesLt
                  (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb, hc])
                  (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [h, ← haEq, ha, ← hbEq, hb, hc]) hrest
              · exact takeEdge_match hlt hfn hF hcp.hB hlblEnd hagree hdsts hdst0 hnoLt
                  (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb, hc])
                  (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [h, ← haEq, ha, ← hbEq, hb, hc]) hrest
        | brOvf op x a b' ok ovf =>
          rw [ht] at htermLt
          have haLt : argMax a 0 < freshBase F := by
            have h1 : argMax a 0 ≤ argMax a (max 0 x) := by cases a <;> simp [argMax] <;> omega
            exact Nat.lt_of_le_of_lt (Nat.le_trans h1
              (Nat.le_trans (le_argMax b' _) (Nat.le_trans (le_edgeMax ok _) (le_edgeMax ovf _)))) htermLt
          have hbLt : argMax b' 0 < freshBase F := by
            have h1 : argMax b' 0 ≤ argMax b' (argMax a (max 0 x)) := by cases b' <;> simp [argMax] <;> omega
            exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans (le_edgeMax ok _) (le_edgeMax ovf _))) htermLt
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
                    (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [h, ← haEq, ha, ← hbEq, hb, hres]) hrest
                | false =>
                  exact takeEdge_match hlt hfn hF hcp.hB hlblEnd (hagree.insert_same x val) hdsts hdst0 hokLt
                    (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb, hres])
                    (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [h, ← haEq, ha, ← hbEq, hb, hres]) hrest
        | ret as =>
          rw [ht] at htermLt
          have hargsEq : Lir.evalArgs fr₁.env as = Lir.evalArgs fr₂.env as := hagree.evalArgs_eq htermLt
          cases hargs : Lir.evalArgs fr₁.env as with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs])
          | some vs =>
            exact finish_ret_step (hr := hr) (vs := vs)
              (by unfold Lir.step; simp only [hF, hcp.hB, hpos, ↓reduceDIte, ht, hargs]; try rfl)
              (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp only [← hargsEq, hargs]; try rfl) hrest
        | tail g as =>
          rw [ht] at htermLt
          have hargsEq : Lir.evalArgs fr₁.env as = Lir.evalArgs fr₂.env as := hagree.evalArgs_eq htermLt
          cases hargs : Lir.evalArgs fr₁.env as with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs])
          | some vs =>
            obtain ⟨heFwd, _⟩ := enter_rel l hints raw (g := g) (vs := vs)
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
              exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
                ⟨rfl, rfl, .cons hfrC hrest, fun _ _ h => by cases h; exact hdstC⟩
        | fail r =>
          refine .sameFinal (r := .resource r) ?_ ?_
          · rw [Lir.semStep]; unfold Lir.step; simp [hF, hcp.hB, hpos, ht]; exact .fail
          · rw [Lir.semStep, Lir.step_fail hF' hblk hinPosEq (by rw [htermEq, ht]; try rfl)]; exact .fail
        | trap =>
          refine .sameFinal (r := .trap) ?_ ?_
          · rw [Lir.semStep]; unfold Lir.step; simp [hF, hcp.hB, hpos, ht]; exact .trap
          · rw [Lir.semStep, Lir.step_trap hF' hblk hinPosEq (by rw [htermEq, ht]; try rfl)]; exact .trap

/-! ## Section 8: Forward/Backward Clocked Runs & Top-Level `inlineProgram_sim` -/

theorem forward_run {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw) :
    ∀ fuel k s₁ s₂ r, StateRel l hints raw s₁ s₂ →
      Sem.runClocked (Lir.semStep raw) fuel k s₁ = r →
      r ≠ .timeout → r ≠ .stuck →
      ∃ k' r₂, Sem.Reaches (Lir.semStep (inlineProgramWith l hints raw)) s₂ k' r₂ ∧ Sem.Result.Refines Eq r r₂ := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro k s₁ s₂ r hrel hrun hnt hns
    have hr1 : Sem.Reaches (Lir.semStep raw) s₁ k r := Sem.runClocked_sound hrun hnt
    cases step_match hr hrel with
    | rawStuck hst =>
      have h2 : Sem.Reaches (Lir.semStep raw) s₁ k .stuck := .final (by rw [Lir.semStep, hst]; exact .stuck)
      exact absurd (hr1.det h2) hns
    | @rawStuckWithin c₁ hc hst =>
      have h2 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) .stuck := hst.mono (by simp) (Nat.le_max_right k c₁)
      have h1 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) r := hr1.mono hnt (Nat.le_max_left k c₁)
      exact absurd (h1.det h2) hns
    | sameFinal hf₁ hf₂ =>
      have heq : r = _ := hr1.det (.final hf₁)
      subst heq
      exact ⟨0, _, .final hf₂, Sem.Result.Refines.refl (fun _ => rfl)⟩
    | @sameOom c₁ c₂ hc hoom₁ hoom₂ =>
      have h2 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) (.resource .heap) := hoom₁.mono (by simp) (Nat.le_max_right k c₁)
      have h1 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) r := hr1.mono hnt (Nat.le_max_left k c₁)
      have heq := h1.det h2
      subst heq
      exact ⟨c₂, .resource .heap, hoom₂, .resource .heap⟩
    | @sameTrap c₁ hc htrap₁ htrap₂ =>
      have h2 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) .trap := htrap₁.mono (by simp) (Nat.le_max_right k c₁)
      have h1 : Sem.Reaches (Lir.semStep raw) s₁ (max k c₁) r := hr1.mono hnt (Nat.le_max_left k c₁)
      have heq := h1.det h2
      subst heq
      exact ⟨0, .trap, htrap₂, .trap⟩
    | sync hs₁ hstar₁ hs₂ hstar₂ _ hrel' =>
      obtain ⟨fuel', k', hflt, _, hrun'⟩ := runClocked_star_inv_lt hs₁ hstar₁ hrun hnt
      obtain ⟨k₂, r₂, hreach₂, href⟩ := ih fuel' hflt k' _ _ r hrel' hrun' hnt hns
      exact ⟨_, r₂, reaches_of_star_reaches (Sem.Star.head hs₂ hstar₂) hreach₂, href⟩

theorem backward_run {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw) :
    ∀ fuel k s₁ s₂ r, StateRel l hints raw s₁ s₂ →
      Sem.runClocked (Lir.semStep (inlineProgramWith l hints raw)) fuel k s₂ = r →
      r ≠ .timeout → (∀ fail, r ≠ .resource fail) →
      ∃ r₁, r₁ ≠ .timeout ∧ Sem.Reaches (Lir.semStep raw) s₁ (k + 4 * fuel) r₁ := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro k s₁ s₂ r hrel hrun hnt hnr
    have hfuelPos : 1 ≤ fuel := by
      cases fuel with
      | zero => simp [Sem.runClocked] at hrun; exact absurd hrun.symm hnt
      | succ _ => omega
    have hr2 : Sem.Reaches (Lir.semStep (inlineProgramWith l hints raw)) s₂ k r := Sem.runClocked_sound hrun hnt
    cases step_match hr hrel with
    | rawStuck hst =>
      exact ⟨.stuck, by simp, .final (by rw [Lir.semStep, hst]; exact .stuck)⟩
    | rawStuckWithin hc hst =>
      exact ⟨.stuck, by simp, hst.mono (by simp) (by omega)⟩
    | sameFinal hf₁ hf₂ =>
      have heq : r = _ := hr2.det (.final hf₂)
      subst heq
      exact ⟨r, hnt, .final hf₁⟩
    | @sameOom c₁ c₂ hc hoom₁ hoom₂ =>
      have h2 := hoom₂.mono (by simp) (Nat.le_max_right k c₂)
      have h1 := hr2.mono hnt (Nat.le_max_left k c₂)
      exact absurd (h1.det h2) (hnr .heap)
    | @sameTrap c₁ hc htrap₁ htrap₂ =>
      exact ⟨.trap, by simp, htrap₁.mono (by simp) (by omega)⟩
    | @sync s₁' s₂' s₁'' s₂'' b₁ b₂ c₁ c₂ hs₁ hstar₁ hs₂ hstar₂ hchg hrel' =>
      obtain ⟨fuel', k', hflt, hkEq, hrun'⟩ := runClocked_star_inv_lt hs₂ hstar₂ hrun hnt
      obtain ⟨r₁, hr₁nt, hreach₁⟩ := ih fuel' hflt k' s₁'' s₂'' r hrel' hrun' hnt hnr
      have htotal := reaches_of_star_reaches (Sem.Star.head hs₁ hstar₁) hreach₁
      exact ⟨r₁, hr₁nt, htotal.mono hr₁nt (by cases b₁ <;> cases b₂ <;> simp at hchg hkEq ⊢ <;> omega)⟩

/-- **Main simulation theorem for `inlineProgramWith l hints`** (parameterized by arbitrary untrusted hints). -/
theorem inlineProgramWith_sim {l : Layout} {hints : Lir.FunId → FuncHints} {raw : Lir.Program}
    (hr : ArrRuntimeFuncs l raw) (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Sem.Sim Eq (fun k => k + 4 * Lir.fuelFor (inlineProgramWith l hints raw) k)
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineProgramWith l hints raw) k args mem ctx) := by
  let inl := inlineProgramWith l hints raw
  have hmain : inl.main = raw.main := rfl
  obtain ⟨heFwd, heNone⟩ := enter_rel l hints raw (g := raw.main) (vs := args)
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
    have hrel : StateRel l hints raw s₁ s₂ :=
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
            have hto₁ : Sem.Reaches (Lir.semStep raw) s₁ (k + 4 * Lir.fuelFor inl k) .timeout :=
              hk ▸ hruns₁ (k + 4 * Lir.fuelFor inl k)
            exact absurd (hreach₁.det hto₁) hr₁nt }

/-- **Main simulation theorem for `inlineProgram l`**. -/
theorem inlineProgram_sim {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Sem.Sim Eq (fun k => k + 4 * Lir.fuelFor (inlineProgram l raw) k)
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineProgram l raw) k args mem ctx) :=
  inlineProgramWith_sim hr args mem ctx

/-- Clock scaling function for the array-inlined LIR program. -/
def arrInlineClock (p : Lir.Program) (k : Nat) : Nat := k + 4 * Lir.fuelFor p k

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
    fun i c hc => IxCC.Cfg.Rc.Proof.Array.arrRaw_alloc_wrapper hlen main i hc ll,
    fun i c hc => IxCC.Cfg.Rc.Proof.Array.arrRaw_alloc_proc hlen main i hc ll,
    (hbase 15 (by omega)).trans rfl,
    (hbase 17 (by omega)).trans rfl,
    (hbase 18 (by omega)).trans rfl,
    (hbase 19 (by omega)).trans rfl,
    (hbase 20 (by omega)).trans rfl,
    (hbase 5 (by omega)).trans rfl,
    (hbase 6 (by omega)).trans rfl,
    (hbase 7 (by omega)).trans rfl,
    (hbase 8 (by omega)).trans rfl,
    (hbase 29 (by omega)).trans rfl,
    (hbase 30 (by omega)).trans rfl,
    (hbase 31 (by omega)).trans rfl,
    (hbase 39 (by omega)).trans rfl,
    (hbase 40 (by omega)).trans rfl,
    (hbase 41 (by omega)).trans rfl,
    by simp [IxCC.Cfg.Rc.Proof.Array.rawPublicArrProgram, ArrayNative.rawProgram, hlen]⟩

/-- `inlineFuncWith` preserves `params` and calling convention `conv` verbatim. -/
theorem inlineFuncWith_params_conv (l : Layout) (h : FuncHints) (F : Lir.Func) :
    (inlineFuncWith l h F).params = F.params ∧ (inlineFuncWith l h F).conv = F.conv :=
  ⟨rfl, rfl⟩

/-- `inlineFunc` preserves `params` and calling convention `conv` verbatim. -/
theorem inlineFunc_params_conv (l : Layout) (F : Lir.Func) :
    (inlineFunc l F).params = F.params ∧ (inlineFunc l F).conv = F.conv :=
  ⟨rfl, rfl⟩

/-- Clock-weakened form of `inlineProgram_sim` for any upper bound `f`. -/
theorem inlineProgram_sim_clock {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word)
    {f : Nat → Nat} (hf : ∀ k, k + 4 * Lir.fuelFor (inlineProgram l raw) k ≤ f k) :
    Sem.Sim Eq f
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineProgram l raw) k args mem ctx) :=
  let hsim := inlineProgram_sim hr args mem ctx
  { forward := hsim.forward
    timeout := fun k hk => by
      apply hsim.timeout k
      by_cases h0 : Lir.eval raw (k + 4 * Lir.fuelFor (inlineProgram l raw) k) args mem ctx = .timeout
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
  unfold inlineProgram inlineProgramWith
  rw [inferProgramHints_push_ge l p.funcs f hle]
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
      have hsz : (p.funcs.mapIdx fun i F => if i < l.sourceCount then inlineFuncWith l (inferProgramHints l p.funcs i) F else F).size = p.funcs.size :=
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
  have hfuel : ∀ k, k + 4 * Lir.fuelFor inl k ≤ arrInlineClock lowered.runtime.program k := fun k => by
    have hle : Lir.fuelFor inl k ≤ Lir.fuelFor lowered.runtime.program k := by
      have h1 := IxCC.Cfg.Rc.Inline.fuelFor_le_split inl k
      rw [← hsplit] at h1
      exact h1
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hle) k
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
