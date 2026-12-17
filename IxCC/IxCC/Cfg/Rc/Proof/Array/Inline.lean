import IxCC.Cfg.Rc.ArrayInline
import IxCC.Cfg.Rc.Proof.Inline

/-! # Semantic Preservation of Certified RC Array Inline Fast Paths (`Cfg.Rc.ArrayInline`)

Proves `ArrayInline.inlineCoreProgram_sim`: for any raw certified RC array LIR program whose
runtime wrappers and procedures match `ArrRuntimeFuncs l raw`, `ArrayInline.inlineCoreProgram l raw`
simulates `raw` with exact result equality (`Eq`) and clock map
`fun k => k + 4 * Lir.fuelFor (ArrayInline.inlineCoreProgram l raw) k`.

Covers all 8 static-kind inlined fast-path sites over arbitrary memory and register environments
(zero heap invariants required):
1. `inc` (`l.incWrapper`) — immediate skip + inline `rc += 1` + cold overflow/static check.
2. `dec` (`l.decWrapper`) — immediate skip + single signed `rc ≤ 0` branch + cold `Gen.decArr`.
3. `alloc` (`l.allocWrapper i`) — free-list pop fast path + cold bump-pointer fallback + header/fields.
4. `arrEmpty` (`arrOpWrapperId l 0`) — evaluates `cap` and returns `1`.
5. `arrSize` (`arrOpWrapperId l 2`) — empty immediate `1` or retagged `load64 [arr + 8]`.
6. `arrGet` (all 5 `ElemKind`s) — empty/OOB trap + direct `load k.width` (zero dispatch, zero call).
7. `arrSet` (all 5 `ElemKind`s) — empty/OOB trap + unique in-place `store k.width` (plus `dec` on
   overwritten `.boxed` element) + cold `Ops.set k` fallback.
8. `arrPush` (all 5 `ElemKind`s) — uniform unique-in-capacity append + cold `wrapPush` fallback. -/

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
  evalIncSite evalAllocReserve writeFieldsMem
  exec_mkFieldStores exec_allocWrapper_stores bindParams_range_lookup
  evalArgs_length evalArgs_insert_not_mem argsContainVReg_false mkFieldStores_length)
open IxCC.Cfg.Rc.Inline.AgreeBelow (edge_lt_of_chain)
open IxCC.Rt.Rc.Array

/-! ## Section 1: Runtime Contract, Kind IDs, & Program Lookups -/

/-- Static `wrapGet` `FunId` in `ArrayNative.rawProgram`. -/
def wrapGetId (l : Layout) : ElemKind → Lir.FunId
  | .boxed => arrOpWrapperId l 3
  | .packed pw => arrPackedWrapperId l pw 1

/-- Static `wrapSet` `FunId` in `ArrayNative.rawProgram`. -/
def wrapSetId (l : Layout) : ElemKind → Lir.FunId
  | .boxed => arrOpWrapperId l 4
  | .packed pw => arrPackedWrapperId l pw 2

/-- Static `Ops.get k` `FunId` in `ArrayNative.rawProgram`. -/
def opsGetId (l : Layout) : ElemKind → Lir.FunId
  | .boxed => (wrapperFns l).get
  | .packed pw => (packedKindFns l pw).get

/-- Static `Ops.push k` `FunId` in `ArrayNative.rawProgram`. -/
def opsPushId (l : Layout) : ElemKind → Lir.FunId
  | .boxed => (wrapperFns l).push
  | .packed pw => (packedKindFns l pw).push

/-- `Ops.Fns` table for element kind `k` in `ArrayNative.rawProgram`. -/
def opsFnsFor (l : Layout) : ElemKind → Ops.Fns
  | .boxed => opsFns l
  | .packed pw => packedOpsFns l pw

/-- Expected static `wrapGet` LIR function for element kind `k`. -/
def wrapGetFunc (l : Layout) : ElemKind → Lir.Func
  | .boxed => wrapGet (wrapperFns l)
  | .packed pw => wrapGetRawK ((staticFns l).forKind (.packed pw)) (.packed pw)

/-- Expected static `wrapSet` LIR function for element kind `k`. -/
def wrapSetFunc (l : Layout) : ElemKind → Lir.Func
  | .boxed => wrapSet (wrapperFns l)
  | .packed pw => wrapSetRawK ((staticFns l).forKind (.packed pw)) (.packed pw)

/-- Expected static `wrapPush` LIR function for element kind `k`. -/
def wrapPushFunc (l : Layout) : ElemKind → Lir.Func
  | .boxed => wrapPush (wrapperFns l)
  | .packed pw => wrapPushRawK ((staticFns l).forKind (.packed pw)) (.packed pw)

/-- Expected count-free push wrapper for packed width `pw` (lane D, D3). -/
def wrapPushUniqFunc (l : Layout) (pw : X86.Width) : Lir.Func :=
  wrapPushUniqRawK ((staticFns l).forKind (.packed pw)) (.packed pw) (opsPushUniqId l pw)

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
  opsSize : p.funcs[(wrapperFns l).size]? = some Ops.size
  wrapGet : ∀ k : ElemKind, p.funcs[wrapGetId l k]? = some (wrapGetFunc l k)
  wrapSet : ∀ k : ElemKind, p.funcs[wrapSetId l k]? = some (wrapSetFunc l k)
  wrapPush : ∀ k : ElemKind, p.funcs[wrapPushId l k]? = some (wrapPushFunc l k)
  opsGet : ∀ k : ElemKind, p.funcs[opsGetId l k]? = some (Ops.get k)
  opsSet : ∀ k : ElemKind, p.funcs[opsSetId l k]? = some (Ops.set (opsFnsFor l k) k)
  opsPush : ∀ k : ElemKind, p.funcs[opsPushId l k]? = some (Ops.push (opsFnsFor l k) k)
  wrapSetUniq : ∀ k : ElemKind, p.funcs[ArrayUniq.setUniqId l k]? =
    some (ArrayUniq.wrapSetUniqFunc l.decProc k)
  wrapEnsureUniq : ∀ k : ElemKind, p.funcs[ArrayUniq.ensureUniqId l k]? =
    some (ArrayUniq.wrapEnsureUniqFunc (staticFns l) k)
  /-- Lane D, D3: the count-free push wrapper and its `Ops.pushUniq`. -/
  wrapPushUniq : ∀ pw : X86.Width, p.funcs[pushUniqWrapId l pw]? = some (wrapPushUniqFunc l pw)
  opsPushUniq : ∀ pw : X86.Width, p.funcs[opsPushUniqId l pw]? =
    some (Ops.pushUniq (packedOpsFns l pw) (.packed pw))
  sourceBound : l.sourceCount ≤ p.funcs.size

theorem inlineCoreProgram_get_lt (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : f < l.sourceCount) :
    (inlineCoreProgram l p).funcs[f]? = (p.funcs[f]?).map (inlineCoreFunc l) := by
  simp only [inlineCoreProgram, Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [hf]

theorem inlineCoreProgram_get_ge (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : l.sourceCount ≤ f) :
    (inlineCoreProgram l p).funcs[f]? = p.funcs[f]? := by
  simp only [inlineCoreProgram, Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [Nat.not_lt.mpr hf]

/-- `inlineCoreFunc` preserves `params` and calling convention `conv` verbatim. -/
theorem inlineCoreFunc_params_conv (l : Layout) (F : Lir.Func) :
    (inlineCoreFunc l F).params = F.params ∧ (inlineCoreFunc l F).conv = F.conv :=
  ⟨rfl, rfl⟩

theorem inlineReuseProgram_get_lt (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : f < l.sourceCount) :
    (inlineReuseProgram l p).funcs[f]? = (p.funcs[f]?).map (inlineReuseFunc l) := by
  simp only [inlineReuseProgram, Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [hf]

theorem inlineReuseProgram_get_ge (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : l.sourceCount ≤ f) :
    (inlineReuseProgram l p).funcs[f]? = p.funcs[f]? := by
  simp only [inlineReuseProgram, Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [Nat.not_lt.mpr hf]

theorem inlineProgram_get_lt (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : f < l.sourceCount) :
    (inlineProgram l p).funcs[f]? = (p.funcs[f]?).map (inlineFunc l) := by
  rw [inlineProgram_eq_mapIdx]
  simp only [Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [hf]

theorem inlineProgram_get_ge (l : Layout) (p : Lir.Program) {f : Lir.FunId} (hf : l.sourceCount ≤ f) :
    (inlineProgram l p).funcs[f]? = p.funcs[f]? := by
  rw [inlineProgram_eq_mapIdx]
  simp only [Array.getElem?_mapIdx]
  cases h : p.funcs[f]? with
  | none => simp
  | some F => simp [Nat.not_lt.mpr hf]

theorem inlineReuseFunc_params_conv (l : Layout) (F : Lir.Func) :
    (inlineReuseFunc l F).params = F.params ∧ (inlineReuseFunc l F).conv = F.conv :=
  ⟨rfl, rfl⟩

/-- `inlineFunc` preserves `params` and calling convention `conv` verbatim. -/
theorem inlineFunc_params_conv (l : Layout) (F : Lir.Func) :
    (inlineFunc l F).params = F.params ∧ (inlineFunc l F).conv = F.conv :=
  ⟨rfl, rfl⟩

private theorem sourceCount_le_decProc (l : Layout) : l.sourceCount ≤ l.decProc := by
  simp [Layout.decProc, Layout.incProc]; omega

private theorem sourceCount_le_opsSetId (l : Layout) (k : ElemKind) :
    l.sourceCount ≤ opsSetId l k := by
  cases k with
  | boxed => simp [opsSetId, wrapperFns, arrBase, Layout.init, Layout.incProc]; omega
  | packed pw =>
    cases pw <;> simp [opsSetId, packedKindFns, arrPackedOpsBase, packedKindIndex, arrBase,
      Layout.init, Layout.incProc] <;> omega

private theorem sourceCount_le_wrapPushId (l : Layout) (k : ElemKind) :
    l.sourceCount ≤ wrapPushId l k := by
  cases k with
  | boxed => simp [wrapPushId, arrOpWrapperId, arrBase, Layout.init, Layout.incProc]; omega
  | packed pw =>
    cases pw <;> simp [wrapPushId, arrPackedWrapperId, arrPackedWrapperBase, packedKindIndex,
      arrBase, Layout.init, Layout.incProc] <;> omega

private theorem inlineCoreProgram_decProc (l : Layout) (p : Lir.Program) (hr : ArrRuntimeFuncs l p) :
    (inlineCoreProgram l p).funcs[l.decProc]? = some Rt.Rc.Gen.decArr := by
  rw [inlineCoreProgram_get_ge l p (sourceCount_le_decProc l)]; exact hr.decProc

private theorem inlineCoreProgram_opsSet (l : Layout) (p : Lir.Program) (hr : ArrRuntimeFuncs l p)
    (k : ElemKind) :
    (inlineCoreProgram l p).funcs[opsSetId l k]? = some (Ops.set (opsFnsFor l k) k) := by
  rw [inlineCoreProgram_get_ge l p (sourceCount_le_opsSetId l k)]; exact hr.opsSet k

private theorem inlineCoreProgram_wrapPush (l : Layout) (p : Lir.Program) (hr : ArrRuntimeFuncs l p)
    (k : ElemKind) :
    (inlineCoreProgram l p).funcs[wrapPushId l k]? = some (wrapPushFunc l k) := by
  rw [inlineCoreProgram_get_ge l p (sourceCount_le_wrapPushId l k)]; exact hr.wrapPush k

private theorem sourceCount_le_pushUniqWrapId (l : Layout) (pw : X86.Width) :
    l.sourceCount ≤ pushUniqWrapId l pw := by
  simp [pushUniqWrapId, arrBase, Layout.init, Layout.incProc]; omega

private theorem inlineCoreProgram_wrapPushUniq (l : Layout) (p : Lir.Program) (hr : ArrRuntimeFuncs l p)
    (pw : X86.Width) :
    (inlineCoreProgram l p).funcs[pushUniqWrapId l pw]? = some (wrapPushUniqFunc l pw) := by
  rw [inlineCoreProgram_get_ge l p (sourceCount_le_pushUniqWrapId l pw)]; exact hr.wrapPushUniq pw

private theorem inlineCoreProgram_wrapEnsureUniq (l : Layout) (p : Lir.Program)
    (hr : ArrRuntimeFuncs l p) (k : ElemKind) :
    (inlineCoreProgram l p).funcs[ArrayUniq.ensureUniqId l k]? =
      some (ArrayUniq.wrapEnsureUniqFunc (staticFns l) k) := by
  rw [inlineCoreProgram_get_ge l p (ArrayUniq.sourceCount_le_ensureUniqId l k)]
  exact hr.wrapEnsureUniq k

/-! ## Section 2: Compact LIR Step Helpers & Word Predicates -/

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
  · simp [decide_eq_true (Nat.le_of_not_lt (of_decide_eq_false h))]
  · simp [decide_eq_false (Nat.not_le_of_gt (of_decide_eq_true h))]

private theorem cond_ne_iff_not_eq (w : Lir.Width) (a b : Lir.Word) :
    Lir.Cond.holds .ne w a b = !Lir.Cond.holds .eq w a b := by
  simp [Lir.Cond.holds, bne]

private theorem cond_ult_of_uge_true {a b : Lir.Word} (h : Lir.Cond.holds .uge .w64 a b = true) :
    Lir.Cond.holds .ult .w64 a b = false := by
  have h1 := cond_uge_iff_not_ult a b; rw [h] at h1
  cases hc : Lir.Cond.holds .ult .w64 a b <;> simp [hc] at h1 ⊢

private theorem cond_ult_of_uge_false {a b : Lir.Word} (h : Lir.Cond.holds .uge .w64 a b = false) :
    Lir.Cond.holds .ult .w64 a b = true := by
  have h1 := cond_uge_iff_not_ult a b; rw [h] at h1
  cases hc : Lir.Cond.holds .ult .w64 a b <;> simp [hc] at h1 ⊢

private theorem cond_eq_of_ne_false {w : Lir.Width} {a b : Lir.Word}
    (h : Lir.Cond.holds .ne w a b = false) : Lir.Cond.holds .eq w a b = true := by
  have h1 := cond_ne_iff_not_eq w a b; rw [h] at h1
  cases hc : Lir.Cond.holds .eq w a b <;> simp [hc] at h1 ⊢

private theorem addr_cell_arr (env : Lir.Env) (ctx : Lir.Word) (x : Lir.VReg) (v : Lir.Word) (d : Int)
    (hx : env[x]? = some v) : Lir.Addr.eval env ctx (cellAddr x d) = some (v + Lir.dispWord d) :=
  addr_cell env ctx x v d hx

private theorem shiftMask_w64_one : ((1 : Lir.Word) &&& Lir.shiftMask .w64) = 1 := by decide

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

private theorem sem_jump_fwd {p : Lir.Program} {mem : X86.Memory} {ctx : Lir.Word} {fr : Lir.Frame}
    {rest : List Lir.Frame} {F : Lir.Func} {B T : Lir.Block} {e : Lir.Edge}
    {vals : List Lir.Word} {ρ' : Lir.Env}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : fr.pos = B.body.size) (ht : B.term = .jump e)
    (ha : Lir.evalArgs fr.env e.args = some vals) (hT : F.blocks[e.target]? = some T)
    (hp : Lir.bindParams fr.env T.params vals = some ρ') (hfwd : fr.label < e.target) :
    Lir.semStep p { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := { fr with label := e.target, pos := 0, env := ρ' } :: rest } false := by
  apply Lir.semStep_next.mpr
  rw [step_jump_ok hf hb hpos ht ha hT hp, decide_eq_false (Nat.not_le.mpr hfwd)]

private theorem sem_br_true_fwd {p : Lir.Program} {mem : X86.Memory} {ctx : Lir.Word} {fr : Lir.Frame}
    {rest : List Lir.Frame} {F : Lir.Func} {B T : Lir.Block}
    {c : Lir.Cond} {w : Lir.Width} {a b : Lir.Arg} {yes no : Lir.Edge}
    {va vb : Lir.Word} {vals : List Lir.Word} {ρ' : Lir.Env}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : fr.pos = B.body.size) (ht : B.term = .br c w a b yes no)
    (ha : a.eval fr.env = some va) (hbv : b.eval fr.env = some vb)
    (hc : c.holds w va vb = true)
    (hargs : Lir.evalArgs fr.env yes.args = some vals)
    (hT : F.blocks[yes.target]? = some T)
    (hp : Lir.bindParams fr.env T.params vals = some ρ')
    (hfwd : fr.label < yes.target) :
    Lir.semStep p { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := { fr with label := yes.target, pos := 0, env := ρ' } :: rest } false := by
  apply Lir.semStep_next.mpr
  rw [Lir.step_br hf hb hpos ht ha hbv, hc]; simp only [↓reduceIte]
  rw [Lir.takeEdge_ok hargs hT hp, decide_eq_false (Nat.not_le.mpr hfwd)]

private theorem sem_br_false_fwd {p : Lir.Program} {mem : X86.Memory} {ctx : Lir.Word} {fr : Lir.Frame}
    {rest : List Lir.Frame} {F : Lir.Func} {B T : Lir.Block}
    {c : Lir.Cond} {w : Lir.Width} {a b : Lir.Arg} {yes no : Lir.Edge}
    {va vb : Lir.Word} {vals : List Lir.Word} {ρ' : Lir.Env}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : fr.pos = B.body.size) (ht : B.term = .br c w a b yes no)
    (ha : a.eval fr.env = some va) (hbv : b.eval fr.env = some vb)
    (hc : c.holds w va vb = false)
    (hargs : Lir.evalArgs fr.env no.args = some vals)
    (hT : F.blocks[no.target]? = some T)
    (hp : Lir.bindParams fr.env T.params vals = some ρ')
    (hfwd : fr.label < no.target) :
    Lir.semStep p { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := { fr with label := no.target, pos := 0, env := ρ' } :: rest } false := by
  apply Lir.semStep_next.mpr
  rw [Lir.step_br hf hb hpos ht ha hbv, hc]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Lir.takeEdge_ok hargs hT hp, decide_eq_false (Nat.not_le.mpr hfwd)]

private theorem evalArgs_2 {env : Lir.Env} {arr : Lir.VReg} {a : Lir.Arg} {va vb : Lir.Word}
    (h1 : env[arr]? = some va) (h2 : a.eval env = some vb) :
    Lir.evalArgs env [.v arr, a] = some [va, vb] := by
  simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil, h2]
  simp [Lir.Arg.eval, h1]

private theorem evalArgs_2_none {env : Lir.Env} {arr : Lir.VReg} {a : Lir.Arg} {va : Lir.Word}
    (h1 : env[arr]? = some va) (h2 : a.eval env = none) :
    Lir.evalArgs env [.v arr, a] = none := by
  simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil, h2]
  simp [Lir.Arg.eval, h1]

private theorem evalArgs_3 {env : Lir.Env} {arr : Lir.VReg} {a b : Lir.Arg} {va vb vc : Lir.Word}
    (h1 : env[arr]? = some va) (h2 : a.eval env = some vb) (h3 : b.eval env = some vc) :
    Lir.evalArgs env [.v arr, a, b] = some [va, vb, vc] := by
  simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil, h2, h3]
  simp [Lir.Arg.eval, h1]

private theorem evalArgs_3_none2 {env : Lir.Env} {arr : Lir.VReg} {a b : Lir.Arg} {va : Lir.Word}
    (h1 : env[arr]? = some va) (h2 : a.eval env = none) :
    Lir.evalArgs env [.v arr, a, b] = none := by
  simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil, h2]
  simp [Lir.Arg.eval, h1]

private theorem evalArgs_3_none3 {env : Lir.Env} {arr : Lir.VReg} {a b : Lir.Arg} {va vb : Lir.Word}
    (h1 : env[arr]? = some va) (h2 : a.eval env = some vb) (h3 : b.eval env = none) :
    Lir.evalArgs env [.v arr, a, b] = none := by
  simp only [Lir.evalArgs, List.mapM_cons, List.mapM_nil, h2, h3]
  simp [Lir.Arg.eval, h1]

private theorem step_stmt_none {p : Lir.Program} {mem : X86.Memory} {ctx : Lir.Word} {fr : Lir.Frame}
    {rest : List Lir.Frame} {F : Lir.Func} {B : Lir.Block} {s : Lir.Stmt}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size) (hs : B.body[fr.pos] = s) (hnc : s.isCall = false)
    (hx : s.exec fr.env mem ctx = none) :
    Lir.step p { mem, ctx, stack := fr :: rest } = .stuck := by
  unfold Lir.step; simp only [hf, hb, hpos, ↓reduceDIte, hs]
  cases s with
  | call => simp [Lir.Stmt.isCall] at hnc
  | assign _ _ | limb _ _ _ | store _ _ _ => simp [hx]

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

/-- The decoded index: `ror (w - 1), 1` of a boxed (tagged) index word, the raw word otherwise. -/
private def untagIdx (k : ElemKind) (vIdx : Lir.Word) : Lir.Word :=
  if k.isBoxed then Lir.rorWord .w64 (X86.Width.truncate .w64 (vIdx - 1)) (1 &&& Lir.shiftMask .w64)
  else vIdx

/-- The environment after the decode's scratch statement `tX := w - 1` (boxed only). -/
private def idxPreEnv (k : ElemKind) (tX : Lir.VReg) (env : Lir.Env) (vIdx : Lir.Word) : Lir.Env :=
  if k.isBoxed then env.insert tX (X86.Width.truncate .w64 (vIdx - 1)) else env

private theorem idxPreEnv_get_lt {k : ElemKind} {tX : Lir.VReg} {env : Lir.Env} {vIdx : Lir.Word}
    {r : Lir.VReg} (hr : r < tX) : (idxPreEnv k tX env vIdx)[r]? = env[r]? := by
  unfold idxPreEnv
  split
  · exact Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)
  · rfl

private theorem agree_idxPreEnv {bound : Nat} {e₁ e₂ : Lir.Env} (h : AgreeBelow bound e₁ e₂)
    (k : ElemKind) {tX : Lir.VReg} (ht : bound ≤ tX) (vIdx : Lir.Word) :
    AgreeBelow bound e₁ (idxPreEnv k tX e₂ vIdx) := by
  unfold idxPreEnv
  split
  · exact h.insert_ge ht _
  · exact h

private theorem body_at {xs : Array Lir.Stmt} {pre post : List Lir.Stmt} {s : Lir.Stmt} {n : Nat}
    (hb : xs.toList = pre ++ s :: post) (hn : n = pre.length) :
    ∃ h : n < xs.size, xs[n] = s := by
  have hsz : xs.size = pre.length + 1 + post.length := by
    rw [← Array.length_toList, hb, List.length_append, List.length_cons]; omega
  have hlt : n < xs.size := by omega
  refine ⟨hlt, ?_⟩
  have : xs.toList[n]? = some s := by rw [hb, hn]; simp
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at this
  exact Option.some.inj this

/-- Running the index decode `idxDecodeRev k t0 tX idx` (one statement for a packed index, two for a
boxed one) from its first statement: the first step, then free steps to the statement after it. -/
private theorem idxDecode_steps {p : Lir.Program} {mem : X86.Memory} {ctx : Lir.Word}
    {fr : Lir.Frame} {rest : List Lir.Frame} {F : Lir.Func} {B : Lir.Block} (k : ElemKind)
    (t0 tX : Lir.VReg) (idx : Lir.Arg) (acc tail : List Lir.Stmt) {vIdx : Lir.Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hbody : B.body.toList = acc.reverse ++ (idxDecodeRev k t0 tX idx).reverse ++ tail)
    (hpos : fr.pos = acc.length) (hidx : idx.eval fr.env = some vIdx) :
    ∃ s', Lir.semStep p { mem, ctx, stack := fr :: rest } = .next s' false ∧
      Sem.Star (Lir.semStep p) s' 0
        { mem, ctx, stack := ({ fr with pos := fr.pos + (idxDecodeRev k t0 tX idx).length, env := (idxPreEnv k tX fr.env vIdx).insert t0 (untagIdx k vIdx) } : Lir.Frame) :: rest } := by
  cases k with
  | boxed =>
    simp only [idxDecodeRev, ElemKind.isBoxed, ↓reduceIte, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.append_assoc] at hbody
    obtain ⟨h0, hs0⟩ := body_at (n := fr.pos) hbody (by rw [hpos, List.length_reverse])
    obtain ⟨h1, hs1⟩ := body_at (xs := B.body) (pre := acc.reverse ++ [.assign tX (.bin .sub .w64 idx (.imm 1))])
      (s := .assign t0 (.bin .ror .w64 (.v tX) (.imm 1))) (post := tail) (by rw [hbody]; simp) (n := fr.pos + 1) (by simp [hpos])
    refine ⟨_, Lir.semStep_next.mpr (Lir.step_stmt (ρ' := fr.env.insert tX (X86.Width.truncate .w64 (vIdx - 1))) hf hb h0 hs0 rfl
      (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hidx]; rfl)), ?_⟩
    let fr1 : Lir.Frame := { fr with pos := fr.pos + 1, env := fr.env.insert tX (X86.Width.truncate .w64 (vIdx - 1)) }
    refine .free (Lir.semStep_next.mpr (Lir.step_stmt (fr := fr1)
      (ρ' := fr1.env.insert t0 (Lir.rorWord .w64 (X86.Width.truncate .w64 (vIdx - 1)) (1 &&& Lir.shiftMask .w64)))
      hf hb h1 hs1 rfl
      (by
        simp only [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval]
        rw [show fr1.env[tX]? = some (X86.Width.truncate .w64 (vIdx - 1)) by simp [fr1]]
        rfl))) ?_
    simp only [idxPreEnv, untagIdx, idxDecodeRev, ElemKind.isBoxed, ↓reduceIte, List.length_cons,
      List.length_nil]
    exact .refl _
  | packed pw =>
    simp only [idxDecodeRev, ElemKind.isBoxed, Bool.false_eq_true, ↓reduceIte, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append,
      List.append_assoc] at hbody
    obtain ⟨h0, hs0⟩ := body_at (n := fr.pos) hbody (by rw [hpos, List.length_reverse])
    refine ⟨_, Lir.semStep_next.mpr (Lir.step_stmt (ρ' := fr.env.insert t0 vIdx) hf hb h0 hs0 rfl
      (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hidx]; rfl)), ?_⟩
    simp only [idxPreEnv, untagIdx, idxDecodeRev, ElemKind.isBoxed, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil]
    exact .refl _

/-! ## Section 3: `classify` Inversion, Layout, `newLabel`, & `ChunkPos` -/

private theorem decodeGetKind_eq_some {l : Layout} {f : Lir.FunId} {k : ElemKind}
    (h : decodeGetKind l f = some k) : f = wrapGetId l k := by
  unfold decodeGetKind at h
  split at h <;> try (cases h; simp_all [wrapGetId])
  split at h <;> try (cases h; simp_all [wrapGetId])
  split at h <;> try (cases h; simp_all [wrapGetId])
  split at h <;> try (cases h; simp_all [wrapGetId])
  split at h <;> cases h <;> simp_all [wrapGetId]

private theorem decodeSetKind_eq_some {l : Layout} {f : Lir.FunId} {k : ElemKind}
    (h : decodeSetKind l f = some k) : f = wrapSetId l k := by
  unfold decodeSetKind at h
  split at h <;> try (cases h; simp_all [wrapSetId])
  split at h <;> try (cases h; simp_all [wrapSetId])
  split at h <;> try (cases h; simp_all [wrapSetId])
  split at h <;> try (cases h; simp_all [wrapSetId])
  split at h <;> cases h <;> simp_all [wrapSetId]

private theorem decodePushKind_eq_some {l : Layout} {f : Lir.FunId} {k : ElemKind}
    (h : decodePushKind l f = some k) : f = wrapPushId l k := by
  unfold decodePushKind at h
  split at h <;> try (cases h; simp_all [wrapPushId])
  split at h <;> try (cases h; simp_all [wrapPushId])
  split at h <;> try (cases h; simp_all [wrapPushId])
  split at h <;> try (cases h; simp_all [wrapPushId])
  split at h <;> cases h <;> simp_all [wrapPushId]

private theorem decodePushUniqWidth_eq_some {l : Layout} {f : Lir.FunId} {pw : X86.Width}
    (h : decodePushUniqWidth l f = some pw) : f = pushUniqWrapId l pw := by
  unfold decodePushUniqWidth at h
  split at h
  · cases h; exact beq_iff_eq.mp ‹_›
  · split at h
    · cases h; exact beq_iff_eq.mp ‹_›
    · split at h
      · cases h; exact beq_iff_eq.mp ‹_›
      · split at h
        · cases h; exact beq_iff_eq.mp ‹_›
        · cases h

private theorem classify_eq_some {l : Layout} {s : Lir.Stmt} {site : ArrSite}
    (hc : classify l s = some site) :
    match site with
    | .inc dst x => ∃ wLit, s = .call [dst] l.incWrapper [.v x, .imm wLit]
    | .dec dst x => s = .call [dst] l.decWrapper [.v x]
    | .alloc dst idx lay cls args =>
      ∃ c, l.ctors[idx]? = some c ∧ lay = Rt.Rc.CellLayout.ofFields c.arity c.tag ∧
        lay.cls? = some cls ∧ args.length = c.arity ∧ lay.ok = true ∧
        argsContainVReg dst args = false ∧ s = .call [dst] (l.allocWrapper idx) args
    | .arrEmpty dst cap => s = .call [dst] (arrOpWrapperId l 0) [cap]
    | .arrSize dst arr => s = .call [dst] (arrOpWrapperId l 2) [.v arr]
    | .arrGet dst arr idx k => s = .call [dst] (wrapGetId l k) [.v arr, idx]
    | .arrSet dst arr idx val k => s = .call [dst] (wrapSetId l k) [.v arr, idx, val]
    | .arrPush dst arr val k => s = .call [dst] (wrapPushId l k) [.v arr, val]
    | .arrSetUniq dst arr idx val k => s = .call [dst] (ArrayUniq.setUniqId l k) [.v arr, idx, val]
    | .arrEnsureUniq dst src k => s = .call [dst] (ArrayUniq.ensureUniqId l k) [.v src]
    | .arrPushUniq dst arr val pw => s = .call [dst] (pushUniqWrapId l pw) [.v arr, val] := by
  unfold classify at hc
  cases s with
  | assign _ _ | limb _ _ _ | store _ _ _ => cases hc
  | call rs f as =>
    match rs with
    | [d] =>
      by_cases h1 : (f == l.incWrapper) = true
      · simp only [h1, ↓reduceIte] at hc; have hf := beq_iff_eq.mp h1
        match as with
        | [.v x, .imm w] => cases hc; exact ⟨w, by subst hf; rfl⟩
        | [] | [_] | .imm _ :: _ | .v _ :: .v _ :: _ | _ :: _ :: _ :: _ => simp at hc
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases h2 : (f == l.decWrapper) = true
        · simp only [h2, ↓reduceIte] at hc; have hf := beq_iff_eq.mp h2
          match as with
          | [.v x] => cases hc; subst hf; rfl
          | [] | [.imm _] | _ :: _ :: _ => simp at hc
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases ha : (decide (l.allocWrapper 0 ≤ f) && decide (f < l.allocWrapper l.ctors.length)) = true
          · simp only [ha, ↓reduceIte] at hc
            have ⟨hle, _⟩ : l.allocWrapper 0 ≤ f ∧ f < l.allocWrapper l.ctors.length := by
              simpa [Bool.and_eq_true, decide_eq_true_eq] using ha
            let idx := f - l.allocWrapper 0
            have hfEq : f = l.allocWrapper idx := by dsimp only [idx, Layout.allocWrapper, Lir.FunId] at hle ⊢; omega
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
                · simp only [hcond, ↓reduceIte, Option.some.injEq] at hc; subst hc
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                  exact ⟨c, hct, rfl, hcls, hcond.1.1, hcond.1.2, hcond.2, congrArg (Lir.Stmt.call [d] · as) hfEq⟩
                · simp [hcond] at hc
          · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hc
            by_cases h3 : (f == arrOpWrapperId l 0) = true
            · simp only [h3, ↓reduceIte] at hc; have hf := beq_iff_eq.mp h3
              match as with
              | [cap] => cases hc; subst hf; rfl
              | [] | _ :: _ :: _ => simp at hc
            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases h4 : (f == arrOpWrapperId l 2) = true
              · simp only [h4, ↓reduceIte] at hc; have hf := beq_iff_eq.mp h4
                match as with
                | [.v arr] => cases hc; subst hf; rfl
                | [] | [.imm _] | _ :: _ :: _ => simp at hc
              · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hc
                cases hg : decodeGetKind l f with
                | some k =>
                  simp only [hg] at hc; have hf := decodeGetKind_eq_some hg
                  match as with
                  | [.v arr, idx] => cases hc; subst hf; rfl
                  | [] | [_] | .imm _ :: _ | _ :: _ :: _ :: _ => simp at hc
                | none =>
                  simp only [hg] at hc
                  cases hs : decodeSetKind l f with
                  | some k =>
                    simp only [hs] at hc; have hf := decodeSetKind_eq_some hs
                    match as with
                    | [.v arr, idx, val] => cases hc; subst hf; rfl
                    | [] | [_] | [_, _] | .imm _ :: _ | _ :: _ :: _ :: _ :: _ => simp at hc
                  | none =>
                    simp only [hs] at hc
                    cases hp : decodePushKind l f with
                    | some k =>
                      simp only [hp] at hc; have hf := decodePushKind_eq_some hp
                      match as with
                      | [.v arr, val] => cases hc; subst hf; rfl
                      | [] | [_] | .imm _ :: _ | _ :: _ :: _ :: _ => simp at hc
                    | none =>
                      simp only [hp] at hc
                      cases hsu : ArrayUniq.decodeSetUniqKind l f with
                      | some k =>
                        simp only [hsu] at hc; have hf := ArrayUniq.decodeSetUniqKind_eq_some hsu
                        match as with
                        | [.v arr, idx, val] => cases hc; subst hf; rfl
                        | [] | [_] | [_, _] | .imm _ :: _ | _ :: _ :: _ :: _ :: _ => simp at hc
                      | none =>
                        simp only [hsu] at hc
                        cases heu : ArrayUniq.decodeEnsureUniqKind l f with
                        | some k =>
                          simp only [heu] at hc; have hf := ArrayUniq.decodeEnsureUniqKind_eq_some heu
                          match as with
                          | [.v src] => cases hc; subst hf; rfl
                          | [] | [.imm _] | _ :: _ :: _ => simp at hc
                        | none =>
                          simp only [heu] at hc
                          cases hpu : decodePushUniqWidth l f with
                          | some pw =>
                            simp only [hpu] at hc; have hf := decodePushUniqWidth_eq_some hpu
                            match as with
                            | [.v arr, val] => cases hc; subst hf; rfl
                            | [] | [_] | .imm _ :: _ | _ :: _ :: _ :: _ => simp at hc
                          | none => simp [hpu] at hc
    | [] | _ :: _ :: _ => simp at hc

private theorem stepSingle_props (l : Layout) (cold : Bool) (s : Lir.Stmt)
    (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    let res := stepSingle l cold s cur nextTmp params acc
    res.1.length = stmtExtra l s ∧
    (res.2.1 : Nat) = cur + stmtExtra l s ∧
    (res.2.2.1 : Nat) = nextTmp + stmtTemps l s := by
  unfold stepSingle stmtExtra stmtTemps
  cases hc : classify l s with
  | none => simp
  | some site =>
    cases site with
    | inc _ _ | dec _ _ | alloc _ _ _ _ _ | arrEmpty _ _ | arrSize _ _ | arrGet _ _ _ _ | arrPush _ _ _ _
    | arrPushUniq _ _ _ _ =>
      simp [siteExtra, siteTemps]
    | arrSet _ _ _ _ k =>
      cases k <;> simp [siteExtra, siteTemps, ElemKind.isBoxed]
    | arrSetUniq dst arr idx val k =>
      exact ArrayUniq.expandArrSetUniq_counts l.decProc cold dst arr idx val k cur nextTmp params acc
    | arrEnsureUniq dst src k =>
      exact ArrayUniq.expandEnsureUniq_counts cold dst src (ArrayUniq.ensureUniqId l k) cur nextTmp params acc

private theorem expandStmts_length (l : Layout) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) (stmts : List Lir.Stmt) :
    ∀ (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt),
      (expandStmts l rel term cold stmts cur nextTmp params acc).1.length =
        1 + stmtsExtra l stmts := by
  induction stmts with
  | nil => intro _ _ _ _; simp [expandStmts, stmtsExtra]
  | cons s rest ih =>
    intro cur nextTmp params acc
    simp only [expandStmts, stmtsExtra]
    have hp := stepSingle_props l cold s cur nextTmp params acc
    dsimp only at hp
    generalize stepSingle l cold s cur nextTmp params acc = res at hp ⊢
    rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
    simp only [List.length_append, ih, hp.1]; omega

private theorem expandBlock_length (l : Layout) (rel : Lir.Label → Lir.Label)
    (cur nextTmp : Nat) (b : Lir.Block) :
    (expandBlock l rel cur nextTmp b).1.length = 1 + blockExtra l b :=
  expandStmts_length l rel b.term b.cold b.body.toList cur nextTmp b.params []

private theorem expandStmts_nextTmp_ge (l : Layout) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) (stmts : List Lir.Stmt) :
    ∀ (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt),
      nextTmp ≤ (expandStmts l rel term cold stmts cur nextTmp params acc).2 := by
  induction stmts with
  | nil => intro _ _ _ _; simp [expandStmts]
  | cons s rest ih =>
    intro cur nextTmp params acc
    simp only [expandStmts]
    have hp := stepSingle_props l cold s cur nextTmp params acc
    dsimp only at hp
    generalize stepSingle l cold s cur nextTmp params acc = res at hp ⊢
    rcases res with ⟨pre, cur', nextTmp', params', acc'⟩
    have hih := ih cur' nextTmp' params' acc'
    dsimp only [Lir.VReg] at hp hih ⊢; omega

private theorem expandBlock_nextTmp_ge (l : Layout) (rel : Lir.Label → Lir.Label)
    (cur nextTmp : Nat) (b : Lir.Block) :
    nextTmp ≤ (expandBlock l rel cur nextTmp b).2 :=
  expandStmts_nextTmp_ge l rel b.term b.cold b.body.toList cur nextTmp b.params []

private theorem list_sum_take_succ (xs : List Nat) {i x : Nat} (hi : xs[i]? = some x) :
    (xs.take (i + 1)).sum = (xs.take i).sum + x := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simp
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [List.take_succ_cons, List.sum_cons, ih hi]; omega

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
        have := ih (Nat.le_of_succ_le_succ h); omega

private theorem newLabel_zero (l : Layout) (F : Lir.Func) : newLabel l F 0 = 0 := by simp [newLabel]

private theorem newLabel_succ (l : Layout) (F : Lir.Func) {i : Nat} {B : Lir.Block}
    (hB : F.blocks[i]? = some B) :
    newLabel l F (i + 1) = newLabel l F i + 1 + blockExtra l B := by
  unfold newLabel
  have hm : (F.blocks.toList.map (blockExtra l))[i]? = some (blockExtra l B) := by
    rw [List.getElem?_map, Array.getElem?_toList, hB]; rfl
  rw [list_sum_take_succ _ hm]; omega

private theorem newLabel_mono (l : Layout) (F : Lir.Func) {i j : Nat} (hij : i ≤ j) :
    newLabel l F i ≤ newLabel l F j := by
  unfold newLabel; have := list_sum_take_mono (F.blocks.toList.map (blockExtra l)) hij; omega

private theorem newLabel_end_le_iff (l : Layout) (F : Lir.Func) {b t : Nat} {B : Lir.Block}
    (hB : F.blocks[b]? = some B) :
    decide (newLabel l F t ≤ newLabel l F b + blockExtra l B) = decide (t ≤ b) := by
  by_cases htb : t ≤ b
  · have h1 := newLabel_mono l F htb
    rw [decide_eq_true htb, decide_eq_true (by omega)]
  · have h1 := newLabel_mono l F (show b + 1 ≤ t by omega)
    rw [newLabel_succ l F hB] at h1
    rw [decide_eq_false htb, decide_eq_false (by omega)]

private theorem expandBlocks_at (l : Layout) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp b : Nat) (B : Lir.Block),
      bs[b]? = some B →
      ∃ baseTmp, nextTmp ≤ baseTmp ∧
        let lbl := cur + b + ((bs.map (blockExtra l)).take b).sum
        ∀ k, k < 1 + blockExtra l B →
          (expandBlocks l rel bs cur nextTmp)[b + ((bs.map (blockExtra l)).take b).sum + k]? =
            (expandBlock l rel lbl baseTmp B).1[k]?
  | [], _, _, _, _, hb => by simp at hb
  | b0 :: bs, cur, nextTmp, 0, B, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb; subst hb
    refine ⟨nextTmp, Nat.le_refl _, fun k hk => ?_⟩
    simp only [expandBlocks, List.take_zero, List.sum_nil, Nat.add_zero, Nat.zero_add]
    rw [List.getElem?_append_left (by rw [expandBlock_length]; exact hk)]
  | b0 :: bs, cur, nextTmp, b' + 1, B, hb => by
    simp only [List.getElem?_cons_succ] at hb
    have hlen0 := expandBlock_length l rel cur nextTmp b0
    have htmp0 := expandBlock_nextTmp_ge l rel cur nextTmp b0
    obtain ⟨baseTmp, htmp1, hget⟩ :=
      expandBlocks_at l rel bs (cur + 1 + blockExtra l b0) (expandBlock l rel cur nextTmp b0).2 b' B hb
    refine ⟨baseTmp, Nat.le_trans htmp0 htmp1, fun k hk => ?_⟩
    simp only [expandBlocks, List.map_cons, List.take_succ_cons, List.sum_cons]
    have hidx : (b' + 1) + (blockExtra l b0 + ((bs.map (blockExtra l)).take b').sum) + k =
        (expandBlock l rel cur nextTmp b0).1.length +
          (b' + ((bs.map (blockExtra l)).take b').sum + k) := by rw [hlen0]; omega
    rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hlbl : cur + (b' + 1) + (blockExtra l b0 + ((bs.map (blockExtra l)).take b').sum) =
        cur + 1 + blockExtra l b0 + b' + ((bs.map (blockExtra l)).take b').sum := by omega
    rw [hlbl]; exact hget k hk

private theorem expandStmts_head_prefix (l : Layout) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool) (stmts : List Lir.Stmt) :
    ∀ (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt),
      ∃ blk tail,
        (expandStmts l rel term cold stmts cur nextTmp params acc).1[0]? = some blk ∧
        blk.params = params ∧
        blk.body.toList = acc.reverse ++ tail := by
  induction stmts with
  | nil => intro _ _ _ _; exact ⟨_, [], rfl, rfl, by simp⟩
  | cons s rest ih =>
    intro cur nextTmp params acc
    simp only [expandStmts]
    cases hc : classify l s with
    | none =>
      simp only [stepSingle, hc, List.nil_append]
      obtain ⟨blk, tail, h0, hp, hb⟩ := ih cur nextTmp params (s :: acc)
      exact ⟨blk, s :: tail, h0, hp, by rw [hb]; simp [List.reverse_cons]⟩
    | some site =>
      cases site with
      | arrEmpty dst cap =>
        simp only [stepSingle, hc, List.nil_append]
        obtain ⟨blk, tail, h0, hp, hb⟩ :=
          ih cur (nextTmp + 1) params (.assign dst (.arg (.imm 1)) :: .assign nextTmp (.arg cap) :: acc)
        exact ⟨blk, .assign nextTmp (.arg cap) :: .assign dst (.arg (.imm 1)) :: tail, h0, hp,
          by rw [hb]; simp [List.reverse_cons, List.append_assoc]⟩
      | inc _ _ | dec _ _ | arrSize _ _ =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [], rfl, rfl, by simp⟩
      | alloc _ _ _ cls _ =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.load .w64 .zero (ctxAddr (Int.ofNat (8 * cls))))],
          rfl, rfl, by simp [List.reverse_cons]⟩
      | arrGet _ _ idx k =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, (idxDecodeRev k nextTmp (nextTmp + 2) idx).reverse, rfl, rfl, by simp⟩
      | arrSet _ _ idx val k =>
        cases k with
        | boxed =>
          simp only [stepSingle, hc, idxDecodeRev, ElemKind.isBoxed, ↓reduceIte, List.cons_append,
            List.getElem?_cons_zero]
          exact ⟨_, [.assign (nextTmp + 7) (.bin .sub .w64 idx (.imm 1)),
            .assign nextTmp (.bin .ror .w64 (.v (nextTmp + 7)) (.imm 1)), .assign (nextTmp + 1) (.arg val)],
            rfl, rfl, by simp [List.reverse_cons, List.append_assoc]⟩
        | packed _ =>
          simp only [stepSingle, hc, idxDecodeRev, ElemKind.isBoxed, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [.assign nextTmp (.arg idx), .assign (nextTmp + 1) (.arg val)],
            rfl, rfl, by simp [List.reverse_cons, List.append_assoc]⟩
      | arrPush _ _ val _ =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.arg val)], rfl, rfl, by simp [List.reverse_cons]⟩
      | arrPushUniq _ _ val _ =>
        simp only [stepSingle, hc, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [.assign nextTmp (.arg val)], rfl, rfl, by simp [List.reverse_cons]⟩
      | arrSetUniq _ _ idx val k =>
        cases k with
        | boxed =>
          simp only [stepSingle, hc, ArrayUniq.expandArrSetUniq, ElemKind.isBoxed, ↓reduceIte,
            List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [.assign (nextTmp + 4) (.bin .sub .w64 idx (.imm 1)),
            .assign nextTmp (.bin .ror .w64 (.v (nextTmp + 4)) (.imm 1)), .assign (nextTmp + 1) (.arg val)],
            rfl, rfl, by simp [List.reverse_cons, List.append_assoc]⟩
        | packed _ =>
          simp only [stepSingle, hc, ArrayUniq.expandArrSetUniq, ElemKind.isBoxed,
            Bool.false_eq_true, ↓reduceIte, List.cons_append, List.getElem?_cons_zero]
          exact ⟨_, [.assign nextTmp (.arg idx), .assign (nextTmp + 1) (.arg val)],
            rfl, rfl, by simp [List.reverse_cons, List.append_assoc]⟩
      | arrEnsureUniq _ _ _ =>
        simp only [stepSingle, hc, ArrayUniq.expandEnsureUniq, List.cons_append, List.getElem?_cons_zero]
        exact ⟨_, [], rfl, rfl, by simp⟩

private structure ChunkPosAt (l : Layout) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat)
    (baseTmp : Lir.VReg) (params : List Lir.VReg) (acc : List Lir.Stmt) : Prop where
  hB : F.blocks[b]? = some B
  hPosLe : rawPos ≤ B.body.size
  hTmpGe : freshBase F ≤ baseTmp
  hInPos : inPos = acc.length
  hInRange : newLabel l F b ≤ inLbl ∧
    inLbl + stmtsExtra l (B.body.toList.drop rawPos) = newLabel l F b + blockExtra l B
  hSlice : ∀ k, k < 1 + stmtsExtra l (B.body.toList.drop rawPos) →
    (inlineCoreFunc l F).blocks[inLbl + k]? =
      (expandStmts l (newLabel l F) B.term B.cold (B.body.toList.drop rawPos)
        inLbl baseTmp params acc).1[k]?

private def ChunkPos (l : Layout) (F : Lir.Func) (b : Lir.Label) (B : Lir.Block)
    (rawPos : Nat) (inLbl : Lir.Label) (inPos : Nat) : Prop :=
  ∃ baseTmp params acc, ChunkPosAt l F b B rawPos inLbl inPos baseTmp params acc

private theorem ChunkPos.hB {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (hcp : ChunkPos l F b B rawPos inLbl inPos) :
    F.blocks[b]? = some B :=
  let ⟨_, _, _, h⟩ := hcp; h.hB

private theorem ChunkPos.entry (l : Layout) (F : Lir.Func) {b : Lir.Label} {B : Lir.Block}
    (hB : F.blocks[b]? = some B) : ChunkPos l F b B 0 (newLabel l F b) 0 := by
  have hBList : F.blocks.toList[b]? = some B := by rw [Array.getElem?_toList]; exact hB
  obtain ⟨baseTmp, htmp, hget⟩ :=
    expandBlocks_at l (newLabel l F) F.blocks.toList 0 (freshBase F) b B hBList
  refine ⟨baseTmp, B.params, [], ⟨hB, Nat.zero_le _, htmp, rfl, ⟨Nat.le_refl _, by simp [blockExtra]⟩, ?_⟩⟩
  intro k hk
  simp only [List.drop_zero, inlineCoreFunc_eq_spec, List.getElem?_toArray]
  simpa [newLabel, expandBlock] using hget k (by simpa [blockExtra] using hk)

private theorem ChunkPos.entry_params (l : Layout) (F : Lir.Func) {b : Lir.Label} {B : Lir.Block}
    (hB : F.blocks[b]? = some B) :
    ∃ blk, (inlineCoreFunc l F).blocks[newLabel l F b]? = some blk ∧ blk.params = B.params := by
  have hBList : F.blocks.toList[b]? = some B := by rw [Array.getElem?_toList]; exact hB
  obtain ⟨baseTmp, _, hget⟩ :=
    expandBlocks_at l (newLabel l F) F.blocks.toList 0 (freshBase F) b B hBList
  have h0 : (inlineCoreFunc l F).blocks[newLabel l F b]? =
      (expandStmts l (newLabel l F) B.term B.cold B.body.toList (newLabel l F b) baseTmp B.params []).1[0]? := by
    simpa [inlineCoreFunc_eq_spec, List.getElem?_toArray, newLabel, expandBlock] using hget 0 (by omega)
  obtain ⟨blk, _, hb0, hp, _⟩ := expandStmts_head_prefix l (newLabel l F) B.term B.cold
    B.body.toList (newLabel l F b) baseTmp B.params []
  rw [h0, hb0]; exact ⟨blk, rfl, hp⟩

private theorem ChunkPos.end_block {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (hcp : ChunkPos l F b B rawPos inLbl inPos)
    (hend : B.body.size ≤ rawPos) :
    ∃ blk, (inlineCoreFunc l F).blocks[inLbl]? = some blk ∧
      inLbl = newLabel l F b + blockExtra l B ∧
      inPos = blk.body.size ∧
      blk.term = relabelTerm (newLabel l F) B.term := by
  obtain ⟨baseTmp, params, acc, hcp⟩ := hcp
  have hdrop : B.body.toList.drop rawPos = [] := List.drop_eq_nil_of_le (by simpa using hend)
  have h0 := hcp.hSlice 0 (by simp [hdrop, stmtsExtra])
  rw [Nat.add_zero, hdrop] at h0
  simp only [expandStmts, List.getElem?_cons_zero] at h0
  have hlbl : inLbl = newLabel l F b + blockExtra l B := by
    have := hcp.hInRange.2; rw [hdrop] at this; simpa [stmtsExtra] using this
  exact ⟨_, h0, hlbl, by simp [hcp.hInPos], rfl⟩

private theorem drop_cons_of_lt {α : Type} {xs : Array α} {i : Nat} (hi : i < xs.size) :
    xs.toList.drop i = xs[i] :: xs.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]; rfl

private theorem ChunkPos.stmt_none {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} (hcp : ChunkPos l F b B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hnone : classify l B.body[rawPos] = none) :
    (∃ blk, (inlineCoreFunc l F).blocks[inLbl]? = some blk ∧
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
    have := congrArg List.length hbody; rw [Array.length_toList] at this
    simp [List.reverse_cons] at this; have := hcp.hInPos; omega
  have hstmt : blk.body[inPos]? = some B.body[rawPos] := by
    rw [← Array.getElem?_toList, hbody]; simp [List.reverse_cons, hcp.hInPos]
  refine ⟨⟨blk, h0, hsz, hstmt⟩, baseTmp, params, B.body[rawPos] :: acc,
    ⟨hcp.hB, by omega, hcp.hTmpGe, by simp [hcp.hInPos], ?_, ?_⟩⟩
  · have hrange := hcp.hInRange; rw [hdrop] at hrange; simpa [stmtsExtra, stmtExtra, hnone] using hrange
  · intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop]; simpa [stmtsExtra, stmtExtra, hnone] using hk)
    rw [hdrop] at hk'; simpa [expandStmts, stepSingle, hnone] using hk'

private theorem ChunkPos.stmt_arrEmpty {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} {dst : Lir.VReg} {cap : Lir.Arg}
    (hcp : ChunkPos l F b B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hc : classify l B.body[rawPos] = some (.arrEmpty dst cap)) :
    (∃ baseTmp blk, freshBase F ≤ baseTmp ∧
      (inlineCoreFunc l F).blocks[inLbl]? = some blk ∧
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
    have := congrArg List.length hbody; rw [Array.length_toList] at this
    simp [List.reverse_cons] at this; have := hcp.hInPos; omega
  have hs0 : blk.body[inPos]? = some (.assign baseTmp (.arg cap)) := by
    rw [← Array.getElem?_toList, hbody]; simp [List.reverse_cons, List.append_assoc, hcp.hInPos]
  have hs1 : blk.body[inPos + 1]? = some (.assign dst (.arg (.imm 1))) := by
    rw [← Array.getElem?_toList, hbody]
    simp only [List.reverse_cons, List.append_assoc, hcp.hInPos]
    rw [List.getElem?_append_right (by simp), List.length_reverse]; simp
  refine ⟨⟨baseTmp, blk, hcp.hTmpGe, h0, hsz, hs0, hs1⟩, baseTmp + 1, params,
    .assign dst (.arg (.imm 1)) :: .assign baseTmp (.arg cap) :: acc,
    ⟨hcp.hB, by omega, by have := hcp.hTmpGe; omega, by simp [hcp.hInPos], ?_, ?_⟩⟩
  · have hrange := hcp.hInRange; rw [hdrop] at hrange; simpa [stmtsExtra, stmtExtra, hc, siteExtra] using hrange
  · intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop]; simpa [stmtsExtra, stmtExtra, hc, siteExtra] using hk)
    rw [hdrop] at hk'; simpa [expandStmts, stepSingle, hc] using hk'

private theorem ChunkPos.stmt_split {l : Layout} {F : Lir.Func} {b : Lir.Label} {B : Lir.Block}
    {rawPos inLbl inPos : Nat} {site : ArrSite}
    (hcp : ChunkPos l F b B rawPos inLbl inPos)
    (hlt : rawPos < B.body.size) (hc : classify l B.body[rawPos] = some site) :
    ∃ baseTmp params acc, freshBase F ≤ baseTmp ∧ inPos = acc.length ∧
      let step := stepSingle l B.cold B.body[rawPos] inLbl baseTmp params acc
      (∀ k, k < siteExtra site → (inlineCoreFunc l F).blocks[inLbl + k]? = step.1[k]?) ∧
      (∃ jb tail, (inlineCoreFunc l F).blocks[inLbl + siteExtra site]? = some jb ∧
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
      (inlineCoreFunc l F).blocks[inLbl + k]? =
        (pre ++ (expandStmts l (newLabel l F) B.term B.cold (B.body.toList.drop (rawPos + 1))
          cur' nextTmp' params' acc').1)[k]? := by
    intro k hk
    have hk' := hcp.hSlice k (by rw [hdrop]; simpa [stmtsExtra, stmtExtra, hc] using hk)
    rw [hdrop] at hk'; simpa [expandStmts, hstep] using hk'
  have hpre : ∀ k, k < siteExtra site → (inlineCoreFunc l F).blocks[inLbl + k]? = pre[k]? := fun k hk => by
    rw [hslice_all k (by omega), List.getElem?_append_left (by omega)]
  have hcpNextAt : ChunkPosAt l F b B (rawPos + 1) (inLbl + siteExtra site) acc'.length nextTmp' params' acc' := by
    refine ⟨hcp.hB, by omega, by have := hcp.hTmpGe; rw [htmp']; omega, rfl, ?_, ?_⟩
    · have hrange := hcp.hInRange
      rw [hdrop] at hrange; simp only [stmtsExtra, stmtExtra, hc] at hrange
      have h2 := hrange.2; rw [← Nat.add_assoc] at h2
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

private inductive FrameRel (l : Layout) (raw : Lir.Program) : Lir.Frame → Lir.Frame → Prop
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

/-- Stack-level correspondence: matching frames plus suspended slow-path call frames:
`dec` → `Gen.decArr`, boxed `arrSet` → `Gen.decArr` (`bDec` or post-`Ops.set` `bSlow`),
boxed `arrSet` → `Ops.set .boxed`, packed `arrSet` → `Ops.set (.packed pw)`,
and `arrPush` → `wrapPushId l k`. -/
private inductive StackRel (l : Layout) (raw : Lir.Program) :
    List Lir.Frame → List Lir.Frame → Prop
  | nil : StackRel l raw [] []
  | cons {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
      (hfr : FrameRel l raw fr₁ fr₂)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (fr₁ :: rest₁) (fr₂ :: rest₂)
  | consDecSlow {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst x : Lir.VReg} {inLbl : Lir.Label}
      (hwrap : wrapFr.fn = l.decWrapper ∧ wrapFr.label = 0 ∧ wrapFr.pos = 1 ∧ wrapFr.dsts = [])
      (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [])
      (hfree : caller₂.label = inLbl + 4 ∧ caller₂.pos = 1)
      (hfreeBlk : (inlineCoreFunc l F).blocks[inLbl + 4]? =
        some { body := #[.call [] l.decProc [.v x]], term := .jump ⟨inLbl + 5, []⟩, cold := true })
      (hjoinBlk : ∃ jb, (inlineCoreFunc l F).blocks[inLbl + 5]? = some jb ∧
        jb.params = [] ∧ 0 < jb.body.size ∧ jb.body[0]? = some (.assign dst (.arg (.imm 1))))
      (hcpNext : ChunkPos l F caller₁.label B caller₁.pos (inLbl + 5) 1)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (wrapFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
  | consArrSetDec {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst retReg : Lir.VReg} {vRet : Lir.Word}
      {decLbl joinLbl : Lir.Label} {decBlk : Lir.Block}
      (hwrap : ∃ wF wB wReg, raw.funcs[wrapFr.fn]? = some wF ∧ wF.blocks[wrapFr.label]? = some wB ∧
        wrapFr.pos = wB.body.size ∧ wrapFr.dsts = [] ∧ wB.term = .ret [.v wReg] ∧
        wrapFr.env[wReg]? = some vRet)
      (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [])
      (hdecPos : caller₂.label = decLbl ∧ caller₂.pos = decBlk.body.size)
      (hltLbl : decLbl < joinLbl)
      (hdecBlk : (inlineCoreFunc l F).blocks[decLbl]? = some decBlk)
      (hdecTerm : decBlk.term = .jump ⟨joinLbl, [.v retReg]⟩)
      (hret : caller₂.env[retReg]? = some vRet)
      (hjoinBlk : ∃ jb, (inlineCoreFunc l F).blocks[joinLbl]? = some jb ∧ jb.params = [dst])
      (hcpNext : ChunkPos l F caller₁.label B caller₁.pos joinLbl 0)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (wrapFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
  | consArrSetBoxedSlow {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst tRes tDrop : Lir.VReg}
      {slowLbl joinLbl : Lir.Label} {slowBlk : Lir.Block}
      (hwrap : wrapFr.fn = arrOpWrapperId l 4 ∧ wrapFr.label = 2 ∧ wrapFr.pos = 3 ∧
        wrapFr.dsts = [4, 5])
      (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [tRes, tDrop])
      (htResGe : freshBase F ≤ tRes) (htDropGe : freshBase F ≤ tDrop) (htNe : tDrop ≠ tRes)
      (hslowPos : caller₂.label = slowLbl ∧ caller₂.pos = 1)
      (hltLbl : slowLbl < joinLbl)
      (hslowBlk : (inlineCoreFunc l F).blocks[slowLbl]? = some slowBlk)
      (hslowSz : slowBlk.body.size = 2)
      (hslowS1 : slowBlk.body[1]? = some (.call [] l.decProc [.v tDrop]))
      (hslowTerm : slowBlk.term = .jump ⟨joinLbl, [.v tRes]⟩)
      (hjoinBlk : ∃ jb, (inlineCoreFunc l F).blocks[joinLbl]? = some jb ∧ jb.params = [dst])
      (hcpNext : ChunkPos l F caller₁.label B caller₁.pos joinLbl 0)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (wrapFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
  | consArrSetPackedSlow {F : Lir.Func} {B : Lir.Block} {wrapFr caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {pw : X86.Width} {dst tRes : Lir.VReg}
      {slowLbl joinLbl : Lir.Label} {slowBlk : Lir.Block}
      (hwrap : wrapFr.fn = wrapSetId l (.packed pw) ∧ wrapFr.label = 2 ∧ wrapFr.pos = 1 ∧
        wrapFr.dsts = [3])
      (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [tRes])
      (htResGe : freshBase F ≤ tRes)
      (hslowPos : caller₂.label = slowLbl ∧ caller₂.pos = 1)
      (hltLbl : slowLbl < joinLbl)
      (hslowBlk : (inlineCoreFunc l F).blocks[slowLbl]? = some slowBlk)
      (hslowSz : slowBlk.body.size = 1)
      (hslowTerm : slowBlk.term = .jump ⟨joinLbl, [.v tRes]⟩)
      (hjoinBlk : ∃ jb, (inlineCoreFunc l F).blocks[joinLbl]? = some jb ∧ jb.params = [dst])
      (hcpNext : ChunkPos l F caller₁.label B caller₁.pos joinLbl 0)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (wrapFr :: caller₁ :: rest₁) (caller₂ :: rest₂)
  | consColdRedirect {F : Lir.Func} {B : Lir.Block} {caller₁ caller₂ : Lir.Frame}
      {rest₁ rest₂ : List Lir.Frame} {dst tmpReg : Lir.VReg} {coldLbl joinLbl : Lir.Label}
      {coldBlk : Lir.Block}
      (hlt : caller₁.fn < l.sourceCount) (hfn : caller₂.fn = caller₁.fn)
      (hF : raw.funcs[caller₁.fn]? = some F)
      (hdsts₁ : caller₁.dsts = [dst]) (hdsts₂ : caller₂.dsts = [tmpReg])
      (htmpGe : freshBase F ≤ tmpReg)
      (hcoldPos : caller₂.label = coldLbl ∧ caller₂.pos = 1)
      (hltLbl : coldLbl < joinLbl)
      (hcoldBlk : (inlineCoreFunc l F).blocks[coldLbl]? = some coldBlk)
      (hcoldSz : coldBlk.body.size = 1)
      (hcoldTerm : coldBlk.term = .jump ⟨joinLbl, [.v tmpReg]⟩)
      (hjoinBlk : ∃ jb, (inlineCoreFunc l F).blocks[joinLbl]? = some jb ∧ jb.params = [dst])
      (hcpNext : ChunkPos l F caller₁.label B caller₁.pos joinLbl 0)
      (hagree : AgreeBelow (freshBase F) caller₁.env caller₂.env)
      (hrest : StackRel l raw rest₁ rest₂) :
      StackRel l raw (caller₁ :: rest₁) (caller₂ :: rest₂)

private structure StateRel (l : Layout) (raw : Lir.Program) (s₁ s₂ : Lir.State) : Prop where
  memEq : s₁.mem = s₂.mem
  ctxEq : s₁.ctx = s₂.ctx
  stack : StackRel l raw s₁.stack s₂.stack
  topDsts : ∀ fr rest, s₁.stack = fr :: rest → fr.dsts = []

private inductive MatchedStep (l : Layout) (raw : Lir.Program) (s₁ s₂ : Lir.State) : Prop
  | rawStuck (h : Lir.step raw s₁ = .stuck)
  | rawStuckWithin {c₁ : Nat} (hc : c₁ ≤ 4) (h : Sem.Reaches (Lir.semStep raw) s₁ c₁ .stuck)
  | sameFinal {r : Sem.Result (List Lir.Word × X86.Memory)}
      (h₁ : Sem.Final (Lir.semStep raw s₁) r)
      (h₂ : Sem.Final (Lir.semStep (inlineCoreProgram l raw) s₂) r)
  | sameOom {c₁ c₂ : Nat} (hc : c₁ ≤ 4)
      (h₁ : Sem.Reaches (Lir.semStep raw) s₁ c₁ (.resource .heap))
      (h₂ : Sem.Reaches (Lir.semStep (inlineCoreProgram l raw)) s₂ c₂ (.resource .heap))
  | sameTrap {c₁ : Nat} (hc : c₁ ≤ 4)
      (h₁ : Sem.Reaches (Lir.semStep raw) s₁ c₁ .trap)
      (h₂ : Sem.Reaches (Lir.semStep (inlineCoreProgram l raw)) s₂ 0 .trap)
  | sync {s₁' s₂' s₁'' s₂'' : Lir.State} {b₁ b₂ : Bool} {c₁ c₂ : Nat}
      (hs₁ : Lir.semStep raw s₁ = .next s₁' b₁)
      (hstar₁ : Sem.Star (Lir.semStep raw) s₁' c₁ s₁'')
      (hs₂ : Lir.semStep (inlineCoreProgram l raw) s₂ = .next s₂' b₂)
      (hstar₂ : Sem.Star (Lir.semStep (inlineCoreProgram l raw)) s₂' c₂ s₂'')
      (hchg : (if b₁ then 1 else 0) + c₁ ≤ (if b₂ then 1 else 0) + c₂ + 4)
      (hrel : StateRel l raw s₁'' s₂'')

/-! ## Section 5: Runtime Block Lemmas, `enter_rel`, & `finish_ret_step` -/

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
private theorem inc_b5 : Rt.Rc.Procs.inc.blocks[5]? = some { term := .ret [] } := rfl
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
private theorem decArr_b10 : Rt.Rc.Gen.decArr.blocks[10]? = some { term := .ret [] } := rfl
private theorem wrapEmpty_b0 : wrapEmpty.blocks[0]? = some { term := .ret [.imm 1] } := rfl
private theorem wrapSize_b0 (t : ArrWrapperFns) : (wrapSize t).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapSize_b1 (t : ArrWrapperFns) : (wrapSize t).blocks[1]? =
    some { term := .ret [.imm 1] } := rfl
private theorem wrapSize_b2 (t : ArrWrapperFns) : (wrapSize t).blocks[2]? =
    some { body := #[.call [1] t.size [.v 0],
                     .assign 2 (.bin .shl .w64 (.v 1) (.imm 1)),
                     .assign 3 (.bin .or .w64 (.v 2) (.imm 1))],
           term := .ret [.v 3] } := rfl
private theorem opsSize_b0 : Ops.size.blocks[0]? =
    some { body := #[.assign 1 (.load .w64 .zero (cellAddr 0 8))], term := .ret [.v 1] } := rfl
private theorem wrapGetFunc_params (l : Layout) (k : ElemKind) : (wrapGetFunc l k).params = [0, 1] := by
  cases k <;> rfl
private theorem wrapGetFunc_b0 (l : Layout) (k : ElemKind) : (wrapGetFunc l k).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := by cases k <;> rfl
private theorem wrapGetFunc_b1 (l : Layout) (k : ElemKind) : (wrapGetFunc l k).blocks[1]? =
    some { term := .trap, cold := true } := by cases k <;> rfl
private theorem wrapGet_b2 (l : Layout) : (wrapGetFunc l .boxed).blocks[2]? =
    some { body := #[.assign 4 (.bin .sub .w64 (.v 1) (.imm 1)),
                     .assign 2 (.bin .ror .w64 (.v 4) (.imm 1)),
                     .call [3] (opsGetId l .boxed) [.v 0, .v 2]],
           term := .ret [.v 3] } := rfl
private theorem wrapGetRaw_b2 (l : Layout) (pw : X86.Width) : (wrapGetFunc l (.packed pw)).blocks[2]? =
    some { body := #[.call [2] (opsGetId l (.packed pw)) [.v 0, .v 1]], term := .ret [.v 2] } := by
  cases pw <;> rfl
private theorem wrapGetFunc_b2_params (l : Layout) (k : ElemKind) :
    ∃ blk, (wrapGetFunc l k).blocks[2]? = some blk ∧ blk.params = [] := by
  cases k with
  | boxed => exact ⟨_, wrapGet_b2 l, rfl⟩
  | packed pw => exact ⟨_, wrapGetRaw_b2 l pw, rfl⟩
private theorem wrapSetFunc_params (l : Layout) (k : ElemKind) : (wrapSetFunc l k).params = [0, 1, 2] := by
  cases k <;> rfl
private theorem opsGet_b0 (k : ElemKind) : (Ops.get k).blocks[0]? =
    some { body := #[.assign 2 (.load .w64 .zero (cellAddr 0 8))],
           term := .br .ult .w64 (.v 1) (.v 2) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem opsGet_b1 (k : ElemKind) : (Ops.get k).blocks[1]? =
    some { body := #[.assign 3 (.load k.width .zero (Ops.elemAt k 0 1))],
           term := .ret [.v 3] } := rfl
private theorem opsGet_b2 (k : ElemKind) : (Ops.get k).blocks[2]? =
    some { term := .trap, cold := true } := rfl
private theorem wrapSet_b0 (l : Layout) : (wrapSetFunc l .boxed).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapSet_b1 (l : Layout) : (wrapSetFunc l .boxed).blocks[1]? =
    some { term := .trap, cold := true } := rfl
private theorem wrapSet_b2 (l : Layout) : (wrapSetFunc l .boxed).blocks[2]? =
    some { body := #[.assign 6 (.bin .sub .w64 (.v 1) (.imm 1)),
                     .assign 3 (.bin .ror .w64 (.v 6) (.imm 1)),
                     .call [4, 5] (opsSetId l .boxed) [.v 0, .v 3, .v 2],
                     .call [] l.decProc [.v 5]],
           term := .ret [.v 4] } := rfl
private theorem wrapSetRaw_b0 (l : Layout) (pw : X86.Width) : (wrapSetFunc l (.packed pw)).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := by cases pw <;> rfl
private theorem wrapSetRaw_b1 (l : Layout) (pw : X86.Width) : (wrapSetFunc l (.packed pw)).blocks[1]? =
    some { term := .trap, cold := true } := by cases pw <;> rfl
private theorem wrapSetRaw_b2 (l : Layout) (pw : X86.Width) : (wrapSetFunc l (.packed pw)).blocks[2]? =
    some { body := #[.call [3] (opsSetId l (.packed pw)) [.v 0, .v 1, .v 2]],
           term := .ret [.v 3] } := by cases pw <;> rfl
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
private theorem wrapPushFunc_params (l : Layout) (k : ElemKind) : (wrapPushFunc l k).params = [0, 1] := by
  cases k <;> rfl
private theorem wrapPushFunc_b0 (l : Layout) (k : ElemKind) : (wrapPushFunc l k).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := by cases k <;> rfl
private theorem wrapPushFunc_b2 (l : Layout) (k : ElemKind) : (wrapPushFunc l k).blocks[2]? =
    some { body := #[.call [3] (opsPushId l k) [.v 0, .v 1]], term := .ret [.v 3] } := by
  cases k with
  | boxed => rfl
  | packed pw => cases pw <;> rfl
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
private theorem wrapPushUniqFunc_params (l : Layout) (pw : X86.Width) :
    (wrapPushUniqFunc l pw).params = [0, 1] := rfl
private theorem wrapPushUniqFunc_b0 (l : Layout) (pw : X86.Width) : (wrapPushUniqFunc l pw).blocks[0]? =
    some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapPushUniqFunc_b2 (l : Layout) (pw : X86.Width) : (wrapPushUniqFunc l pw).blocks[2]? =
    some { body := #[.call [3] (opsPushUniqId l pw) [.v 0, .v 1]], term := .ret [.v 3] } := rfl
private theorem opsPushUniq_b0 (t : Ops.Fns) (k : ElemKind) : (Ops.pushUniq t k).blocks[0]? =
    some { body := #[.assign 2 (.load .w64 .zero (cellAddr 0 8)),
                     .assign 3 (.load .w64 .zero (cellAddr 0 16))],
           term := .br .ult .w64 (.v 2) (.v 3) ⟨1, []⟩ ⟨2, []⟩ } := rfl
private theorem opsPushUniq_b1 (t : Ops.Fns) (k : ElemKind) : (Ops.pushUniq t k).blocks[1]? =
    some { body := #[.store k.width (Ops.elemAt k 0 2) (.v 1),
                     .assign 5 (.bin .add .w64 (.v 2) (.imm 1)),
                     .store .w64 (cellAddr 0 8) (.v 5)],
           term := .ret [.v 0] } := rfl
private theorem wrapSetUniq_boxed_params (l : Layout) :
    (ArrayUniq.wrapSetUniqFunc l.decProc .boxed).params = [0, 1, 2] := rfl
private theorem wrapSetUniq_boxed_b0 (l : Layout) :
    (ArrayUniq.wrapSetUniqFunc l.decProc .boxed).blocks[0]? =
      some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨4, []⟩ ⟨1, []⟩ } := rfl
private theorem wrapSetUniq_boxed_b1 (l : Layout) :
    (ArrayUniq.wrapSetUniqFunc l.decProc .boxed).blocks[1]? =
      some { body := #[.assign 6 (.bin .sub .w64 (.v 1) (.imm 1)),
                       .assign 3 (.bin .ror .w64 (.v 6) (.imm 1)),
                       .assign 4 (.load .w64 .zero (cellAddr 0 8))],
             term := .br .uge .w64 (.v 3) (.v 4) ⟨4, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapSetUniq_boxed_b2 (l : Layout) :
    (ArrayUniq.wrapSetUniqFunc l.decProc .boxed).blocks[2]? =
      some { body := #[.assign 5 (.load .w64 .zero (Ops.elemAt .boxed 0 3)),
                       .store .w64 (Ops.elemAt .boxed 0 3) (.v 2)],
             term := .br .tnz .w64 (.v 5) (.imm 1) ⟨5, []⟩ ⟨3, []⟩ } := rfl
private theorem wrapSetUniq_boxed_b3 (l : Layout) :
    (ArrayUniq.wrapSetUniqFunc l.decProc .boxed).blocks[3]? =
      some { body := #[.call [] l.decProc [.v 5]], term := .ret [.v 0], cold := true } := rfl
private theorem wrapSetUniq_boxed_b4 (l : Layout) :
    (ArrayUniq.wrapSetUniqFunc l.decProc .boxed).blocks[4]? =
      some { term := .trap, cold := true } := rfl
private theorem wrapSetUniq_boxed_b5 (l : Layout) :
    (ArrayUniq.wrapSetUniqFunc l.decProc .boxed).blocks[5]? =
      some { term := .ret [.v 0] } := rfl
private theorem wrapSetUniq_packed_params (l : Layout) (pw : X86.Width) :
    (ArrayUniq.wrapSetUniqFunc l.decProc (.packed pw)).params = [0, 1, 2] := rfl
private theorem wrapSetUniq_packed_b0 (l : Layout) (pw : X86.Width) :
    (ArrayUniq.wrapSetUniqFunc l.decProc (.packed pw)).blocks[0]? =
      some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨3, []⟩ ⟨1, []⟩ } := rfl
private theorem wrapSetUniq_packed_b1 (l : Layout) (pw : X86.Width) :
    (ArrayUniq.wrapSetUniqFunc l.decProc (.packed pw)).blocks[1]? =
      some { body := #[.assign 3 (.load .w64 .zero (cellAddr 0 8))],
             term := .br .uge .w64 (.v 1) (.v 3) ⟨3, []⟩ ⟨2, []⟩ } := rfl
private theorem wrapSetUniq_packed_b2 (l : Layout) (pw : X86.Width) :
    (ArrayUniq.wrapSetUniqFunc l.decProc (.packed pw)).blocks[2]? =
      some { body := #[.store (ElemKind.packed pw).width (Ops.elemAt (ElemKind.packed pw) 0 1) (.v 2)],
             term := .ret [.v 0] } := rfl
private theorem wrapSetUniq_packed_b3 (l : Layout) (pw : X86.Width) :
    (ArrayUniq.wrapSetUniqFunc l.decProc (.packed pw)).blocks[3]? =
      some { term := .trap, cold := true } := rfl
private theorem wrapEnsureUniq_params (l : Layout) (k : ElemKind) :
    (ArrayUniq.wrapEnsureUniqFunc (staticFns l) k).params = [0] := rfl
private theorem wrapEnsureUniq_b0 (l : Layout) (k : ElemKind) :
    (ArrayUniq.wrapEnsureUniqFunc (staticFns l) k).blocks[0]? =
      some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨3, [.v 0]⟩ ⟨1, []⟩ } := rfl
private theorem wrapEnsureUniq_b1 (l : Layout) (k : ElemKind) :
    (ArrayUniq.wrapEnsureUniqFunc (staticFns l) k).blocks[1]? =
      some { body := #[.assign 1 (.load .w32 .zero (cellAddr 0 4))],
             term := .br .eq .w32 (.v 1) (.imm 0) ⟨3, [.v 0]⟩ ⟨2, []⟩ } := rfl
private theorem wrapEnsureUniq_b3 (l : Layout) (k : ElemKind) :
    (ArrayUniq.wrapEnsureUniqFunc (staticFns l) k).blocks[3]? =
      some { params := [4], term := .ret [.v 4] } := rfl

private theorem enter_rel (l : Layout) (raw : Lir.Program) {g : Lir.FunId} {vs : List Lir.Word} :
    (∀ fr₁, Lir.enter raw g vs = some fr₁ →
      ∃ fr₂, Lir.enter (inlineCoreProgram l raw) g vs = some fr₂ ∧
        FrameRel l raw fr₁ fr₂ ∧ fr₁.dsts = []) ∧
    (Lir.enter raw g vs = none ↔ Lir.enter (inlineCoreProgram l raw) g vs = none) := by
  by_cases hlt : g < l.sourceCount
  · have hget := inlineCoreProgram_get_lt l raw hlt
    cases hF : raw.funcs[g]? with
    | none => simp [Lir.enter, hget, hF]
    | some F =>
      have hF' : (inlineCoreProgram l raw).funcs[g]? = some (inlineCoreFunc l F) := by rw [hget, hF]; rfl
      have hparams : (inlineCoreFunc l F).params = F.params := rfl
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
            have hcp := ChunkPos.entry l F hB; rw [newLabel_zero] at hcp
            exact .source hlt rfl hF hcp AgreeBelow.refl rfl
        · simp [Lir.enter, hF, hF', hparams, hbp]
  · have hge : l.sourceCount ≤ g := Nat.le_of_not_lt hlt
    have hget := inlineCoreProgram_get_ge l raw hge
    cases hF : raw.funcs[g]? with
    | none => simp [Lir.enter, hget, hF]
    | some F =>
      have hF' : (inlineCoreProgram l raw).funcs[g]? = some F := by rw [hget, hF]
      cases hbp : Lir.bindParams {} F.params vs with
      | none => simp [Lir.enter, hF, hF', hbp]
      | some env =>
        constructor
        · intro fr₁ he₁
          simp only [Lir.enter, hF, hbp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at he₁
          subst he₁; exact ⟨_, by simp [Lir.enter, hF', hbp], .runtime hge, rfl⟩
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
    (hstep₂ : Lir.step (inlineCoreProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
      match rest₂ with
      | [] => .done vs mem
      | caller :: rest =>
        match Lir.bindParams caller.env caller.dsts vs with
        | some env' => .next { mem, ctx, stack := { caller with env := env', dsts := [] } :: rest } false
        | none => .stuck)
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  cases hrest with
  | nil =>
    exact .sameFinal (by rw [Lir.semStep, hstep₁]; exact .done) (by rw [Lir.semStep, hstep₂]; exact .done)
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
      have hF' : inl.funcs[c₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
      have hrawRet : Lir.semStep raw { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst 1, dsts := [] } :: rs₁ } false :=
        Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [1]) (by rw [hwFn]; exact hr.decWrap)
          (by rw [hwLbl]; exact decWrap_b0 l.decProc) (by simp [hwPos]) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [hdsts₁, Lir.bindParams]; try rfl))
      have hinlJmp : Lir.semStep inl { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := inLbl + 5, pos := 0, dsts := [] } :: rs₂ } false :=
        sem_jump_fwd (fr := { c₂ with dsts := [] }) (vals := []) (ρ' := c₂.env)
          hF' (by rw [hfLbl]; exact hfreeBlk) (by simp [hfPos]) rfl
          (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)
          (by dsimp only [Lir.Label]; rw [hfLbl]; omega)
      have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
        rw [Array.getElem?_eq_getElem hjbSz] at hjbStmt; exact Option.some.inj hjbStmt
      have hinlAsgn : Lir.semStep inl
          { mem, ctx, stack := { c₂ with label := inLbl + 5, pos := 0, dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := inLbl + 5, pos := 1, env := c₂.env.insert dst 1, dsts := [] } :: rs₂ } false :=
        Lir.semStep_next.mpr (Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval]))
      exact .sync hs₁ (.single hrawRet) hs₂ (.free hinlJmp (.single hinlAsgn)) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) rfl) hrest',
          fun _ _ h => by cases h; rfl⟩
  | consArrSetDec hwrap hlt hfn hF hdsts₁ hdsts₂ hdecPos hltLbl hdecBlk hdecTerm hret hjoinBlk hcpNext hagree hrest' =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst retReg vRet decLbl joinLbl decBlk
    rcases hwrap with ⟨wF, wB, wReg, hwFn, hwBlk, hwPos, hwDsts, hwTerm, hwReg⟩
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
      have hF' : inl.funcs[c₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
      have hrawRet : Lir.semStep raw { mem, ctx, stack := { wrapFr with dsts := [] } :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst vRet, dsts := [] } :: rs₁ } false :=
        Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vRet])
          hwFn hwBlk hwPos hwTerm (by simp [Lir.evalArgs, Lir.Arg.eval, hwReg]; try rfl)
          (by simp [hdsts₁, Lir.bindParams]; try rfl))
      have hinlJmp : Lir.semStep inl { mem, ctx, stack := { c₂ with dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := joinLbl, pos := 0, env := c₂.env.insert dst vRet, dsts := [] } :: rs₂ } false :=
        sem_jump_fwd (fr := { c₂ with dsts := [] }) (vals := [vRet]) (ρ' := c₂.env.insert dst vRet)
          hF' (by rw [hdLbl]; exact hdecBlk) (by simp [hdPos]) hdecTerm
          (by simp [Lir.evalArgs, Lir.Arg.eval, hret]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)
          (by rw [hdLbl]; exact hltLbl)
      exact .sync hs₁ (.single hrawRet) hs₂ (.single hinlJmp) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst vRet) rfl) hrest',
          fun _ _ h => by cases h; rfl⟩
  | consArrSetBoxedSlow hwrap hlt hfn hF hdsts₁ hdsts₂ htResGe htDropGe htNe hslowPos hltLbl
      hslowBlk hslowSz hslowS1 hslowTerm hjoinBlk hcpNext hagree hrest' =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst tRes tDrop slowLbl joinLbl slowBlk
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, hwDsts⟩
    rcases hslowPos with ⟨hsLbl, hsPos⟩
    match vs with
    | [vRes, vDrop] =>
      let wEnv' := (wrapFr.env.insert 4 vRes).insert 5 vDrop
      let c2Env' := (c₂.env.insert tRes vRes).insert tDrop vDrop
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: wrapFr :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { wrapFr with env := wEnv', dsts := [] } :: c₁ :: rs₁ } false :=
        Lir.semStep_next.mpr (by rw [hstep₁]; simp [hwDsts, Lir.bindParams, wEnv'])
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with env := c2Env', dsts := [] } :: rs₂ } false :=
        Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams, c2Env'])
      have hF' : inl.funcs[c₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
      let dFr : Lir.Frame := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 vDrop }
      have hrawDec : Lir.semStep raw { mem, ctx, stack := { wrapFr with env := wEnv', dsts := [] } :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := dFr :: { wrapFr with pos := 4, env := wEnv', dsts := [] } :: c₁ :: rs₁ } true := by
        have h := Lir.semStep_next.mpr (Lir.step_call (mem := mem) (ctx := ctx)
          (fr := { wrapFr with env := wEnv', dsts := [] }) (rest := c₁ :: rs₁)
          (rs := []) (g := l.decProc) (as := [.v 5]) (vs := [vDrop]) (callee := dFr)
          (by rw [hwFn]; exact hr.wrapSet .boxed) (by rw [hwLbl]; exact wrapSet_b2 l)
          (by simp [hwPos]) (by simp [hwPos]) (by simp [Lir.evalArgs, Lir.Arg.eval, wEnv']; try rfl)
          (by simp [Lir.enter, hr.decProc, Rt.Rc.Gen.decArr, Lir.bindParams, dFr]))
        simpa [hwPos] using h
      have hs1Get : slowBlk.body[1]'(by omega) = .call [] l.decProc [.v tDrop] := by
        rw [Array.getElem?_eq_getElem (by omega)] at hslowS1; exact Option.some.inj hslowS1
      have hDecP2 := inlineCoreProgram_decProc l raw hr
      have hinlDec : Lir.semStep inl { mem, ctx, stack := { c₂ with env := c2Env', dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := dFr :: { c₂ with pos := 2, env := c2Env', dsts := [] } :: rs₂ } true := by
        have h := Lir.semStep_next.mpr (Lir.step_call (mem := mem) (ctx := ctx)
          (fr := { c₂ with env := c2Env', dsts := [] }) (rest := rs₂)
          (rs := []) (g := l.decProc) (as := [.v tDrop]) (vs := [vDrop]) (callee := dFr)
          hF' (by rw [hsLbl]; exact hslowBlk) (by simp [hsPos, hslowSz]) (by simp only [hsPos]; exact hs1Get)
          (by simp [Lir.evalArgs, Lir.Arg.eval, c2Env']; try rfl)
          (by dsimp only [inl]; simp [Lir.enter, hDecP2, Rt.Rc.Gen.decArr, Lir.bindParams, dFr]))
        simpa [hsPos] using h
      have hw4 : wEnv'[4]? = some vRes := by simp only [wEnv']; rw [Lir.env_insert_ne _ _ (by decide)]; simp
      have hc2Res : c2Env'[tRes]? = some vRes := by simp only [c2Env']; rw [Lir.env_insert_ne _ _ htNe]; simp
      exact .sync hs₁ (.charge hrawDec (.refl _)) hs₂ (.charge hinlDec (.refl _)) (by simp)
        ⟨rfl, rfl, .cons (.runtime (sourceCount_le_decProc l))
          (.consArrSetDec ⟨_, _, 4, by rw [hwFn]; exact hr.wrapSet .boxed, by rw [hwLbl]; exact wrapSet_b2 l, rfl, rfl, rfl, hw4⟩
            hlt hfn hF hdsts₁ rfl ⟨hsLbl, hslowSz.symm⟩
            hltLbl hslowBlk hslowTerm hc2Res hjoinBlk hcpNext
            ((hagree.insert_ge htResGe vRes).insert_ge htDropGe vDrop) hrest'),
          fun _ _ h => by cases h; rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact .rawStuck (by simp [hstep₁, hwDsts, Lir.bindParams])
  | consArrSetPackedSlow hwrap hlt hfn hF hdsts₁ hdsts₂ htResGe hslowPos hltLbl
      hslowBlk hslowSz hslowTerm hjoinBlk hcpNext hagree hrest' =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ pw dst tRes slowLbl joinLbl slowBlk
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, hwDsts⟩
    rcases hslowPos with ⟨hsLbl, hsPos⟩
    obtain ⟨jb, hjbGet, hjbParams⟩ := hjoinBlk
    match vs with
    | [vRes] =>
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: wrapFr :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { wrapFr with env := wrapFr.env.insert 3 vRes, dsts := [] } :: c₁ :: rs₁ } false :=
        Lir.semStep_next.mpr (by rw [hstep₁]; simp [hwDsts, Lir.bindParams])
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with env := c₂.env.insert tRes vRes, dsts := [] } :: rs₂ } false :=
        Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams])
      have hF' : inl.funcs[c₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
      have hrawRet : Lir.semStep raw { mem, ctx, stack := { wrapFr with env := wrapFr.env.insert 3 vRes, dsts := [] } :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst vRes, dsts := [] } :: rs₁ } false :=
        Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vRes])
          (by rw [hwFn]; exact hr.wrapSet (.packed pw)) (by rw [hwLbl]; exact wrapSetRaw_b2 l pw)
          (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl)
          (by simp [hdsts₁, Lir.bindParams]; try rfl))
      have hinlJmp : Lir.semStep inl { mem, ctx, stack := { c₂ with env := c₂.env.insert tRes vRes, dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := joinLbl, pos := 0, env := (c₂.env.insert tRes vRes).insert dst vRes, dsts := [] } :: rs₂ } false :=
        sem_jump_fwd (fr := { c₂ with env := c₂.env.insert tRes vRes, dsts := [] })
          (vals := [vRes]) (ρ' := (c₂.env.insert tRes vRes).insert dst vRes)
          hF' (by rw [hsLbl]; exact hslowBlk) (by simp [hsPos, hslowSz]) hslowTerm
          (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)
          (by rw [hsLbl]; exact hltLbl)
      exact .sync hs₁ (.single hrawRet) hs₂ (.single hinlJmp) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge htResGe vRes).insert_same dst vRes) rfl) hrest',
          fun _ _ h => by cases h; rfl⟩
    | [] | _ :: _ :: _ => exact .rawStuck (by simp [hstep₁, hwDsts, Lir.bindParams])
  | consColdRedirect hlt hfn hF hdsts₁ hdsts₂ htmpGe hcoldPos hltLbl hcoldBlk hcoldSz hcoldTerm
      hjoinBlk hcpNext hagree hrest' =>
    rename_i F B c₁ c₂ rs₁ rs₂ dst tmpReg coldLbl joinLbl coldBlk
    rcases hcoldPos with ⟨hcLbl, hcPos⟩
    obtain ⟨jb, hjbGet, hjbParams⟩ := hjoinBlk
    match vs with
    | [v] =>
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: c₁ :: rs₁ } =
          .next { mem, ctx, stack := { c₁ with env := c₁.env.insert dst v, dsts := [] } :: rs₁ } false :=
        Lir.semStep_next.mpr (by rw [hstep₁]; simp [hdsts₁, Lir.bindParams])
      have hs₂ : Lir.semStep inl { mem, ctx, stack := fr₂ :: c₂ :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with env := c₂.env.insert tmpReg v, dsts := [] } :: rs₂ } false :=
        Lir.semStep_next.mpr (by rw [hstep₂]; simp [hdsts₂, Lir.bindParams])
      have hF' : inl.funcs[c₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
      have hinlJmp : Lir.semStep inl { mem, ctx, stack := { c₂ with env := c₂.env.insert tmpReg v, dsts := [] } :: rs₂ } =
          .next { mem, ctx, stack := { c₂ with label := joinLbl, pos := 0, env := (c₂.env.insert tmpReg v).insert dst v, dsts := [] } :: rs₂ } false :=
        sem_jump_fwd (fr := { c₂ with env := c₂.env.insert tmpReg v, dsts := [] })
          (vals := [v]) (ρ' := (c₂.env.insert tmpReg v).insert dst v)
          hF' (by rw [hcLbl]; exact hcoldBlk) (by simp [hcPos, hcoldSz]) hcoldTerm
          (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)
          (by rw [hcLbl]; exact hltLbl)
      exact .sync hs₁ (.refl _) hs₂ (.single hinlJmp) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge htmpGe v).insert_same dst v) rfl) hrest',
          fun _ _ h => by cases h; rfl⟩
    | [] | _ :: _ :: _ => exact .rawStuck (by simp [hstep₁, hdsts₁, Lir.bindParams])

/-! ## Section 6: Single-Site Simulation Lemmas -/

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
    | .oom => Sem.Reaches (Lir.semStep p) { mem, ctx, stack := fr :: rest } 2 (.resource .heap)
    | .stuck => Sem.Reaches (Lir.semStep p) { mem, ctx, stack := fr :: rest } 2 .stuck := by
  let wEnv : Lir.Env := (({} : Lir.Env).insert 0 xVal).insert 1 wLit
  let pEnv : Lir.Env := ({} : Lir.Env).insert 0 xVal
  let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
  let wFr0 : Lir.Frame := { fn := l.incWrapper, label := 0, pos := 0, env := wEnv }
  let wFr1 : Lir.Frame := { fn := l.incWrapper, label := 0, pos := 1, env := wEnv, dsts := [] }
  let pFr0 : Lir.Frame := { fn := l.incProc, label := 0, pos := 0, env := pEnv }
  have sCallW : Lir.semStep p { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true :=
    Lir.semStep_next.mpr (Lir.step_call hF hB hpos hstmt
      (by simp [Lir.evalArgs, Lir.Arg.eval, hx]; try rfl)
      (by simp [Lir.enter, hIncW, incrementWrapper, Lir.bindParams, wFr0, wEnv]))
  have sCallP : Lir.semStep p { mem, ctx, stack := wFr0 :: caller' :: rest } =
      .next { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } true :=
    Lir.semStep_next.mpr (Lir.step_call hIncW (incWrap_b0 l.incProc) (by simp [wFr0]) rfl
      (by simp only [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; try rfl)
      (by simp [Lir.enter, hIncP, Rt.Rc.Procs.inc, Lir.bindParams, pFr0, pEnv]))
  have hRetFinish : ∀ (m : X86.Memory) (envP : Lir.Env),
      Sem.Star (Lir.semStep p)
        { mem := m, ctx, stack := { fn := l.incProc, label := 5, pos := 0, env := envP } :: wFr1 :: caller' :: rest } 0
        { mem := m, ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst 1, dsts := [] } :: rest } := fun m envP =>
    .free (Lir.semStep_next.mpr (Lir.step_ret_caller hIncP inc_b5 rfl rfl (by simp [Lir.evalArgs]; try rfl) (by simp [wFr1, Lir.bindParams]; try rfl)))
      (.single (Lir.semStep_next.mpr (Lir.step_ret_caller hIncW (incWrap_b0 l.incProc) (by simp [wFr1]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller', Lir.bindParams]))))
  unfold evalIncSite
  by_cases hodd : Lir.Cond.holds .tnz .w64 xVal 1 = true
  · simp only [hodd, ↓reduceIte]
    have sb0 := sem_br_true_fwd (fr := pFr0) (rest := wFr1 :: caller' :: rest) (mem := mem) (ctx := ctx)
      hIncP inc_b0 rfl rfl (by simp [Lir.Arg.eval, pFr0, pEnv]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
      hodd (by simp [Lir.evalArgs]; try rfl) inc_b5 (by simp [Lir.bindParams]; try rfl) (by simp [pFr0])
    exact ⟨_, sCallW, .charge sCallP (.free sb0 (hRetFinish mem pEnv))⟩
  · have hoddF : Lir.Cond.holds .tnz .w64 xVal 1 = false := by simpa using hodd
    simp only [hoddF, Bool.false_eq_true, ↓reduceIte]
    have sb0 := sem_br_false_fwd (fr := pFr0) (rest := wFr1 :: caller' :: rest) (mem := mem) (ctx := ctx)
      hIncP inc_b0 rfl rfl (by simp [Lir.Arg.eval, pFr0, pEnv]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
      hoddF (by simp [Lir.evalArgs]; try rfl) inc_b1 (by simp [Lir.bindParams]; try rfl) (by simp [pFr0])
    have haddr : Lir.Addr.eval pEnv ctx (cellAddr 0 4) = some (xVal + Lir.dispWord 4) :=
      addr_cell pEnv ctx 0 xVal 4 (by simp [pEnv])
    cases hload : Lir.loadWord mem .w32 .zero (xVal + Lir.dispWord 4) with
    | none =>
      have hstk : Lir.step p { mem, ctx, stack := { pFr0 with label := 1, pos := 0 } :: wFr1 :: caller' :: rest } = .stuck :=
        step_stmt_none hIncP inc_b1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddr, hload])
      exact .charge sCallW (.charge sCallP (.free sb0 (.final (by rw [Lir.semStep, hstk]; exact .stuck))))
    | some cnt =>
      let pEnv1 := pEnv.insert 1 cnt
      have sb1a : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 1, pos := 0 } :: wFr1 :: caller' :: rest } =
          .next { mem, ctx, stack := { pFr0 with label := 1, pos := 1, env := pEnv1 } :: wFr1 :: caller' :: rest } false :=
        Lir.semStep_next.mpr (Lir.step_stmt hIncP inc_b1 (by simp) rfl rfl
          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddr, hload, pEnv1]))
      by_cases hslt : Lir.Cond.holds .slt .w32 cnt 0 = true
      · have hneg : 2 ^ 31 ≤ (X86.Width.w32.truncate cnt).toNat :=
          of_decide_eq_true (by rwa [← w32_signedValue_lt_zero])
        have hltF : ¬ ((X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1) := by omega
        have heqF : ¬ ((X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1) := by omega
        simp only [hltF, heqF, ↓reduceIte]
        have sb1b := sem_br_true_fwd (fr := { pFr0 with label := 1, pos := 1, env := pEnv1 }) (rest := wFr1 :: caller' :: rest)
          (mem := mem) (ctx := ctx) hIncP inc_b1 (by simp) rfl (by simp [Lir.Arg.eval, pEnv1]; try rfl)
          (by simp [Lir.Arg.eval]; try rfl) hslt (by simp [Lir.evalArgs]; try rfl) inc_b5 (by simp [Lir.bindParams]; try rfl) (by simp)
        exact ⟨_, sCallW, .charge sCallP (.free sb0 (.free sb1a (.free sb1b (hRetFinish mem pEnv1))))⟩
      · have hsltF : Lir.Cond.holds .slt .w32 cnt 0 = false := by simpa using hslt
        have hnonneg : (X86.Width.w32.truncate cnt).toNat < 2 ^ 31 := by
          have h1 : ¬ (2 ^ 31 ≤ (X86.Width.w32.truncate cnt).toNat) := fun hge => by
            have : Lir.Cond.holds .slt .w32 cnt 0 = true := by rw [w32_signedValue_lt_zero]; exact decide_eq_true hge
            rw [hsltF] at this; cases this
          have := w32_truncate_lt cnt; omega
        have sb1b := sem_br_false_fwd (fr := { pFr0 with label := 1, pos := 1, env := pEnv1 }) (rest := wFr1 :: caller' :: rest)
          (mem := mem) (ctx := ctx) hIncP inc_b1 (by simp) rfl (by simp [Lir.Arg.eval, pEnv1]; try rfl)
          (by simp [Lir.Arg.eval]; try rfl) hsltF (by simp [Lir.evalArgs]; try rfl) inc_b2 (by simp [Lir.bindParams]; try rfl) (by simp)
        by_cases heq : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true
        · have he : (X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1 :=
            of_decide_eq_true (by rwa [← w32_eq_maxMinus1])
          have hltF : ¬ ((2 ^ 31 - 1 : Nat) < 2 ^ 31 - 1) := Nat.lt_irrefl _
          simp only [he, hltF, ↓reduceIte]
          have sb2 := sem_br_true_fwd (fr := { pFr0 with label := 2, pos := 0, env := pEnv1 }) (rest := wFr1 :: caller' :: rest)
            (mem := mem) (ctx := ctx) hIncP inc_b2 rfl rfl (by simp [Lir.Arg.eval, pEnv1]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) heq (by simp [Lir.evalArgs]; try rfl) inc_b4 (by simp [Lir.bindParams]; try rfl) (by simp)
          have hfail := Lir.step_fail (mem := mem) (ctx := ctx) (fr := { pFr0 with label := 4, pos := 0, env := pEnv1 }) (rest := wFr1 :: caller' :: rest) hIncP inc_b4 rfl rfl
          exact .charge sCallW (.charge sCallP (.free sb0 (.free sb1a (.free sb1b (.free sb2 (.final (by rw [Lir.semStep, hfail]; exact .fail)))))))
        · have heqF : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by simpa using heq
          have hltNat : (X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1 := by
            have hne : (X86.Width.w32.truncate cnt).toNat ≠ 2 ^ 31 - 1 := fun h => by
              have : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true := by
                rw [w32_eq_maxMinus1]; exact decide_eq_true h
              rw [heqF] at this; cases this
            omega
          simp only [hltNat, ↓reduceIte]
          have sb2 := sem_br_false_fwd (fr := { pFr0 with label := 2, pos := 0, env := pEnv1 }) (rest := wFr1 :: caller' :: rest)
            (mem := mem) (ctx := ctx) hIncP inc_b2 rfl rfl (by simp [Lir.Arg.eval, pEnv1]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) heqF (by simp [Lir.evalArgs]; try rfl) inc_b3 (by simp [Lir.bindParams]; try rfl) (by simp)
          let cnt1 := X86.Width.w32.truncate (cnt + 1)
          let pEnv2 := pEnv1.insert 2 cnt1
          have sb3a : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 3, pos := 0, env := pEnv1 } :: wFr1 :: caller' :: rest } =
              .next { mem, ctx, stack := { pFr0 with label := 3, pos := 1, env := pEnv2 } :: wFr1 :: caller' :: rest } false :=
            Lir.semStep_next.mpr (Lir.step_stmt hIncP inc_b3 (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, pEnv1, pEnv2, cnt1]))
          have haddr2 : Lir.Addr.eval pEnv2 ctx (cellAddr 0 4) = some (xVal + Lir.dispWord 4) :=
            addr_cell pEnv2 ctx 0 xVal 4 (by simp only [pEnv2, pEnv1, pEnv, Lir.env_insert_get]; try rfl)
          cases hwr : mem.write? .w32 (xVal + Lir.dispWord 4) cnt1 with
          | error _ =>
            have hstk : Lir.step p { mem, ctx, stack := { pFr0 with label := 3, pos := 1, env := pEnv2 } :: wFr1 :: caller' :: rest } = .stuck :=
              step_stmt_none hIncP inc_b3 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddr2, Lir.Arg.eval, pEnv2, hwr])
            exact .charge sCallW (.charge sCallP (.free sb0 (.free sb1a (.free sb1b (.free sb2 (.free sb3a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))
          | ok mem' =>
            have sb3b : Lir.semStep p { mem, ctx, stack := { pFr0 with label := 3, pos := 1, env := pEnv2 } :: wFr1 :: caller' :: rest } =
                .next { mem := mem', ctx, stack := { pFr0 with label := 3, pos := 2, env := pEnv2 } :: wFr1 :: caller' :: rest } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hIncP inc_b3 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddr2, Lir.Arg.eval, pEnv2, hwr]))
            have sb3j := sem_jump_fwd (fr := { pFr0 with label := 3, pos := 2, env := pEnv2 }) (rest := wFr1 :: caller' :: rest)
              (mem := mem') (ctx := ctx) (vals := []) (ρ' := pEnv2) hIncP inc_b3 (by simp) rfl
              (by simp [Lir.evalArgs]; try rfl) inc_b5 (by simp [Lir.bindParams]; try rfl) (by simp)
            exact ⟨_, sCallW, .charge sCallP (.free sb0 (.free sb1a (.free sb1b (.free sb2 (.free sb3a (.free sb3b (.free sb3j (hRetFinish mem' pEnv2))))))))⟩

private theorem decArr_imm_star {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {mem : X86.Memory} {ctx v : Lir.Word} {caller : Lir.Frame} {rest : List Lir.Frame}
    (hodd : (v &&& 1) ≠ 0) (hcDsts : caller.dsts = []) :
    Sem.Star (Lir.semStep raw)
      { mem, ctx, stack := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 v } :: caller :: rest }
      0 { mem, ctx, stack := { caller with dsts := [] } :: rest } := by
  let e1 := (({} : Lir.Env).insert 0 v |>.insert 1 v).insert 2 0
  let e2 := e1.insert 8 0
  have h0 := sem_jump_fwd (fr := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 v })
    (rest := caller :: rest) (mem := mem) (ctx := ctx) (vals := [v, 0]) (ρ' := e1) hr.decProc decArr_b0 rfl rfl
    (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) decArr_b1 (by simp [Lir.bindParams, e1]; try rfl) (by simp)
  have h1 := sem_br_true_fwd (fr := { fn := l.decProc, label := 1, pos := 0, env := e1 })
    (rest := caller :: rest) (mem := mem) (ctx := ctx) (va := v) (vb := 1) (vals := [0]) (ρ' := e2)
    hr.decProc decArr_b1 rfl rfl (by simp only [Lir.Arg.eval, e1, Lir.env_insert_get]; try rfl)
    (by simp [Lir.Arg.eval]; try rfl) (by rw [cond_tnz_one, decide_eq_true hodd])
    (by simp [Lir.evalArgs, Lir.Arg.eval, e1]; try rfl) decArr_b6 (by simp [Lir.bindParams, e2]; try rfl) (by simp)
  have h2 := sem_br_true_fwd (fr := { fn := l.decProc, label := 6, pos := 0, env := e2 })
    (rest := caller :: rest) (mem := mem) (ctx := ctx) (va := 0) (vb := 0) (vals := []) (ρ' := e2)
    hr.decProc decArr_b6 rfl rfl (by simp [Lir.Arg.eval, e2]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
    (by decide) (by simp [Lir.evalArgs]; try rfl) decArr_b10 (by simp [Lir.bindParams]; try rfl) (by simp)
  have h3 : Lir.semStep raw { mem, ctx, stack := { fn := l.decProc, label := 10, pos := 0, env := e2 } :: caller :: rest } =
      .next { mem, ctx, stack := { caller with dsts := [] } :: rest } false :=
    Lir.semStep_next.mpr (Lir.step_ret_caller (vals := []) hr.decProc decArr_b10 rfl rfl
      (by simp [Lir.evalArgs]; try rfl) (by simp [hcDsts, Lir.bindParams]; try rfl))
  exact .free h0 (.free h1 (.free h2 (.single h3)))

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
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
  have hxLt : (x : Nat) < freshBase F :=
    Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self)
      (call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt)))
  cases hx₁ : fr₁.env[x]? with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, hx₁])
  | some v =>
    have hx₂ : fr₂.env[x]? = some v := by rw [← hagree x hxLt]; exact hx₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, tail, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ :=
      hcp.stmt_split hposLt hcls
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hjbBody hcpNext
    have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
    have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
    have hb2 := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb2
    have hb3 := hpre 3 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb3
    have hb4 := hpre 4 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb4
    have hjbSz : 0 < jb.body.size := by
      have := congrArg List.length hjbBody; rw [Array.length_toList] at this; simp at this; omega
    have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
      have : jb.body.toList[0]? = some (.assign dst (.arg (.imm 1))) := by rw [hjbBody]; simp
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbSz] at this; exact Option.some.inj this
    have hinPosEnd : fr₂.pos = acc.reverse.toArray.size := by simp [hInPos]
    have hjoin : ∀ (m : X86.Memory) (envJ : Lir.Env),
        Lir.semStep inl { mem := m, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := envJ } :: rest₂ } =
          .next { mem := m, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := envJ.insert dst 1 } :: rest₂ } false :=
      fun m envJ => Lir.semStep_next.mpr (Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval]))
    have hraw := exec_incWrap_gen hr.incWrap hr.incProc (mem := mem) (ctx := ctx) (rest := rest₁) hF hcp.hB hposLt hstmt hx₁
    unfold evalIncSite at hraw
    by_cases hodd : Lir.Cond.holds .tnz .w64 v 1 = true
    · simp only [hodd, ↓reduceIte] at hraw; obtain ⟨s₁, hs₁, hst₁⟩ := hraw
      have hs₂ := sem_br_true_fwd (mem := mem) (ctx := ctx) (rest := rest₂) hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, hx₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
        hodd (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
      exact .sync hs₁ hst₁ hs₂ (.single (hjoin mem fr₂.env)) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
    · have hoddF : Lir.Cond.holds .tnz .w64 v 1 = false := by simpa using hodd
      simp only [hoddF, Bool.false_eq_true, ↓reduceIte] at hraw
      have hs₂ := sem_br_false_fwd (mem := mem) (ctx := ctx) (rest := rest₂) hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, hx₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
        hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
      have haddr₂ := addr_cell_arr fr₂.env ctx x v 4 hx₂
      cases hload : Lir.loadWord mem .w32 .zero (v + Lir.dispWord 4) with
      | none => rw [hload] at hraw; exact .rawStuckWithin (by omega) hraw
      | some cnt =>
        rw [hload] at hraw; dsimp only at hraw
        let env2a := fr₂.env.insert baseTmp cnt
        have hx2a : env2a[x]? = some v := by
          simp only [env2a]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact hx₂
        have hb1s : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr₂, hload, env2a]))
        by_cases hult : Lir.Cond.holds .ult .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true
        · have hultNat : (X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1 := of_decide_eq_true (by rwa [← w32_ult_maxMinus1])
          simp only [hultNat, ↓reduceIte] at hraw
          have hb1b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a }) (mem := mem) (ctx := ctx) (rest := rest₂)
            hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            hult (by simp [Lir.evalArgs]; try rfl) hb2 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
          let cnt1 : Lir.Word := X86.Width.w32.truncate (cnt + 1)
          let env2b := env2a.insert (baseTmp + 1) cnt1
          have hb2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env2a } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2b } :: rest₂ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt hF' hb2 (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, env2a, env2b, cnt1]))
          have haddr2b := addr_cell_arr env2b ctx x v 4 (by simp only [env2b]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact hx2a)
          cases hwr : mem.write? .w32 (v + Lir.dispWord 4) cnt1 with
          | error _ => simp only [cnt1] at hwr; rw [hwr] at hraw; exact .rawStuckWithin (by omega) hraw
          | ok mem' =>
            simp only [cnt1] at hwr; rw [hwr] at hraw; obtain ⟨s₁, hs₁, hst₁⟩ := hraw
            have hb2b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2b } :: rest₂ } =
                .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddr2b, Lir.Arg.eval, env2b, cnt1, hwr]))
            have hb2j := sem_jump_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b }) (mem := mem') (ctx := ctx) (rest := rest₂)
              (vals := []) (ρ' := env2b) hF' hb2 (by simp) rfl (by simp [Lir.evalArgs]; try rfl) hjbGet
              (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hag' := ((hagree.insert_ge hTmpGe cnt).insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) cnt1).insert_same dst 1
            exact .sync hs₁ hst₁ hs₂ (.free hb1s (.free hb1b (.free hb2a (.free hb2b (.free hb2j (.single (hjoin mem' env2b))))))) (by simp)
              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
        · have hultF : Lir.Cond.holds .ult .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by simpa using hult
          have hultNatF : ¬ ((X86.Width.w32.truncate cnt).toNat < 2 ^ 31 - 1) := fun h' => by
            rw [w32_ult_maxMinus1] at hultF; rw [decide_eq_true h'] at hultF; cases hultF
          simp only [hultNatF, ↓reduceIte] at hraw
          have hb1b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a }) (mem := mem) (ctx := ctx) (rest := rest₂)
            hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            hultF (by simp [Lir.evalArgs]; try rfl) hb3 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
          by_cases heq : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = true
          · have heqNat : (X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1 := of_decide_eq_true (by rwa [← w32_eq_maxMinus1])
            simp only [heqNat, ↓reduceIte] at hraw
            have hb3b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              heq (by simp [Lir.evalArgs]; try rfl) hb4 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hfail := Lir.step_fail (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := env2a }) (rest := rest₂) hF' hb4 rfl rfl
            exact .sameOom (c₁ := 2) (c₂ := 0) (by omega) hraw
              (.free hs₂ (.free hb1s (.free hb1b (.free hb3b (.final (by rw [Lir.semStep, hfail]; exact .fail))))))
          · have heqF : Lir.Cond.holds .eq .w32 cnt (UInt64.ofNat (Rt.Rc.maxCount - 1)) = false := by simpa using heq
            have heqNatF : ¬ ((X86.Width.w32.truncate cnt).toNat = 2 ^ 31 - 1) := fun h' => by
              rw [w32_eq_maxMinus1] at heqF; rw [decide_eq_true h'] at heqF; cases heqF
            simp only [heqNatF, ↓reduceIte] at hraw; obtain ⟨s₁, hs₁, hst₁⟩ := hraw
            have hb3b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              heqF (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            exact .sync hs₁ hst₁ hs₂ (.free hb1s (.free hb1b (.free hb3b (.single (hjoin mem env2a))))) (by simp)
              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge hTmpGe cnt).insert_same dst 1) hdst₂) hrest,
                fun _ _ h => by cases h; rfl⟩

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
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
  have hxLt : (x : Nat) < freshBase F :=
    Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self)
      (call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt)))
  cases hx₁ : fr₁.env[x]? with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, hx₁])
  | some v =>
    have hx₂ : fr₂.env[x]? = some v := by rw [← hagree x hxLt]; exact hx₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, tail, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ :=
      hcp.stmt_split hposLt hcls
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hjbBody hcpNext
    have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
    have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
    have hb2 := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb2
    have hb3 := hpre 3 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb3
    have hb4 := hpre 4 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb4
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
        .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
      Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval, hx₁]; try rfl)
        (by simp [Lir.enter, hr.decWrap, decrementWrapper, Lir.bindParams, wFr0, wEnv]))
    have hCallP : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } =
        .next { mem, ctx, stack := pFr0 :: wFr1 :: caller₁' :: rest₁ } true :=
      Lir.semStep_next.mpr (Lir.step_call hr.decWrap (decWrap_b0 l.decProc) (by simp [wFr0]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv]; try rfl)
        (by simp [Lir.enter, hr.decProc, Rt.Rc.Gen.decArr, Lir.bindParams, pFr0, pEnv]))
    have hD0 := sem_jump_fwd (fr := pFr0) (rest := wFr1 :: caller₁' :: rest₁) (mem := mem) (ctx := ctx)
      (vals := [v, 0]) (ρ' := pEnv1) hr.decProc decArr_b0 rfl rfl
      (by simp [Lir.evalArgs, Lir.Arg.eval, pFr0, pEnv]; try rfl) decArr_b1 (by simp [Lir.bindParams, pEnv1]; try rfl) (by simp [pFr0])
    have hRetDone : ∀ (m : X86.Memory) (envP : Lir.Env), envP[8]? = some 0 →
        Sem.Star (Lir.semStep raw)
          { mem := m, ctx, stack := { pFr0 with label := 6, pos := 0, env := envP } :: wFr1 :: caller₁' :: rest₁ } 0
          { mem := m, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } := fun m envP h8 =>
      .free (sem_br_true_fwd (fr := { pFr0 with label := 6, pos := 0, env := envP }) (rest := wFr1 :: caller₁' :: rest₁)
        (mem := m) (ctx := ctx) (va := 0) (vb := 0) (vals := []) (ρ' := envP)
        hr.decProc decArr_b6 rfl rfl (by simp [Lir.Arg.eval, h8]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
        (by decide) (by simp [Lir.evalArgs]; try rfl) decArr_b10 (by simp [Lir.bindParams]; try rfl) (by simp))
      (.free (Lir.semStep_next.mpr (Lir.step_ret_caller hr.decProc decArr_b10 rfl rfl
        (by simp [Lir.evalArgs]; try rfl) (by simp [wFr1, Lir.bindParams]; try rfl)))
      (.single (Lir.semStep_next.mpr (Lir.step_ret_caller hr.decWrap (decWrap_b0 l.decProc) (by simp [wFr1]) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl)))))
    have hjoin : ∀ (m : X86.Memory) (envJ : Lir.Env),
        Lir.semStep inl { mem := m, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := envJ } :: rest₂ } =
          .next { mem := m, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 1, env := envJ.insert dst 1 } :: rest₂ } false :=
      fun m envJ => Lir.semStep_next.mpr (Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval]))
    by_cases hodd : Lir.Cond.holds .tnz .w64 v 1 = true
    · have hD1 := sem_br_true_fwd (fr := { pFr0 with label := 1, pos := 0, env := pEnv1 }) (rest := wFr1 :: caller₁' :: rest₁)
        (mem := mem) (ctx := ctx) (va := v) (vb := 1) (vals := [0]) (ρ' := pEnv1.insert 8 0)
        hr.decProc decArr_b1 rfl rfl (by simp only [Lir.Arg.eval, pEnv1, Lir.env_insert_get]; try rfl)
        (by simp [Lir.Arg.eval]; try rfl) hodd (by simp [Lir.evalArgs, Lir.Arg.eval, pEnv1]; try rfl)
        decArr_b6 (by simp [Lir.bindParams]; try rfl) (by simp)
      have hs₂ := sem_br_true_fwd (mem := mem) (ctx := ctx) (rest := rest₂) hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, hx₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
        hodd (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
      exact .sync hs₁ (.charge hCallP (.free hD0 (.free hD1 (hRetDone mem _ (by simp)))))
        hs₂ (.single (hjoin mem fr₂.env)) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
    · have hoddF : Lir.Cond.holds .tnz .w64 v 1 = false := by simpa using hodd
      have hD1 := sem_br_false_fwd (fr := { pFr0 with label := 1, pos := 0, env := pEnv1 }) (rest := wFr1 :: caller₁' :: rest₁)
        (mem := mem) (ctx := ctx) (va := v) (vb := 1) (vals := []) (ρ' := pEnv1)
        hr.decProc decArr_b1 rfl rfl (by simp only [Lir.Arg.eval, pEnv1, Lir.env_insert_get]; try rfl)
        (by simp [Lir.Arg.eval]; try rfl) hoddF (by simp [Lir.evalArgs]; try rfl) decArr_b2 (by simp [Lir.bindParams]; try rfl) (by simp)
      have hs₂ := sem_br_false_fwd (mem := mem) (ctx := ctx) (rest := rest₂) hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, hx₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
        hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
      have haddr₁ := addr_cell_arr pEnv1 ctx 1 v 4 (by simp only [pEnv1, Lir.env_insert_get]; try rfl)
      have haddr₂ := addr_cell_arr fr₂.env ctx x v 4 hx₂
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
            .next { mem, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv2 } :: wFr1 :: caller₁' :: rest₁ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hr.decProc decArr_b2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr₁, hload, pEnv2]))
        have hb1s : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddr₂, hload, env2a]))
        by_cases hsle : Lir.Cond.holds .sle .w32 cnt 0 = true
        · have hb1b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a }) (mem := mem) (ctx := ctx) (rest := rest₂)
            hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            hsle (by simp [Lir.evalArgs]; try rfl) hb3 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
          by_cases heq0 : Lir.Cond.holds .eq .w32 cnt 0 = true
          · have hb3b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              heq0 (by simp [Lir.evalArgs]; try rfl) hb4 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hDecP2 := inlineCoreProgram_decProc l raw hr
            have hb4c : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env2a } :: rest₂ } =
                .next { mem, ctx, stack := pFr0 :: { fr₂ with label := fr₂.label + 4, pos := 1, env := env2a, dsts := [] } :: rest₂ } true :=
              Lir.semStep_next.mpr (Lir.step_call (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := env2a }) (vs := [v]) hF' hb4 (by simp) rfl
                (by simp [Lir.evalArgs, Lir.Arg.eval, hx2a]; try rfl)
                (by dsimp only [inl]; simp [Lir.enter, hDecP2, Rt.Rc.Gen.decArr, Lir.bindParams, pFr0, pEnv]))
            exact .sync hs₁ (.single hCallP) hs₂ (.free hb1s (.free hb1b (.free hb3b (.single hb4c)))) (by simp)
              ⟨rfl, rfl, .cons (.runtime (sourceCount_le_decProc l))
                (.consDecSlow ⟨rfl, rfl, rfl, rfl⟩ hlt hfn hF rfl rfl ⟨rfl, rfl⟩ hb4
                  ⟨jb, hjbGet, hjbParams, hjbSz, by rw [Array.getElem?_eq_getElem hjbSz, hjb0]⟩
                  hcpNext (hagree.insert_ge hTmpGe cnt) hrest),
                fun _ _ h => by cases h; rfl⟩
          · have heq0F : Lir.Cond.holds .eq .w32 cnt 0 = false := by simpa using heq0
            have hslt : Lir.Cond.holds .slt .w32 cnt 0 = true := by
              have hne : (X86.Width.w32.truncate cnt).toNat ≠ 0 := fun h0 => by
                have : Lir.Cond.holds .eq .w32 cnt 0 = true := by rw [w32_eq_zero]; exact decide_eq_true h0
                rw [heq0F] at this; cases this
              rcases (w32_sle_zero_iff cnt).mp hsle with h0 | hneg
              · exact absurd h0 hne
              · rw [w32_signedValue_lt_zero]; exact decide_eq_true hneg
            have hD2b := sem_br_true_fwd (fr := { pFr0 with label := 2, pos := 1, env := pEnv2 }) (rest := wFr1 :: caller₁' :: rest₁)
              (mem := mem) (ctx := ctx) (va := cnt) (vb := 0) (vals := [0]) (ρ' := pEnv2.insert 8 0)
              hr.decProc decArr_b2 (by simp) rfl (by simp [Lir.Arg.eval, pEnv2]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              hslt (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv2, pEnv1, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; try rfl)
              decArr_b6 (by simp [Lir.bindParams]; try rfl) (by simp)
            have hb3b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env2a }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              heq0F (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            exact .sync hs₁ (.charge hCallP (.free hD0 (.free hD1 (.free hD2a (.free hD2b (hRetDone mem _ (by simp)))))))
              hs₂ (.free hb1s (.free hb1b (.free hb3b (.single (hjoin mem env2a))))) (by simp)
              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge hTmpGe cnt).insert_same dst 1) hdst₂) hrest,
                fun _ _ h => by cases h; rfl⟩
        · have hsleF : Lir.Cond.holds .sle .w32 cnt 0 = false := by simpa using hsle
          have heq0F : Lir.Cond.holds .eq .w32 cnt 0 = false := by
            rw [w32_eq_zero]; exact decide_eq_false (w32_not_sle_zero_imp_ne_zero hsleF)
          have hsltF : Lir.Cond.holds .slt .w32 cnt 0 = false := by
            cases h : Lir.Cond.holds .slt .w32 cnt 0
            · rfl
            · exact absurd ((w32_sle_zero_iff cnt).mpr (Or.inr (of_decide_eq_true (by rwa [← w32_signedValue_lt_zero])))) (by simp [hsleF])
          have hD2b := sem_br_false_fwd (fr := { pFr0 with label := 2, pos := 1, env := pEnv2 }) (rest := wFr1 :: caller₁' :: rest₁)
            (mem := mem) (ctx := ctx) hr.decProc decArr_b2 (by simp) rfl (by simp [Lir.Arg.eval, pEnv2]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) hsltF (by simp [Lir.evalArgs]; try rfl) decArr_b3 (by simp [Lir.bindParams]; try rfl) (by simp)
          have hD3b := sem_br_false_fwd (fr := { pFr0 with label := 3, pos := 0, env := pEnv2 }) (rest := wFr1 :: caller₁' :: rest₁)
            (mem := mem) (ctx := ctx) hr.decProc decArr_b3 rfl rfl (by simp [Lir.Arg.eval, pEnv2]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) heq0F (by simp [Lir.evalArgs]; try rfl) decArr_b4 (by simp [Lir.bindParams]; try rfl) (by simp)
          let cnt1 : Lir.Word := X86.Width.w32.truncate (cnt - 1)
          let pEnv3 := pEnv2.insert 4 cnt1
          have hD4a : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 4, pos := 0, env := pEnv2 } :: wFr1 :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with label := 4, pos := 1, env := pEnv3 } :: wFr1 :: caller₁' :: rest₁ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt hr.decProc decArr_b4 (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, pEnv2, pEnv3, cnt1]))
          have haddrP3 := addr_cell_arr pEnv3 ctx 1 v 4 (by simp only [pEnv3, pEnv2, pEnv1, Lir.env_insert_get]; try rfl)
          cases hwr : mem.write? .w32 (v + Lir.dispWord 4) cnt1 with
          | error _ =>
            have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 4, pos := 1, env := pEnv3 } :: wFr1 :: caller₁' :: rest₁ } = .stuck :=
              step_stmt_none hr.decProc decArr_b4 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrP3, Lir.Arg.eval, pEnv3, hwr])
            exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hs₁ (.charge hCallP (.free hD0 (.free hD1 (.free hD2a (.free hD2b (.free hD3b (.free hD4a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))
          | ok mem' =>
            have hD4b : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 4, pos := 1, env := pEnv3 } :: wFr1 :: caller₁' :: rest₁ } =
                .next { mem := mem', ctx, stack := { pFr0 with label := 4, pos := 2, env := pEnv3 } :: wFr1 :: caller₁' :: rest₁ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hr.decProc decArr_b4 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrP3, Lir.Arg.eval, pEnv3, hwr]))
            have hD4j := sem_jump_fwd (fr := { pFr0 with label := 4, pos := 2, env := pEnv3 }) (rest := wFr1 :: caller₁' :: rest₁)
              (mem := mem') (ctx := ctx) (vals := [0]) (ρ' := pEnv3.insert 8 0) hr.decProc decArr_b4 (by simp) rfl
              (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv3, pEnv2, pEnv1, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; try rfl)
              decArr_b6 (by simp [Lir.bindParams]; try rfl) (by simp)
            let env2b := env2a.insert (baseTmp + 1) cnt1
            have hb1b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := env2a }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, env2a]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              hsleF (by simp [Lir.evalArgs]; try rfl) hb2 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hb2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env2a } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2b } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb2 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, env2a, env2b, cnt1]))
            have haddr2b := addr_cell_arr env2b ctx x v 4 (by simp only [env2b]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact hx2a)
            have hb2b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2b } :: rest₂ } =
                .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb2 (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddr2b, Lir.Arg.eval, env2b, hwr]))
            have hb2j := sem_jump_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := env2b }) (mem := mem') (ctx := ctx) (rest := rest₂)
              (vals := []) (ρ' := env2b) hF' hb2 (by simp) rfl (by simp [Lir.evalArgs]; try rfl) hjbGet
              (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hag' := ((hagree.insert_ge hTmpGe cnt).insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) cnt1).insert_same dst 1
            exact .sync hs₁ (.charge hCallP (.free hD0 (.free hD1 (.free hD2a (.free hD2b (.free hD3b (.free hD4a (.free hD4b (.free hD4j (hRetDone mem' _ (by simp)))))))))))
              hs₂ (.free hb1s (.free hb1b (.free hb2a (.free hb2b (.free hb2j (.single (hjoin mem' env2b))))))) (by simp)
              ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

private theorem raw_alloc_exec_arr {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg} {vals : List Lir.Word}
    (hF : raw.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size) (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls) (hok : lay.ok = true) (hlen : args.length = c.arity)
    (hstmt : B.body[fr.pos] = .call [dst] (l.allocWrapper idx) args)
    (hargs : Lir.evalArgs fr.env args = some vals) :
    match evalAllocReserve lay cls mem ctx with
    | .ok addr mem₂ =>
      match writeFieldsMem mem₂ addr 0 vals with
      | some mem' =>
        ∃ s₁, Lir.semStep raw { mem, ctx, stack := fr :: rest } = .next s₁ true ∧
        Sem.Star (Lir.semStep raw) s₁ 1
          { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst addr, dsts := [] } :: rest }
      | none => Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 .stuck
    | .oom => Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 (.resource .heap)
    | .stuck => Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 .stuck := by
  have hvlen : vals.length = c.arity := by have := evalArgs_length hargs; omega
  obtain ⟨wEnv, hwBind, _, hwLookup⟩ := bindParams_range_lookup c.arity 0 vals {} hvlen
  rw [← List.range_eq_range'] at hwBind
  have hwrapF := hr.allocWrap idx c hc
  have hprocF : raw.funcs[l.allocProc idx]? = some (Rt.Rc.Gen.allocFunc lay cls) := by
    have := hr.allocProc idx c hc; rw [← hlay, Rt.Rc.Gen.alloc_eq hok hcls] at this; exact this
  let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
  let wFr0 : Lir.Frame := { fn := l.allocWrapper idx, label := 0, pos := 0, env := wEnv }
  let wFr1 : Lir.Frame := { fn := l.allocWrapper idx, label := 0, pos := 1, env := wEnv, dsts := [c.arity] }
  let pFr0 : Lir.Frame := { fn := l.allocProc idx, label := 0, pos := 0, env := {} }
  have hstep1 : Lir.semStep raw { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true :=
    Lir.semStep_next.mpr (Lir.step_call hF hB hpos hstmt hargs (by simp [Lir.enter, hwrapF, allocationWrapper, hwBind, wFr0]))
  have hstep2 : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller' :: rest } =
      .next { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } true :=
    Lir.semStep_next.mpr (Lir.step_call (fr := wFr0) (rs := [c.arity]) (g := l.allocProc idx) (as := []) (vs := [])
      hwrapF rfl (by simp [allocationWrapper, wFr0]) (by simp [allocationWrapper, wFr0]) (by simp [Lir.evalArgs])
      (by simp [Lir.enter, hprocF, Rt.Rc.Gen.allocFunc, Lir.bindParams, pFr0]))
  let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
  have hfinish : ∀ (addr : Lir.Word) (mem₁ : X86.Memory) (envP : Lir.Env),
      match mem₁.write? .w64 (addr + Lir.dispWord 0) hdr with
      | .error _ => Sem.Reaches (Lir.semStep raw) { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } 0 .stuck
      | .ok mem₂ =>
        match writeFieldsMem mem₂ addr 0 vals with
        | some mem' => Sem.Star (Lir.semStep raw) { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } 0
            { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst addr, dsts := [] } :: rest }
        | none => Sem.Reaches (Lir.semStep raw) { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } 0 .stuck := by
    intro addr mem₁ envP
    cases hwH : mem₁.write? .w64 (addr + Lir.dispWord 0) hdr with
    | error _ =>
      dsimp only; apply Sem.Reaches.final
      have hst : Lir.step raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } = .stuck := by
        unfold Lir.step; simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec,
          addr_cell (envP.insert 5 addr) ctx 5 addr 0 (by simp), Lir.Arg.eval, hdr, hwH]
      rw [Lir.semStep, hst]; exact .stuck
    | ok mem₂ =>
      dsimp only
      have s5_0 : Lir.semStep raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } =
          .next { mem := mem₂, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 1, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } false :=
        Lir.semStep_next.mpr (Lir.step_stmt (fr := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr })
          hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
          (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec, addr_cell (envP.insert 5 addr) ctx 5 addr 0 (by simp), Lir.Arg.eval, hdr, hwH]))
      have s5_1 : Lir.semStep raw { mem := mem₂, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 1, env := envP.insert 5 addr } :: wFr1 :: caller' :: rest } =
          .next { mem := mem₂, ctx, stack := { fn := l.allocWrapper idx, label := 0, pos := 1, env := wEnv.insert c.arity addr, dsts := [] } :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 5, pos := 1, env := envP.insert 5 addr }) hprocF (by rfl) (by rfl)]
        simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Lir.evalArgs, Lir.Arg.eval, Lir.bindParams, wFr1]
      have hstores := exec_allocWrapper_stores (p := raw) (wrap := l.allocWrapper idx) (proc := l.allocProc idx)
        (fields := c.arity) (addr := addr) (ctx := ctx) (rest := caller' :: rest) (env := wEnv.insert c.arity addr)
        hwrapF (by simp) (j := 0) (vals := vals) (mem := mem₂) (by omega)
        (fun i hi => by rw [Nat.zero_add, Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simpa using hwLookup i (by omega))
      cases hwf : writeFieldsMem mem₂ addr 0 vals with
      | none => rw [hwf] at hstores; exact .free s5_0 (.free s5_1 hstores)
      | some mem' =>
        rw [hwf] at hstores
        have sRet : Lir.semStep raw { mem := mem', ctx, stack := { fn := l.allocWrapper idx, label := 0, pos := 1 + c.arity, env := wEnv.insert c.arity addr, dsts := [] } :: caller' :: rest } =
            .next { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst addr, dsts := [] } :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term (fr := { fn := l.allocWrapper idx, label := 0, pos := 1 + c.arity, env := wEnv.insert c.arity addr, dsts := [] }) hwrapF rfl (by simp [allocationWrapper]; omega)]
          simp [allocationWrapper, Lir.evalArgs, Lir.Arg.eval, Lir.bindParams, caller']
        exact .free s5_0 (.free s5_1 (hstores.trans (.free sRet (.refl _))))
  unfold evalAllocReserve; dsimp only
  cases hload0 : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord (Int.ofNat (8 * cls))) with
  | none =>
    dsimp only; refine .charge hstep1 (.charge hstep2 (.final ?_))
    have hst : Lir.step raw { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } = .stuck := by
      unfold Lir.step
      have h0 : (Rt.Rc.Gen.allocFunc lay cls).blocks[0]? = some (Rt.Rc.Gen.allocFunc lay cls).blocks[0]! := rfl
      have hlt0 : 0 < (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
      have hget0 : (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body[0] = .assign 0 (.load .w64 .zero (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls)))) := rfl
      simp only [hprocF, pFr0, h0, hlt0, ↓reduceDIte, hget0, Lir.Stmt.exec, Lir.Rhs.eval, Rt.Rc.Procs.ctx, addr_ctx, Option.bind_eq_bind, Option.bind_some, Option.bind_none, hload0]
    rw [Lir.semStep, hst]; exact .stuck
  | some p0 =>
    dsimp only; let e0 : Lir.Env := ({} : Lir.Env).insert 0 p0
    have s0 : Lir.semStep raw { mem, ctx, stack := pFr0 :: wFr1 :: caller' :: rest } =
        .next { mem, ctx, stack := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 } :: wFr1 :: caller' :: rest } false := by
      apply Lir.semStep_next.mpr
      have hlt0 : 0 < (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
      have hget0 : (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body[0]'hlt0 = .assign 0 (.load .w64 .zero (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls)))) := rfl
      exact Lir.step_stmt (fr := pFr0) (B := (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!) hprocF rfl hlt0 hget0 rfl
        (by simp only [Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, Option.bind_eq_bind, Option.bind_some, hload0, pFr0, e0])
    by_cases hp0 : Lir.Cond.holds .eq .w64 p0 0 = true
    · simp only [hp0, ↓reduceIte]
      have s1 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 } :: wFr1 :: caller' :: rest } =
          .next { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 }) hprocF (by rfl) (by rfl)]
        simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval, e0, hp0, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
      cases hlb : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.bumpOff) with
      | none =>
        dsimp only; refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.final ?_))))
        have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } = .stuck := by
          unfold Lir.step; simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hlb]
        rw [Lir.semStep, hst]; exact .stuck
      | some b0 =>
        dsimp only; let e2 := e0.insert 2 b0
        have s2 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } =
            .next { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 } :: wFr1 :: caller' :: rest } false :=
          Lir.semStep_next.mpr (Lir.step_stmt (fr := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 })
            hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hlb, e2]))
        cases hll : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.limitOff) with
        | none =>
          dsimp only; refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.final ?_)))))
          have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 } :: wFr1 :: caller' :: rest } = .stuck := by
            unfold Lir.step; simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hll]
          rw [Lir.semStep, hst]; exact .stuck
        | some lim =>
          dsimp only; let e3 := e2.insert 3 lim
          have he3_2 : e3[2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e2]
          have s3 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 } :: wFr1 :: caller' :: rest } =
              .next { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 } :: wFr1 :: caller' :: rest } false :=
            Lir.semStep_next.mpr (Lir.step_stmt (fr := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 })
              hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hll, e3]))
          cases hovf : Lir.Ovf.eval .addC b0 (UInt64.ofNat (Rt.Rc.classBytes cls)) with
          | mk b1 ovf =>
            dsimp only; let e4 := e3.insert 4 b1
            cases ovf with
            | true =>
              simp only [↓reduceIte]
              have s4 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 } :: wFr1 :: caller' :: rest } =
                  .next { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } false := by
                apply Lir.semStep_next.mpr; rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 }) hprocF (by rfl) (by rfl)]
                simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval, he3_2, hovf, Lir.takeEdge, Lir.evalArgs, Lir.bindParams, e4]
              refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.final ?_)))))))
              have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } = .fail .heap := by
                rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]; rfl
              rw [Lir.semStep, hst]; exact .fail
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have s4 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 } :: wFr1 :: caller' :: rest } =
                  .next { mem, ctx, stack := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } false := by
                apply Lir.semStep_next.mpr; rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 }) hprocF (by rfl) (by rfl)]
                simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval, he3_2, hovf, Lir.takeEdge, Lir.evalArgs, Lir.bindParams, e4]
              have he4_3 : e4[3]? = some lim := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e3]
              have he4_2 : e4[2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by decide), he3_2]
              by_cases hule : Lir.Cond.holds .ule .w64 b1 lim = true
              · simp only [hule, ↓reduceIte]
                have s5 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } =
                    .next { mem, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } false := by
                  apply Lir.semStep_next.mpr; rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]
                  simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval, e4, he4_3, hule, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
                cases hwb : mem.write? .w64 (ctx + Lir.dispWord Rt.bumpOff) b1 with
                | error _ =>
                  dsimp only; refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.final ?_))))))))
                  have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } = .stuck := by
                    unfold Lir.step; simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, Lir.Stmt.exec, addr_ctx, Lir.Arg.eval, e4, hwb]
                  rw [Lir.semStep, hst]; exact .stuck
                | ok mem₁ =>
                  dsimp only
                  have s6 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } =
                      .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 1, env := e4 } :: wFr1 :: caller' :: rest } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt (fr := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 })
                      hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, Lir.Stmt.exec, addr_ctx, Lir.Arg.eval, e4, hwb]))
                  have s7 : Lir.semStep raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 1, env := e4 } :: wFr1 :: caller' :: rest } =
                      .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := e4.insert 5 b0 } :: wFr1 :: caller' :: rest } false := by
                    apply Lir.semStep_next.mpr; rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 4, pos := 1, env := e4 }) hprocF (by rfl) (by rfl)]
                    simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval, he4_2, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
                  have hf := hfinish b0 mem₁ e4
                  cases hwH : mem₁.write? .w64 (b0 + Lir.dispWord 0) hdr with
                  | error _ => dsimp only; rw [hwH] at hf; exact .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 hf)))))))))
                  | ok mem₂ =>
                    dsimp only; rw [hwH] at hf; dsimp only at hf
                    cases hwf : writeFieldsMem mem₂ b0 0 vals with
                    | none => dsimp only; rw [hwf] at hf; exact .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 hf)))))))))
                    | some mem' => dsimp only; rw [hwf] at hf; exact ⟨_, hstep1, .charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 hf))))))))⟩
              · have huleF : Lir.Cond.holds .ule .w64 b1 lim = false := by simpa using hule
                simp only [huleF, Bool.false_eq_true, ↓reduceIte]
                have s5 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } =
                    .next { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } false := by
                  apply Lir.semStep_next.mpr; rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]
                  simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval, e4, he4_3, huleF, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
                refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.final ?_))))))))
                have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: wFr1 :: caller' :: rest } = .fail .heap := by
                  rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]; rfl
                rw [Lir.semStep, hst]; exact .fail
    · have hp0F : Lir.Cond.holds .eq .w64 p0 0 = false := by simpa using hp0
      simp only [hp0F, Bool.false_eq_true, ↓reduceIte]
      have s1 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 } :: wFr1 :: caller' :: rest } =
          .next { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr; rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 }) hprocF (by rfl) (by rfl)]
        simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval, e0, hp0F, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
      cases hlp1 : Lir.loadWord mem .w64 .zero (p0 + Lir.dispWord 0) with
      | none =>
        dsimp only; refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.final ?_))))
        have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } = .stuck := by
          unfold Lir.step; simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell e0 ctx 0 p0 0 (by simp [e0]), hlp1]
        rw [Lir.semStep, hst]; exact .stuck
      | some p1 =>
        dsimp only; let e1 := e0.insert 1 p1
        have he1_0 : e1[0]? = some p0 := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e0]
        have s2 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 } :: wFr1 :: caller' :: rest } =
            .next { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 } :: wFr1 :: caller' :: rest } false :=
          Lir.semStep_next.mpr (Lir.step_stmt (fr := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 })
            hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
            (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell e0 ctx 0 p0 0 (by simp [e0]), hlp1, e1]))
        cases hwh : mem.write? .w64 (ctx + Lir.dispWord (Int.ofNat (8 * cls))) p1 with
        | error _ =>
          dsimp only; refine .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.final ?_)))))
          have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 } :: wFr1 :: caller' :: rest } = .stuck := by
            unfold Lir.step
            have h1 : (Rt.Rc.Gen.allocFunc lay cls).blocks[1]? = some (Rt.Rc.Gen.allocFunc lay cls).blocks[1]! := rfl
            have hlt1 : 1 < (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
            have hget1 : (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!.body[1] = .store .w64 (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls))) (Rt.Rc.Procs.v 1) := rfl
            simp only [hprocF, h1, hlt1, ↓reduceDIte, hget1, Lir.Stmt.exec, Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, addr_ctx, Lir.Arg.eval, Option.bind_eq_bind, Option.bind_some, e1, Lir.env_insert_self, hwh]
          rw [Lir.semStep, hst]; exact .stuck
        | ok mem₁ =>
          dsimp only
          have s3 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 } :: wFr1 :: caller' :: rest } =
              .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 2, env := e1 } :: wFr1 :: caller' :: rest } false := by
            apply Lir.semStep_next.mpr
            have hlt1 : 1 < (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
            have hget1 : (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!.body[1]'hlt1 = .store .w64 (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls))) (Rt.Rc.Procs.v 1) := rfl
            exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 }) (B := (Rt.Rc.Gen.allocFunc lay cls).blocks[1]!)
              hprocF rfl hlt1 hget1 rfl (by simp only [Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, Lir.Stmt.exec, addr_ctx, Lir.Arg.eval, Option.bind_eq_bind, Option.bind_some, e1, Lir.env_insert_self, hwh])
          have s4 : Lir.semStep raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 2, env := e1 } :: wFr1 :: caller' :: rest } =
              .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := e1.insert 5 p0 } :: wFr1 :: caller' :: rest } false := by
            apply Lir.semStep_next.mpr; rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 1, pos := 2, env := e1 }) hprocF (by rfl) (by rfl)]
            simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval, he1_0, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
          have hf := hfinish p0 mem₁ e1
          cases hwH : mem₁.write? .w64 (p0 + Lir.dispWord 0) hdr with
          | error _ => dsimp only; rw [hwH] at hf; exact .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 hf))))))
          | ok mem₂ =>
            dsimp only; rw [hwH] at hf; dsimp only at hf
            cases hwf : writeFieldsMem mem₂ p0 0 vals with
            | none => dsimp only; rw [hwf] at hf; exact .charge hstep1 (.charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 hf))))))
            | some mem' => dsimp only; rw [hwf] at hf; exact ⟨_, hstep1, .charge hstep2 (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 hf)))))⟩

set_option maxHeartbeats 800000 in
private theorem step_alloc_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size) (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hclsOpt : lay.cls? = some cls) (hok : lay.ok = true)
    (hlen : args.length = c.arity) (hnoDst : argsContainVReg dst args = false)
    (hstmt : B.body[fr₁.pos] = .call [dst] (l.allocWrapper idx) args)
    (hcls : classify l B.body[fr₁.pos] = some (.alloc dst idx lay cls args))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
  cases hargs₁ : Lir.evalArgs fr₁.env args with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, hargs₁])
  | some vals =>
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, postJ, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ :=
      hcp.stmt_split hposLt hcls
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hjbBody hcpNext
    let headOff := Int.ofNat (8 * cls)
    let bytes := UInt64.ofNat (Rt.Rc.classBytes cls)
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let pubInit := Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr) :: mkFieldStores dst 0 args
    have hcpNext' : ChunkPos l F fr₁.label B (fr₁.pos + 1) (fr₂.label + 6) (1 + args.length) := by
      simpa [pubInit, List.length_reverse, mkFieldStores_length, Nat.add_comm] using hcpNext
    have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
    have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
    have hb2 := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb2
    have hb3 := hpre 3 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb3
    have hb4 := hpre 4 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb4
    have hb5 := hpre 5 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb5
    have hjbBody' : jb.body.toList = [.store .w64 (cellAddr dst) (.imm hdr)] ++ mkFieldStores dst 0 args ++ postJ := by
      simpa [pubInit, List.reverse_reverse, List.append_assoc] using hjbBody
    have hjbPos0 : 0 < jb.body.size := by
      have := congrArg List.length hjbBody'; simp only [Array.length_toList, List.length_append, List.length_cons] at this; omega
    have hjbStmt0 : jb.body[0] = .store .w64 (cellAddr dst) (.imm hdr) := by
      have : jb.body.toList[0]? = some (.store .w64 (cellAddr dst) (.imm hdr)) := by rw [hjbBody']; simp
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbPos0] at this; exact Option.some.inj this
    have hpos0Lt : fr₂.pos < (Lir.Stmt.assign baseTmp (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray.size := by simp [hInPos]
    have hget0 : (Lir.Stmt.assign baseTmp (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray[fr₂.pos] =
        .assign baseTmp (.load .w64 .zero (ctxAddr headOff)) := by
      have : (Lir.Stmt.assign baseTmp (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray[fr₂.pos]? =
          some (.assign baseTmp (.load .w64 .zero (ctxAddr headOff))) := by
        rw [← Array.getElem?_toList, List.toList_toArray, List.reverse_cons, hInPos,
          List.getElem?_append_right (by simp), List.length_reverse]; simp
      rwa [Array.getElem?_eq_getElem hpos0Lt, Option.some.injEq] at this
    have hpos0End : fr₂.pos + 1 = (Lir.Stmt.assign baseTmp (.load .w64 .zero (ctxAddr headOff)) :: acc).reverse.toArray.size := by simp [hInPos]
    have hpubRun : ∀ (addr : Lir.Word) (mem₁ : X86.Memory) (envP : Lir.Env),
        AgreeBelow (freshBase F) fr₁.env envP → ∀ (mem₂ mem' : X86.Memory),
        mem₁.write? .w64 (addr + Lir.dispWord 0) hdr = .ok mem₂ → writeFieldsMem mem₂ addr 0 vals = some mem' →
        Sem.Star (Lir.semStep inl)
          { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := envP.insert dst addr, dsts := [] } :: rest₂ } 0
          { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 1 + args.length, env := envP.insert dst addr, dsts := [] } :: rest₂ } := by
      intro addr mem₁ envP hagP mem₂ mem' hwH hwf
      have hargsP : Lir.evalArgs (envP.insert dst addr) args = some vals := by
        rw [evalArgs_insert_not_mem (argsContainVReg_false hnoDst), ← hagP.evalArgs_eq hargsLt, hargs₁]
      have sH : Lir.semStep inl { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := envP.insert dst addr, dsts := [] } :: rest₂ } =
          .next { mem := mem₂, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 1, env := envP.insert dst addr, dsts := [] } :: rest₂ } false :=
        Lir.semStep_next.mpr (Lir.step_stmt hF' hjbGet hjbPos0 hjbStmt0 rfl
          (by simp [cellAddr, Lir.Stmt.exec, addr_cell (envP.insert dst addr) ctx dst addr 0 (by simp), Lir.Arg.eval, hwH]))
      have hst := exec_mkFieldStores (p := inl) (F := inlineCoreFunc l F) (B := jb)
        (fn := fr₂.fn) (lbl := fr₂.label + 6) (dst := dst) (addr := addr) (ctx := ctx)
        (rest := rest₂) (env := envP.insert dst addr)
        hF' hjbGet (by simp) (pre := [.store .w64 (cellAddr dst) (.imm hdr)]) (post := postJ)
        (j := 0) (args := args) (vals := vals) (mem := mem₂) hjbBody' hargsP
      rw [hwf] at hst; exact .free sH (by simpa using hst)
    have hraw := raw_alloc_exec_arr hr (mem := mem) (ctx := ctx) (rest := rest₁) hF hcp.hB hposLt hc hlay hclsOpt hok hlen hstmt hargs₁
    unfold evalAllocReserve at hraw; dsimp only at hraw
    cases hload0 : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord headOff) with
    | none => rw [hload0] at hraw; exact .rawStuckWithin (by omega) hraw
    | some p0 =>
      rw [hload0] at hraw; dsimp only at hraw
      let env0 := fr₂.env.insert baseTmp p0
      have hag0 := hagree.insert_ge hTmpGe p0
      have s0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := env0 } :: rest₂ } false :=
        Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos0Lt hget0 rfl (by simp [ctxAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hload0, env0]))
      by_cases hp0 : Lir.Cond.holds .eq .w64 p0 0 = true
      · simp only [hp0, ↓reduceIte] at hraw
        have s1 := sem_br_true_fwd (fr := { fr₂ with pos := fr₂.pos + 1, env := env0 }) (mem := mem) (ctx := ctx) (rest := rest₂)
          hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, env0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
          hp0 (by simp [Lir.evalArgs]; try rfl) hb2 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
        cases hlb : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.bumpOff) with
        | none => rw [hlb] at hraw; exact .rawStuckWithin (by omega) hraw
        | some b0 =>
          rw [hlb] at hraw; dsimp only at hraw
          let env2 := env0.insert (baseTmp + 2) b0
          have hag2 := hag0.insert_ge (t := baseTmp + 2) (by dsimp only [Lir.VReg] at *; omega) b0
          have s2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := env0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2 } :: rest₂ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt hF' hb2 (by simp) rfl rfl (by simp [ctxAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hlb, env2]))
          cases hll : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.limitOff) with
          | none => rw [hll] at hraw; exact .rawStuckWithin (by omega) hraw
          | some lim =>
            rw [hll] at hraw; dsimp only at hraw
            let env3 := env2.insert (baseTmp + 3) lim
            have hag3 := hag2.insert_ge (t := baseTmp + 3) (by dsimp only [Lir.VReg] at *; omega) lim
            have he3_2 : env3[baseTmp + 2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [env2]
            have s3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := env2 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb2 (by simp) rfl rfl (by simp [ctxAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hll, env3]))
            cases hovf : Lir.Ovf.eval .addC b0 bytes with
            | mk b1 ovf =>
              rw [hovf] at hraw; dsimp only at hraw
              let env4 := env3.insert (baseTmp + 4) b1
              have hag4 := hag3.insert_ge (t := baseTmp + 4) (by dsimp only [Lir.VReg] at *; omega) b1
              cases ovf with
              | true =>
                simp only [↓reduceIte] at hraw
                have s4 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := env4 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr; rw [Lir.step_term (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 }) hF' hb2 rfl]
                  simp [Lir.Arg.eval, he3_2, bytes, hovf, Lir.takeEdge, Lir.evalArgs, hb5, Lir.bindParams, env4]
                have hf5 := Lir.step_fail (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 5, pos := 0, env := env4 }) (rest := rest₂) hF' hb5 rfl rfl
                exact .sameOom (c₁ := 2) (c₂ := 0) (by omega) hraw (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.final (by rw [Lir.semStep, hf5]; exact .fail)))))))
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hraw
                have s4 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := env4 } :: rest₂ } false := by
                  apply Lir.semStep_next.mpr; rw [Lir.step_term (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := env3 }) hF' hb2 rfl]
                  simp [Lir.Arg.eval, he3_2, bytes, hovf, Lir.takeEdge, Lir.evalArgs, hb3, Lir.bindParams, env4]
                have he4_3 : env4[baseTmp + 3]? = some lim := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [env3]
                have he4_2 : env4[baseTmp + 2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), he3_2]
                by_cases hule : Lir.Cond.holds .ule .w64 b1 lim = true
                · simp only [hule, ↓reduceIte] at hraw
                  have s5 := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env4 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                    hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env4]; try rfl) (by simp [Lir.Arg.eval, he4_3]; try rfl)
                    hule (by simp [Lir.evalArgs]; try rfl) hb4 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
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
                        rw [hwf] at hraw; obtain ⟨s₁, hs₁, hst₁⟩ := hraw
                        have s6 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := env4 } :: rest₂ } =
                            .next { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 1, env := env4 } :: rest₂ } false :=
                          Lir.semStep_next.mpr (Lir.step_stmt hF' hb4 (by simp) rfl rfl (by simp [ctxAddr, Lir.Stmt.exec, addr_ctx, Lir.Arg.eval, env4, hwb]))
                        have s7 : Lir.semStep inl { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 1, env := env4 } :: rest₂ } =
                            .next { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := env4.insert dst b0, dsts := [] } :: rest₂ } false := by
                          simpa [hdst₂] using sem_jump_fwd (fr := { fr₂ with label := fr₂.label + 4, pos := 1, env := env4 }) (mem := mem₁) (ctx := ctx) (rest := rest₂)
                            (vals := [b0]) (ρ' := env4.insert dst b0) hF' hb4 rfl rfl
                            (by simp [Lir.evalArgs, Lir.Arg.eval, he4_2]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                        exact .sync hs₁ hst₁ s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 (hpubRun b0 mem₁ env4 hag4 mem₂ mem' hwH hwf)))))))) (by simp)
                          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag4.insert_same dst b0) rfl) hrest, fun _ _ h => by cases h; rfl⟩
                · have huleF : Lir.Cond.holds .ule .w64 b1 lim = false := by simpa using hule
                  simp only [huleF, Bool.false_eq_true, ↓reduceIte] at hraw
                  have s5 := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := env4 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                    hF' hb3 rfl rfl (by simp [Lir.Arg.eval, env4]; try rfl) (by simp [Lir.Arg.eval, he4_3]; try rfl)
                    huleF (by simp [Lir.evalArgs]; try rfl) hb5 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                  have hf5 := Lir.step_fail (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 5, pos := 0, env := env4 }) (rest := rest₂) hF' hb5 rfl rfl
                  exact .sameOom (c₁ := 2) (c₂ := 0) (by omega) hraw (.free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.final (by rw [Lir.semStep, hf5]; exact .fail))))))))
      · have hp0F : Lir.Cond.holds .eq .w64 p0 0 = false := by simpa using hp0
        simp only [hp0F, Bool.false_eq_true, ↓reduceIte] at hraw
        have s1 := sem_br_false_fwd (fr := { fr₂ with pos := fr₂.pos + 1, env := env0 }) (mem := mem) (ctx := ctx) (rest := rest₂)
          hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, env0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
          hp0F (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
        cases hlp1 : Lir.loadWord mem .w64 .zero (p0 + Lir.dispWord 0) with
        | none => rw [hlp1] at hraw; exact .rawStuckWithin (by omega) hraw
        | some p1 =>
          rw [hlp1] at hraw; dsimp only at hraw
          let env1 := env0.insert (baseTmp + 1) p1
          have hag1 := hag0.insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) p1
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
                rw [hwf] at hraw; obtain ⟨s₁, hs₁, hst₁⟩ := hraw
                have s2 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := env0 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env1 } :: rest₂ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl
                    (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell env0 ctx baseTmp p0 0 (by simp [env0]), hlp1, env1]))
                have s3 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := env1 } :: rest₂ } =
                    .next { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := env1 } :: rest₂ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl (by
                    have hwh' : mem.write? .w64 (ctx + Lir.dispWord (8 * (cls : Int))) p1 = .ok mem₁ := by
                      simpa [headOff] using hwh
                    simp [ctxAddr, Lir.Stmt.exec, addr_ctx, Lir.Arg.eval, env1, hwh']))
                have s4 : Lir.semStep inl { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := env1 } :: rest₂ } =
                    .next { mem := mem₁, ctx, stack := { fr₂ with label := fr₂.label + 6, pos := 0, env := env1.insert dst p0, dsts := [] } :: rest₂ } false := by
                  simpa [hdst₂] using sem_jump_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 2, env := env1 }) (mem := mem₁) (ctx := ctx) (rest := rest₂)
                    (vals := [p0]) (ρ' := env1.insert dst p0) hF' hb1 rfl rfl
                    (by simp [Lir.evalArgs, Lir.Arg.eval, he1_0]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                exact .sync hs₁ hst₁ s0 (.free s1 (.free s2 (.free s3 (.free s4 (hpubRun p0 mem₁ env1 hag1 mem₂ mem' hwH hwf))))) (by simp)
                  ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext' (hag1.insert_same dst p0) rfl) hrest, fun _ _ h => by cases h; rfl⟩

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
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
  have hcapLt : argMax cap 0 < freshBase F := by
    have hargs := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
    cases cap with
    | imm _ => simp [argMax, freshBase]
    | v y => exact Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargs
  cases hcap₁ : cap.eval fr₁.env with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, hcap₁])
  | some vCap =>
    have hcap₂ : cap.eval fr₂.env = some vCap := (hagree.arg_eval hcapLt).symm.trans hcap₁
    obtain ⟨⟨baseTmp, blk, hTmpGe, hblk, hsz, hs0, hs1⟩, hcpNext⟩ := hcp.stmt_arrEmpty hposLt hcls
    have hst0 : blk.body[fr₂.pos] = .assign baseTmp (.arg cap) := by
      rw [Array.getElem?_eq_getElem (by omega)] at hs0; exact Option.some.inj hs0
    have hst1 : blk.body[fr₂.pos + 1] = .assign dst (.arg (.imm 1)) := by
      rw [Array.getElem?_eq_getElem hsz] at hs1; exact Option.some.inj hs1
    let wFr : Lir.Frame := { fn := arrOpWrapperId l 0, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 vCap }
    let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    have sCall : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr :: caller₁' :: rest₁ } true :=
      Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, hcap₁]; try rfl)
        (by simp [Lir.enter, hr.wrapEmpty, wrapEmpty, Lir.bindParams, wFr]))
    have sRet : Lir.semStep raw { mem, ctx, stack := wFr :: caller₁' :: rest₁ } =
        .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false :=
      Lir.semStep_next.mpr (Lir.step_ret_caller hr.wrapEmpty wrapEmpty_b0 rfl rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl))
    have sInl0 : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
        .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := fr₂.env.insert baseTmp vCap } :: rest₂ } false :=
      Lir.semStep_next.mpr (Lir.step_stmt hF' hblk (by omega) hst0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, hcap₂]))
    have sInl1 : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := fr₂.env.insert baseTmp vCap } :: rest₂ } =
        .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := (fr₂.env.insert baseTmp vCap).insert dst 1 } :: rest₂ } false :=
      Lir.semStep_next.mpr (Lir.step_stmt hF' hblk hsz hst1 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval]))
    exact .sync sCall (.single sRet) sInl0 (.single sInl1) (by simp)
      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext ((hagree.insert_ge hTmpGe vCap).insert_same dst 1) hdst₂) hrest,
        fun _ _ h => by cases h; rfl⟩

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
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
  have harrLt : (arr : Nat) < freshBase F :=
    Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self)
      (call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt)))
  cases harr₁ : fr₁.env[arr]? with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, harr₁])
  | some vArr =>
    have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
      hcp.stmt_split hposLt hcls
    simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
    have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
    have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
    have hinPosEnd : fr₂.pos = acc.reverse.toArray.size := by simp [hInPos]
    let wEnv : Lir.Env := ({} : Lir.Env).insert 0 vArr
    let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 2, label := 0, pos := 0, env := wEnv }
    have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
      Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval, harr₁]; try rfl)
        (by simp [Lir.enter, hr.wrapSize, wrapSize, Lir.bindParams, wFr0, wEnv]))
    by_cases hodd : Lir.Cond.holds .tnz .w64 vArr 1 = true
    · have hw0 := sem_br_true_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
        hr.wrapSize (wrapSize_b0 _) rfl rfl (by simp [Lir.Arg.eval, wFr0, wEnv]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
        hodd (by simp [Lir.evalArgs]; try rfl) (wrapSize_b1 _) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
      have hw1 : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst 1, dsts := [] } :: rest₁ } false :=
        Lir.semStep_next.mpr (Lir.step_ret_caller hr.wrapSize (wrapSize_b1 _) rfl rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl))
      have hs₂ := sem_br_true_fwd (mem := mem) (ctx := ctx) (rest := rest₂) (vals := [1]) (ρ' := fr₂.env.insert dst 1) hF' hb0 hinPosEnd rfl
        (by simp [Lir.Arg.eval, harr₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl) hodd
        (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
      exact .sync hs₁ (.free hw0 (.single hw1)) hs₂ (.refl _) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
    · have hoddF : Lir.Cond.holds .tnz .w64 vArr 1 = false := by simpa using hodd
      have hw0 := sem_br_false_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
        hr.wrapSize (wrapSize_b0 _) rfl rfl (by simp [Lir.Arg.eval, wFr0, wEnv]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
        hoddF (by simp [Lir.evalArgs]; try rfl) (wrapSize_b2 _) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
      let sEnv : Lir.Env := ({} : Lir.Env).insert 0 vArr
      let sFr0 : Lir.Frame := { fn := (wrapperFns l).size, label := 0, pos := 0, env := sEnv }
      let wFr2 : Lir.Frame := { fn := arrOpWrapperId l 2, label := 2, pos := 1, env := wEnv, dsts := [1] }
      have hw2c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } true :=
        Lir.semStep_next.mpr (Lir.step_call hr.wrapSize (wrapSize_b2 _) (by simp) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv]; try rfl)
          (by simp [Lir.enter, hr.opsSize, Ops.size, Lir.bindParams, sFr0, sEnv]))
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
            .next { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv.insert 1 sz } :: wFr2 :: caller₁' :: rest₁ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hr.opsSize opsSize_b0 (by simp [sFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, sFr0, haddrS, hsz]))
        have hsR : Lir.semStep raw { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv.insert 1 sz } :: wFr2 :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr2 with env := wEnv.insert 1 sz, dsts := [] } :: caller₁' :: rest₁ } false :=
          Lir.semStep_next.mpr (Lir.step_ret_caller hr.opsSize opsSize_b0 (by simp) rfl
            (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [wFr2, Lir.bindParams]; try rfl))
        have hw2a : Lir.semStep raw { mem, ctx, stack := { wFr2 with env := wEnv.insert 1 sz, dsts := [] } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr2 with pos := 2, env := (wEnv.insert 1 sz).insert 2 sh, dsts := [] } :: caller₁' :: rest₁ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hr.wrapSize (wrapSize_b2 _) (by simp [wFr2]) rfl rfl
            (by simp [wFr2, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, sh, shiftMask_w64_one]))
        have hw2b : Lir.semStep raw { mem, ctx, stack := { wFr2 with pos := 2, env := (wEnv.insert 1 sz).insert 2 sh, dsts := [] } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr2 with pos := 3, env := ((wEnv.insert 1 sz).insert 2 sh).insert 3 ret, dsts := [] } :: caller₁' :: rest₁ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hr.wrapSize (wrapSize_b2 _) (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, ret]))
        have hw2r : Lir.semStep raw { mem, ctx, stack := { wFr2 with pos := 3, env := ((wEnv.insert 1 sz).insert 2 sh).insert 3 ret, dsts := [] } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst ret, dsts := [] } :: rest₁ } false :=
          Lir.semStep_next.mpr (Lir.step_ret_caller hr.wrapSize (wrapSize_b2 _) (by simp) rfl
            (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl))
        have hs₂ := sem_br_false_fwd (mem := mem) (ctx := ctx) (rest := rest₂) hF' hb0 hinPosEnd rfl (by simp [Lir.Arg.eval, harr₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
          hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
        let e1 := fr₂.env.insert baseTmp sz
        let e2 := e1.insert (baseTmp + 1) sh
        let e3 := e2.insert (baseTmp + 2) ret
        have haddrArr := addr_cell_arr fr₂.env ctx arr vArr 8 harr₂
        have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrArr, hsz, e1]))
        have hi1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e1, e2, sh, shiftMask_w64_one]))
        have hi1c : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, e2, e3, ret]))
        have hi1j := sem_jump_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 }) (mem := mem) (ctx := ctx) (rest := rest₂)
          (vals := [ret]) (ρ' := e3.insert dst ret) hF' hb1 (by simp) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, e3]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
        have hag' := (((hagree.insert_ge hTmpGe sz).insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) sh).insert_ge
          (t := baseTmp + 2) (by dsimp only [Lir.VReg] at *; omega) ret).insert_same dst ret
        exact .sync hs₁ (.free hw0 (.charge hw2c (.free hs0 (.free hsR (.free hw2a (.free hw2b (.single hw2r)))))))
          hs₂ (.free hi1a (.free hi1b (.free hi1c (.single hi1j)))) (by simp)
          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

/-- Uniform static-kind `arrGet dst arr idx k` simulation across all 5 `ElemKind`s! -/
private theorem step_arrGet_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {idx : Lir.Arg} {k : ElemKind}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (wrapGetId l k) [.v arr, idx])
    (hcls : classify l B.body[fr₁.pos] = some (.arrGet dst arr idx k))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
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
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_2_none harr₁ hidx₁])
    | some vIdx =>
      have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
      have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
      obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, tail, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ :=
        hcp.stmt_split hposLt hcls
      simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hjbBody hcpNext
      have hb0 : (inlineCoreFunc l F).blocks[fr₂.label]? = some {
          params, body := (idxDecodeRev k baseTmp (baseTmp + 2) idx ++ acc).reverse.toArray,
          term := .br .tnz .w64 (.v arr) (.imm 1) ⟨fr₂.label + 2, []⟩ ⟨fr₂.label + 1, []⟩, cold := B.cold } := by
        simpa using hpre 0 (by decide)
      have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
      have hbTrap := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbTrap
      have hpos0End : fr₂.pos + (idxDecodeRev k baseTmp (baseTmp + 2) idx).length =
          (idxDecodeRev k baseTmp (baseTmp + 2) idx ++ acc).reverse.toArray.size := by
        simp [hInPos]
      let iVal : Lir.Word := untagIdx k vIdx
      let e0 : Lir.Env := (idxPreEnv k (baseTmp + 2) fr₂.env vIdx).insert baseTmp iVal
      have harrE0 : e0[arr]? = some vArr := by
        simp only [e0]
        rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega),
          idxPreEnv_get_lt (by dsimp only [Lir.VReg] at *; omega)]
        exact harr₂
      obtain ⟨s₂a, hs₂a, hs₂aStar⟩ := idxDecode_steps (p := inl) (mem := mem) (ctx := ctx)
        (rest := rest₂) k baseTmp (baseTmp + 2) idx acc [] hF' hb0 (by simp) hInPos hidx₂
      let wEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vIdx
      let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
      let wFr0 : Lir.Frame := { fn := wrapGetId l k, label := 0, pos := 0, env := wEnv }
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
          .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
        Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (evalArgs_2 harr₁ hidx₁)
          (by simp [Lir.enter, hr.wrapGet k, wrapGetFunc_params l k, Lir.bindParams, wFr0, wEnv]))
      have hw0_0 : wEnv[0]? = some vArr := by simp only [wEnv, Lir.env_insert_get]; rfl
      by_cases hodd : Lir.Cond.holds .tnz .w64 vArr 1 = true
      · have hw0 := sem_br_true_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
          (hr.wrapGet k) (wrapGetFunc_b0 l k) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
          (by simp [Lir.Arg.eval]; try rfl) hodd (by simp [Lir.evalArgs]; try rfl)
          (wrapGetFunc_b1 l k) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
        have hwTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { wFr0 with label := 1, pos := 0 }) (rest := caller₁' :: rest₁)
          (hr.wrapGet k) (wrapGetFunc_b1 l k) rfl rfl
        have hiBr := sem_br_true_fwd (fr := { fr₂ with pos := fr₂.pos + (idxDecodeRev k baseTmp (baseTmp + 2) idx).length, env := e0 }) (mem := mem) (ctx := ctx) (rest := rest₂)
          hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
          hodd (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
        have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := e0 }) (rest := rest₂) hF' hbTrap rfl rfl
        exact .sameTrap (c₁ := 1) (by omega)
          (.charge hs₁ (.free hw0 (.final (by rw [Lir.semStep, hwTrap]; exact .trap))))
          (.free hs₂a (reaches_of_star_reaches (k := 0) hs₂aStar (.free hiBr (.final (by rw [Lir.semStep, hiTrap]; exact .trap)))))
      · have hoddF : Lir.Cond.holds .tnz .w64 vArr 1 = false := by simpa using hodd
        obtain ⟨wB2, hwB2, hwB2p⟩ := wrapGetFunc_b2_params l k
        have hw0 := sem_br_false_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
          (hr.wrapGet k) (wrapGetFunc_b0 l k) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
          (by simp [Lir.Arg.eval]; try rfl) hoddF (by simp [Lir.evalArgs]; try rfl)
          hwB2 (by simp [hwB2p, Lir.bindParams]; try rfl) (by simp [wFr0])
        let gEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 iVal
        let gFr0 : Lir.Frame := { fn := opsGetId l k, label := 0, pos := 0, env := gEnv }
        have hToOps : ∃ wRetFr,
            Sem.Star (Lir.semStep raw) { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } 1
              { mem, ctx, stack := gFr0 :: wRetFr :: caller₁' :: rest₁ } ∧
            (∀ (vElem : Lir.Word) (envG : Lir.Env), envG[3]? = some vElem →
              Sem.Star (Lir.semStep raw)
                { mem, ctx, stack := { gFr0 with label := 1, pos := 1, env := envG } :: wRetFr :: caller₁' :: rest₁ } 0
                { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vElem, dsts := [] } :: rest₁ }) := by
          cases k with
          | boxed =>
            let wEnv1 := wEnv.insert 4 (X86.Width.truncate .w64 (vIdx - 1))
            let wEnv2 := wEnv1.insert 2 iVal
            refine ⟨{ fn := wrapGetId l .boxed, label := 2, pos := 3, env := wEnv2, dsts := [3] }, ?_, ?_⟩
            · have hsSub : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } =
                  .next { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv1 } :: caller₁' :: rest₁ } false :=
                Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapGet .boxed) (wrapGet_b2 l) (by simp) rfl rfl
                  (by simp [wFr0, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, wEnv, wEnv1]))
              have hsRor : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv1 } :: caller₁' :: rest₁ } =
                  .next { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv2 } :: caller₁' :: rest₁ } false :=
                Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapGet .boxed) (wrapGet_b2 l) (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, wEnv1, wEnv2, iVal, untagIdx, ElemKind.isBoxed]))
              have hsC : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv2 } :: caller₁' :: rest₁ } =
                  .next { mem, ctx, stack := gFr0 :: { fn := wrapGetId l .boxed, label := 2, pos := 3, env := wEnv2, dsts := [3] } :: caller₁' :: rest₁ } true :=
                Lir.semStep_next.mpr (Lir.step_call (hr.wrapGet .boxed) (wrapGet_b2 l) (by simp) rfl
                  (by simp only [Lir.evalArgs, Lir.Arg.eval, wEnv2, wEnv1, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; try rfl)
                  (by simp [Lir.enter, hr.opsGet .boxed, Ops.get, Lir.bindParams, gFr0, gEnv]))
              exact .free hsSub (.free hsRor (.charge hsC (.refl _)))
            · intro vElem envG h3
              have r1 : Lir.semStep raw { mem, ctx, stack := { gFr0 with label := 1, pos := 1, env := envG } :: { fn := wrapGetId l .boxed, label := 2, pos := 3, env := wEnv2, dsts := [3] } :: caller₁' :: rest₁ } =
                  .next { mem, ctx, stack := { fn := wrapGetId l .boxed, label := 2, pos := 3, env := wEnv2.insert 3 vElem, dsts := [] } :: caller₁' :: rest₁ } false :=
                Lir.semStep_next.mpr (Lir.step_ret_caller (hr.opsGet .boxed) (opsGet_b1 .boxed) (by simp) rfl
                  (by simp [Lir.evalArgs, Lir.Arg.eval, h3]; try rfl) (by simp [Lir.bindParams]; try rfl))
              have r2 : Lir.semStep raw { mem, ctx, stack := { fn := wrapGetId l .boxed, label := 2, pos := 3, env := wEnv2.insert 3 vElem, dsts := [] } :: caller₁' :: rest₁ } =
                  .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vElem, dsts := [] } :: rest₁ } false :=
                Lir.semStep_next.mpr (Lir.step_ret_caller (hr.wrapGet .boxed) (wrapGet_b2 l) (by simp) rfl
                  (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl))
              exact .free r1 (.single r2)
          | packed pw =>
            refine ⟨{ fn := wrapGetId l (.packed pw), label := 2, pos := 1, env := wEnv, dsts := [2] }, ?_, ?_⟩
            · have hsC : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } =
                  .next { mem, ctx, stack := gFr0 :: { fn := wrapGetId l (.packed pw), label := 2, pos := 1, env := wEnv, dsts := [2] } :: caller₁' :: rest₁ } true :=
                Lir.semStep_next.mpr (Lir.step_call (vs := [vArr, vIdx]) (hr.wrapGet (.packed pw)) (wrapGetRaw_b2 l pw) (by simp) rfl
                  (by simp only [wFr0, Lir.evalArgs, Lir.Arg.eval, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                  (by simp [Lir.enter, hr.opsGet (.packed pw), Ops.get, Lir.bindParams, gFr0, gEnv, iVal, untagIdx, ElemKind.isBoxed]))
              exact .charge hsC (.refl _)
            · intro vElem envG h3
              have r1 : Lir.semStep raw { mem, ctx, stack := { gFr0 with label := 1, pos := 1, env := envG } :: { fn := wrapGetId l (.packed pw), label := 2, pos := 1, env := wEnv, dsts := [2] } :: caller₁' :: rest₁ } =
                  .next { mem, ctx, stack := { fn := wrapGetId l (.packed pw), label := 2, pos := 1, env := wEnv.insert 2 vElem, dsts := [] } :: caller₁' :: rest₁ } false :=
                Lir.semStep_next.mpr (Lir.step_ret_caller (hr.opsGet (.packed pw)) (opsGet_b1 (.packed pw)) (by simp) rfl
                  (by simp [Lir.evalArgs, Lir.Arg.eval, h3]; try rfl) (by simp [Lir.bindParams]; try rfl))
              have r2 : Lir.semStep raw { mem, ctx, stack := { fn := wrapGetId l (.packed pw), label := 2, pos := 1, env := wEnv.insert 2 vElem, dsts := [] } :: caller₁' :: rest₁ } =
                  .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vElem, dsts := [] } :: rest₁ } false :=
                Lir.semStep_next.mpr (Lir.step_ret_caller (hr.wrapGet (.packed pw)) (wrapGetRaw_b2 l pw) (by simp) rfl
                  (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]; try rfl))
              exact .free r1 (.single r2)
        obtain ⟨wRetFr, hToG, hFromG⟩ := hToOps
        have haddrG0 := addr_cell_arr gEnv ctx 0 vArr 8 (by simp only [gEnv, Lir.env_insert_get]; rfl)
        cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
        | none =>
          have hstk : Lir.step raw { mem, ctx, stack := gFr0 :: wRetFr :: caller₁' :: rest₁ } = .stuck :=
            step_stmt_none (hr.opsGet k) (opsGet_b0 k) (by simp [gFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, gFr0, haddrG0, hsz])
          exact .rawStuckWithin (c₁ := 2) (by omega)
            (.charge hs₁ (.free hw0 (reaches_of_star_reaches (k := 0) hToG (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
        | some vSz =>
          let gEnv1 := gEnv.insert 2 vSz
          have hg0a : Lir.semStep raw { mem, ctx, stack := gFr0 :: wRetFr :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { gFr0 with pos := 1, env := gEnv1 } :: wRetFr :: caller₁' :: rest₁ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt (hr.opsGet k) (opsGet_b0 k) (by simp [gFr0]) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, gFr0, haddrG0, hsz, gEnv1]))
          have hg1_1 : gEnv1[1]? = some iVal := by simp only [gEnv1, gEnv, Lir.env_insert_get]; rfl
          let e1 := e0.insert (baseTmp + 1) vSz
          have hiBr0 := sem_br_false_fwd (fr := { fr₂ with pos := fr₂.pos + (idxDecodeRev k baseTmp (baseTmp + 2) idx).length, env := e0 }) (mem := mem) (ctx := ctx) (rest := rest₂)
            hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
          have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
              .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e0 ctx arr vArr 8 harrE0, hsz, e1]))
          have ht0E1 : e1[baseTmp]? = some iVal := by
            simp only [e1]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
          by_cases huge : Lir.Cond.holds .uge .w64 iVal vSz = true
          · have hultF : Lir.Cond.holds .ult .w64 iVal vSz = false := cond_ult_of_uge_true huge
            have hg0b := sem_br_false_fwd (fr := { gFr0 with pos := 1, env := gEnv1 }) (rest := wRetFr :: caller₁' :: rest₁)
              (mem := mem) (ctx := ctx) (hr.opsGet k) (opsGet_b0 k) (by simp) rfl
              (by simp [Lir.Arg.eval, hg1_1]; try rfl) (by simp [Lir.Arg.eval, gEnv1]; try rfl)
              hultF (by simp [Lir.evalArgs]; try rfl) (opsGet_b2 k) (by simp [Lir.bindParams]; try rfl) (by simp [gFr0])
            have hgTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { gFr0 with label := 2, pos := 0, env := gEnv1 }) (rest := wRetFr :: caller₁' :: rest₁)
              (hr.opsGet k) (opsGet_b2 k) rfl rfl
            have hi1b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E1]; try rfl) (by simp [Lir.Arg.eval, e1]; try rfl)
              huge (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 }) (rest := rest₂) hF' hbTrap rfl rfl
            exact .sameTrap (c₁ := 2) (by omega)
              (.charge hs₁ (.free hw0 (reaches_of_star_reaches (k := 0) hToG (.free hg0a (.free hg0b (.final (by rw [Lir.semStep, hgTrap]; exact .trap)))))))
              (.free hs₂a (reaches_of_star_reaches (k := 0) hs₂aStar (.free hiBr0 (.free hi1a (.free hi1b (.final (by rw [Lir.semStep, hiTrap]; exact .trap)))))))
          · have hugeF : Lir.Cond.holds .uge .w64 iVal vSz = false := by simpa using huge
            have hult : Lir.Cond.holds .ult .w64 iVal vSz = true := cond_ult_of_uge_false hugeF
            have hg0b := sem_br_true_fwd (fr := { gFr0 with pos := 1, env := gEnv1 }) (rest := wRetFr :: caller₁' :: rest₁)
              (mem := mem) (ctx := ctx) (hr.opsGet k) (opsGet_b0 k) (by simp) rfl
              (by simp [Lir.Arg.eval, hg1_1]; try rfl) (by simp [Lir.Arg.eval, gEnv1]; try rfl)
              hult (by simp [Lir.evalArgs]; try rfl) (opsGet_b1 k) (by simp [Lir.bindParams]; try rfl) (by simp [gFr0])
            have haddrElemG := opsElemAtK_eval k gEnv1 ctx 0 1 vArr iVal (by simp only [gEnv1, gEnv, Lir.env_insert_get]; rfl) hg1_1
            cases helem : Lir.loadWord mem k.width .zero (vArr + iVal * k.scale.word + 24) with
            | none =>
              have hstk : Lir.step raw { mem, ctx, stack := { gFr0 with label := 1, pos := 0, env := gEnv1 } :: wRetFr :: caller₁' :: rest₁ } = .stuck :=
                step_stmt_none (hr.opsGet k) (opsGet_b1 k) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElemG, helem])
              exact .rawStuckWithin (c₁ := 2) (by omega)
                (.charge hs₁ (.free hw0 (reaches_of_star_reaches (k := 0) hToG (.free hg0a (.free hg0b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))
            | some vElem =>
              have hg1a : Lir.semStep raw { mem, ctx, stack := { gFr0 with label := 1, pos := 0, env := gEnv1 } :: wRetFr :: caller₁' :: rest₁ } =
                  .next { mem, ctx, stack := { gFr0 with label := 1, pos := 1, env := gEnv1.insert 3 vElem } :: wRetFr :: caller₁' :: rest₁ } false :=
                Lir.semStep_next.mpr (Lir.step_stmt (hr.opsGet k) (opsGet_b1 k) (by simp) rfl rfl
                  (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElemG, helem]))
              have hjbSz : 0 < jb.body.size := by
                have := congrArg List.length hjbBody; rw [Array.length_toList] at this; simp at this; omega
              have hjb0 : jb.body[0] = .assign dst (.load k.width .zero (elemAddrK k arr baseTmp)) := by
                have : jb.body.toList[0]? = some (.assign dst (.load k.width .zero (elemAddrK k arr baseTmp))) := by rw [hjbBody]; simp
                rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbSz] at this; exact Option.some.inj this
              have hi1b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E1]; try rfl) (by simp [Lir.Arg.eval, e1]; try rfl)
                hugeF (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
              have harrE1 : e1[arr]? = some vArr := by
                simp only [e1]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact harrE0
              have haddrElemI := elemAddrK_eval k e1 ctx arr baseTmp vArr iVal harrE1 ht0E1
              have hiCont : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e1.insert dst vElem } :: rest₂ } false :=
                Lir.semStep_next.mpr (Lir.step_stmt hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElemI, helem]))
              have hag' := (((agree_idxPreEnv hagree k (tX := baseTmp + 2) (by dsimp only [Lir.VReg] at *; omega) vIdx).insert_ge hTmpGe iVal).insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) vSz).insert_same dst vElem
              exact .sync hs₁ (.free hw0 (hToG.trans (.free hg0a (.free hg0b (.free hg1a (hFromG vElem _ (by simp)))))))
                hs₂a (hs₂aStar.trans (.free hiBr0 (.free hi1a (.free hi1b (.single hiCont))))) (by simp)
                ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

set_option maxHeartbeats 600000 in
/-- Static-kind boxed `arrSet dst arr idx val .boxed` simulation. -/
private theorem step_arrSet_boxed {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {idx val : Lir.Arg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (arrOpWrapperId l 4) [.v arr, idx, val])
    (hcls : classify l B.body[fr₁.pos] = some (.arrSet dst arr idx val .boxed))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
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
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_3_none2 harr₁ hidx₁])
    | some vIdx =>
      cases hval₁ : val.eval fr₁.env with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_3_none3 harr₁ hidx₁ hval₁])
      | some vVal =>
        have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
        have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
        obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
          hcp.stmt_split hposLt hcls
        simp only [stepSingle, hcls, siteExtra, ElemKind.isBoxed, ↓reduceIte] at hpre hjbGet hjbParams hcpNext
        have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
        have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
        have hb2 := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb2
        have hbStore := hpre 3 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbStore
        have hbDec := hpre 4 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbDec
        have hbSlow := hpre 5 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbSlow
        have hbTrap := hpre 6 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbTrap
        let iVal : Lir.Word := untagIdx .boxed vIdx
        let xVal : Lir.Word := X86.Width.truncate .w64 (vIdx - 1)
        let body0 := (Lir.Stmt.assign (baseTmp + 1) (.arg val) ::
          (idxDecodeRev .boxed baseTmp (baseTmp + 7) idx ++ acc)).reverse.toArray
        have hbody : body0.toList = acc.reverse ++ Lir.Stmt.assign (baseTmp + 7) (.bin .sub .w64 idx (.imm 1)) ::
            Lir.Stmt.assign baseTmp (.bin .ror .w64 (.v (baseTmp + 7)) (.imm 1)) ::
            [Lir.Stmt.assign (baseTmp + 1) (.arg val)] := by
          simp [body0, idxDecodeRev, ElemKind.isBoxed]
        obtain ⟨hpos0Lt, hget0⟩ := body_at (xs := body0) (n := fr₂.pos) hbody (by rw [hInPos, List.length_reverse])
        obtain ⟨hpos1Lt, hget1⟩ := body_at (xs := body0)
          (pre := acc.reverse ++ [Lir.Stmt.assign (baseTmp + 7) (.bin .sub .w64 idx (.imm 1))])
          (s := Lir.Stmt.assign baseTmp (.bin .ror .w64 (.v (baseTmp + 7)) (.imm 1)))
          (post := [Lir.Stmt.assign (baseTmp + 1) (.arg val)]) (n := fr₂.pos + 1) (by rw [hbody]; simp) (by simp [hInPos])
        obtain ⟨hpos2Lt, hget2⟩ := body_at (xs := body0)
          (pre := acc.reverse ++ [Lir.Stmt.assign (baseTmp + 7) (.bin .sub .w64 idx (.imm 1)),
            Lir.Stmt.assign baseTmp (.bin .ror .w64 (.v (baseTmp + 7)) (.imm 1))])
          (s := Lir.Stmt.assign (baseTmp + 1) (.arg val)) (post := []) (n := fr₂.pos + 2) (by rw [hbody]; simp) (by simp [hInPos])
        have hpos0End : fr₂.pos + 3 = body0.size := by
          rw [← Array.length_toList, hbody]; simp [hInPos]
        let ex := fr₂.env.insert (baseTmp + 7) xVal
        let e0 := ex.insert baseTmp iVal
        let e1 := e0.insert (baseTmp + 1) vVal
        have hag0 := (hagree.insert_ge (t := baseTmp + 7) (by dsimp only [Lir.VReg] at *; omega) xVal).insert_ge
          hTmpGe iVal
        have hag1 := hag0.insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) vVal
        have hvalE0 : val.eval e0 = some vVal := (hag0.arg_eval hvalLt).symm.trans hval₁
        have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
        have ht0E1 : e1[baseTmp]? = some iVal := by simp only [e1]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
        have hs₂a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := ex } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos0Lt hget0 rfl
            (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hidx₂]; simp [Lir.BinOp.eval, Lir.Arg.eval, ex, xVal]))
        have hs₂r : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := ex } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos1Lt hget1 rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, ex, e0, iVal, xVal, untagIdx,
              ElemKind.isBoxed]))
        have hs₂b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 3, env := e1 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos2Lt hget2 rfl (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hvalE0]; rfl))
        let wEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 vIdx).insert 2 vVal
        let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
        let wFr0 : Lir.Frame := { fn := arrOpWrapperId l 4, label := 0, pos := 0, env := wEnv }
        have hwsB : raw.funcs[arrOpWrapperId l 4]? = some (wrapSet (wrapperFns l)) := hr.wrapSet .boxed
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
            .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
          Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (evalArgs_3 harr₁ hidx₁ hval₁)
            (by simp [Lir.enter, hwsB, wrapSet, Lir.bindParams, wFr0, wEnv]))
        have hw0_0 : wEnv[0]? = some vArr := by simp only [wEnv, Lir.env_insert_get]; rfl
        by_cases hodd : Lir.Cond.holds .tnz .w64 vArr 1 = true
        · have hw0 := sem_br_true_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
            hwsB (wrapSet_b0 l) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) hodd (by simp [Lir.evalArgs]; try rfl)
            (wrapSet_b1 l) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
          have hwTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { wFr0 with label := 1, pos := 0 }) (rest := caller₁' :: rest₁) hwsB (wrapSet_b1 l) rfl rfl
          have hiBr := sem_br_true_fwd (fr := { fr₂ with pos := fr₂.pos + 3, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
            hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            hodd (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
          have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 6, pos := 0, env := e1 }) (rest := rest₂) hF' hbTrap rfl rfl
          exact .sameTrap (c₁ := 1) (by omega)
            (.charge hs₁ (.free hw0 (.final (by rw [Lir.semStep, hwTrap]; exact .trap))))
            (.free hs₂a (.free hs₂r (.free hs₂b (.free hiBr (.final (by rw [Lir.semStep, hiTrap]; exact .trap))))))
        · have hoddF : Lir.Cond.holds .tnz .w64 vArr 1 = false := by simpa using hodd
          have hw0 := sem_br_false_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
            hwsB (wrapSet_b0 l) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) hoddF (by simp [Lir.evalArgs]; try rfl)
            (wrapSet_b2 l) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
          let wEnv1 := wEnv.insert 6 xVal
          let wEnv2 := wEnv1.insert 3 iVal
          have hw0_1 : wEnv[1]? = some vIdx := by simp only [wEnv, Lir.env_insert_get]; rfl
          have hw2a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv1 } :: caller₁' :: rest₁ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt hwsB (wrapSet_b2 l) (by simp) rfl rfl
              (by simp [wFr0, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, hw0_1, wEnv1, xVal]))
          have hw2r : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv1 } :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv2 } :: caller₁' :: rest₁ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt hwsB (wrapSet_b2 l) (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, wEnv1, wEnv2, iVal, xVal, untagIdx,
                ElemKind.isBoxed]))
          let sEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 iVal).insert 2 vVal
          let sFr0 : Lir.Frame := { fn := opsSetId l .boxed, label := 0, pos := 0, env := sEnv }
          let wFr2 : Lir.Frame := { fn := arrOpWrapperId l 4, label := 2, pos := 3, env := wEnv2, dsts := [4, 5] }
          have hw2c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv2 } :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } true :=
            Lir.semStep_next.mpr (Lir.step_call hwsB (wrapSet_b2 l) (by simp) rfl
              (by simp only [Lir.evalArgs, Lir.Arg.eval, wEnv2, wEnv1, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; try rfl)
              (by simp [Lir.enter, hr.opsSet .boxed, Ops.set, Lir.bindParams, sFr0, sEnv]))
          have haddrS0 := addr_cell_arr sEnv ctx 0 vArr 8 (by simp only [sEnv, Lir.env_insert_get]; rfl)
          cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
          | none =>
            have hstk : Lir.step raw { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
              step_stmt_none (hr.opsSet .boxed) (opsSet_b0 _ .boxed) (by simp [sFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, sFr0, haddrS0, hsz])
            exact .rawStuckWithin (c₁ := 2) (by omega)
              (.charge hs₁ (.free hw0 (.free hw2a (.free hw2r (.charge hw2c (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))
          | some vSz =>
            let sEnv1 := sEnv.insert 3 vSz
            have hS0a : Lir.semStep raw { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } =
                .next { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv1 } :: wFr2 :: caller₁' :: rest₁ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt (hr.opsSet .boxed) (opsSet_b0 _ .boxed) (by simp [sFr0]) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, sFr0, haddrS0, hsz, sEnv1]))
            have hs1_1 : sEnv1[1]? = some iVal := by simp only [sEnv1, sEnv, Lir.env_insert_get]; rfl
            let e2 := e1.insert (baseTmp + 2) vSz
            have hag2 := hag1.insert_ge (t := baseTmp + 2) (by dsimp only [Lir.VReg] at *; omega) vSz
            have hiBr0 := sem_br_false_fwd (fr := { fr₂ with pos := fr₂.pos + 3, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e1 ctx arr vArr 8 harrE1, hsz, e2]))
            have ht0E2 : e2[baseTmp]? = some iVal := by
              simp only [e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E1
            by_cases huge : Lir.Cond.holds .uge .w64 iVal vSz = true
            · have hultF : Lir.Cond.holds .ult .w64 iVal vSz = false := cond_ult_of_uge_true huge
              have hS0b := sem_br_false_fwd (fr := { sFr0 with pos := 1, env := sEnv1 }) (rest := wFr2 :: caller₁' :: rest₁)
                (mem := mem) (ctx := ctx) (hr.opsSet .boxed) (opsSet_b0 _ .boxed) (by simp) rfl
                (by simp [Lir.Arg.eval, hs1_1]; try rfl) (by simp [Lir.Arg.eval, sEnv1]; try rfl)
                hultF (by simp [Lir.evalArgs]; try rfl) (opsSet_b5 _ .boxed) (by simp [Lir.bindParams]; try rfl) (by simp [sFr0])
              have hSTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { sFr0 with label := 5, pos := 0, env := sEnv1 }) (rest := wFr2 :: caller₁' :: rest₁)
                (hr.opsSet .boxed) (opsSet_b5 _ .boxed) rfl rfl
              have hi1b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E2]; try rfl) (by simp [Lir.Arg.eval, e2]; try rfl)
                huge (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
              have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 6, pos := 0, env := e2 }) (rest := rest₂) hF' hbTrap rfl rfl
              exact .sameTrap (c₁ := 2) (by omega)
                (.charge hs₁ (.free hw0 (.free hw2a (.free hw2r (.charge hw2c (.free hS0a (.free hS0b (.final (by rw [Lir.semStep, hSTrap]; exact .trap)))))))))
                (.free hs₂a (.free hs₂r (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.final (by rw [Lir.semStep, hiTrap]; exact .trap))))))))
            · have hugeF : Lir.Cond.holds .uge .w64 iVal vSz = false := by simpa using huge
              have hult : Lir.Cond.holds .ult .w64 iVal vSz = true := cond_ult_of_uge_false hugeF
              have hS0b := sem_br_true_fwd (fr := { sFr0 with pos := 1, env := sEnv1 }) (rest := wFr2 :: caller₁' :: rest₁)
                (mem := mem) (ctx := ctx) (hr.opsSet .boxed) (opsSet_b0 _ .boxed) (by simp) rfl
                (by simp [Lir.Arg.eval, hs1_1]; try rfl) (by simp [Lir.Arg.eval, sEnv1]; try rfl)
                hult (by simp [Lir.evalArgs]; try rfl) (opsSet_b1 _ .boxed) (by simp [Lir.bindParams]; try rfl) (by simp [sFr0])
              have haddrS1 := addr_cell_arr sEnv1 ctx 0 vArr 4 (by simp only [sEnv1, sEnv, Lir.env_insert_get]; rfl)
              cases hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) with
              | none =>
                have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                  step_stmt_none (hr.opsSet .boxed) (opsSet_b1 _ .boxed) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrS1, hrc])
                exact .rawStuckWithin (c₁ := 2) (by omega)
                  (.charge hs₁ (.free hw0 (.free hw2a (.free hw2r (.charge hw2c (.free hS0a (.free hS0b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))))
              | some vRc =>
                let e3 := e2.insert (baseTmp + 3) vRc
                have hag3 := hag2.insert_ge (t := baseTmp + 3) (by dsimp only [Lir.VReg] at *; omega) vRc
                have harrE2 : e2[arr]? = some vArr := by rw [← hag2 arr harrLt]; exact harr₁
                have harrE3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                have ht0E3 : e3[baseTmp]? = some iVal := by simp only [e3]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E2
                have htValE3 : e3[baseTmp + 1]? = some vVal := by
                  simp only [e3, e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega),
                    Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e1]
                have hi1b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                  hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E2]; try rfl) (by simp [Lir.Arg.eval, e2]; try rfl)
                  hugeF (by simp [Lir.evalArgs]; try rfl) hb2 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                have hi2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e2 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e3 } :: rest₂ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF' hb2 (by simp) rfl rfl
                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e2 ctx arr vArr 4 harrE2, hrc, e3]))
                by_cases hne0 : Lir.Cond.holds .ne .w32 vRc 0 = true
                · -- Shared/static: both enter `Ops.set .boxed`, synced via `consArrSetBoxedSlow`!
                  have hi2b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 1, env := e3 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                    hF' hb2 (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                    hne0 (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                  have hOpsSet2 := inlineCoreProgram_opsSet l raw hr .boxed
                  have hiSlow : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 5, pos := 0, env := e3 } :: rest₂ } =
                      .next { mem, ctx, stack := sFr0 :: { fr₂ with label := fr₂.label + 5, pos := 1, env := e3, dsts := [baseTmp + 5, baseTmp + 6] } :: rest₂ } true :=
                    Lir.semStep_next.mpr (Lir.step_call (fr := { fr₂ with label := fr₂.label + 5, pos := 0, env := e3 })
                      hF' hbSlow (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, harrE3, ht0E3, htValE3]; try rfl)
                      (by dsimp only [inl]; simp [Lir.enter, hOpsSet2, Ops.set, Lir.bindParams, sFr0, sEnv]))
                  exact .sync hs₁ (.free hw0 (.free hw2a (.free hw2r (.charge hw2c (.refl _)))))
                    hs₂a (.free hs₂r (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.free hi2a (.free hi2b (.charge hiSlow (.refl _))))))))) (by simp)
                    ⟨rfl, rfl, .cons (.runtime (sourceCount_le_opsSetId l .boxed))
                      (.consArrSetBoxedSlow ⟨rfl, rfl, rfl, rfl⟩ hlt hfn hF rfl rfl
                        (by dsimp only [Lir.VReg] at *; omega) (by dsimp only [Lir.VReg] at *; omega) (by dsimp only [Lir.VReg]; omega)
                        ⟨rfl, rfl⟩ (by dsimp only [Lir.Label]; omega) hbSlow rfl rfl rfl ⟨jb, hjbGet, hjbParams⟩ hcpNext hag3 hrest),
                      fun _ _ h => by cases h; rfl⟩
                · -- Unique (`vRc == 0`): in-place store!
                  have hne0F : Lir.Cond.holds .ne .w32 vRc 0 = false := by simpa using hne0
                  have heq0 : Lir.Cond.holds .eq .w32 vRc 0 = true := cond_eq_of_ne_false hne0F
                  let sEnv2 := sEnv1.insert 4 vRc
                  have hS1a : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: wFr2 :: caller₁' :: rest₁ } =
                      .next { mem, ctx, stack := { sFr0 with label := 1, pos := 1, env := sEnv2 } :: wFr2 :: caller₁' :: rest₁ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt (hr.opsSet .boxed) (opsSet_b1 _ .boxed) (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrS1, hrc, sEnv2]))
                  have hS1b := sem_br_true_fwd (fr := { sFr0 with label := 1, pos := 1, env := sEnv2 }) (rest := wFr2 :: caller₁' :: rest₁)
                    (mem := mem) (ctx := ctx) (hr.opsSet .boxed) (opsSet_b1 _ .boxed) (by simp) rfl
                    (by simp [Lir.Arg.eval, sEnv2]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                    heq0 (by simp [Lir.evalArgs]; try rfl) (opsSet_b2 _ .boxed) (by simp [Lir.bindParams]; try rfl) (by simp)
                  have haddrElS := opsElemAtK_eval .boxed sEnv2 ctx 0 1 vArr iVal
                    (by simp only [sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl) (by simp only [sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                  cases hold : Lir.loadWord mem .w64 .zero (vArr + iVal * ElemKind.boxed.scale.word + 24) with
                  | none =>
                    have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 2, pos := 0, env := sEnv2 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                      step_stmt_none (hr.opsSet .boxed) (opsSet_b2 _ .boxed) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElS, hold])
                    exact .rawStuckWithin (c₁ := 2) (by omega)
                      (.charge hs₁ (.free hw0 (.free hw2a (.free hw2r (.charge hw2c (.free hS0a (.free hS0b (.free hS1a (.free hS1b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))))))
                  | some vOld =>
                    let sEnv3 := sEnv2.insert 5 vOld
                    have hS2a : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 2, pos := 0, env := sEnv2 } :: wFr2 :: caller₁' :: rest₁ } =
                        .next { mem, ctx, stack := { sFr0 with label := 2, pos := 1, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } false :=
                      Lir.semStep_next.mpr (Lir.step_stmt (hr.opsSet .boxed) (opsSet_b2 _ .boxed) (by simp) rfl rfl
                        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElS, hold, sEnv3]))
                    have haddrElS3 := opsElemAtK_eval .boxed sEnv3 ctx 0 1 vArr iVal
                      (by simp only [sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                      (by simp only [sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                    have hs3_2 : sEnv3[2]? = some vVal := by simp only [sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl
                    cases hwr : mem.write? .w64 (vArr + iVal * ElemKind.boxed.scale.word + 24) vVal with
                    | error _ =>
                      have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 2, pos := 1, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                        step_stmt_none (hr.opsSet .boxed) (opsSet_b2 _ .boxed) (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrElS3, Lir.Arg.eval, hs3_2, hwr])
                      exact .rawStuckWithin (c₁ := 2) (by omega)
                        (.charge hs₁ (.free hw0 (.free hw2a (.free hw2r (.charge hw2c (.free hS0a (.free hS0b (.free hS1a (.free hS1b (.free hS2a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))))
                    | ok mem' =>
                      have hS2b : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 2, pos := 1, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := { sFr0 with label := 2, pos := 2, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } false :=
                        Lir.semStep_next.mpr (Lir.step_stmt (hr.opsSet .boxed) (opsSet_b2 _ .boxed) (by simp) rfl rfl
                          (by simp [Lir.Stmt.exec, haddrElS3, Lir.Arg.eval, hs3_2, hwr]))
                      let wEnv3 := (wEnv2.insert 4 vArr).insert 5 vOld
                      have hS2r : Lir.semStep raw { mem := mem', ctx, stack := { sFr0 with label := 2, pos := 2, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := { wFr2 with env := wEnv3, dsts := [] } :: caller₁' :: rest₁ } false :=
                        Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vArr, vOld]) (hr.opsSet .boxed) (opsSet_b2 _ .boxed) (by simp) rfl
                          (by simp only [Ops.results, ElemKind.isBoxed, ↓reduceIte, Lir.evalArgs, Lir.Arg.eval, sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                          (by simp [wFr2, Lir.bindParams, wEnv3]))
                      let dFr : Lir.Frame := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 vOld }
                      let wFr3 : Lir.Frame := { fn := arrOpWrapperId l 4, label := 2, pos := 4, env := wEnv3, dsts := [] }
                      have hw2dec : Lir.semStep raw { mem := mem', ctx, stack := { wFr2 with env := wEnv3, dsts := [] } :: caller₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := dFr :: wFr3 :: caller₁' :: rest₁ } true :=
                        Lir.semStep_next.mpr (Lir.step_call (fr := { wFr2 with env := wEnv3, dsts := [] })
                          (rs := []) (g := l.decProc) (as := [.v 5]) (vs := [vOld]) (callee := dFr)
                          hwsB (wrapSet_b2 l) (by simp [wFr2]) (by simp [wFr2])
                          (by simp [Lir.evalArgs, Lir.Arg.eval, wEnv3]; try rfl)
                          (by simp [Lir.enter, hr.decProc, Rt.Rc.Gen.decArr, Lir.bindParams, dFr]))
                      have hrawToDec : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } 2
                          { mem := mem', ctx, stack := dFr :: wFr3 :: caller₁' :: rest₁ } :=
                        .free hw0 (.free hw2a (.free hw2r (.charge hw2c (.free hS0a (.free hS0b (.free hS1a (.free hS1b (.free hS2a (.free hS2b (.free hS2r (.charge hw2dec (.refl _))))))))))))
                      let e4 := e3.insert (baseTmp + 4) vOld
                      have hag4 := hag3.insert_ge (t := baseTmp + 4) (by dsimp only [Lir.VReg] at *; omega) vOld
                      have harrE4 : e4[arr]? = some vArr := by rw [← hag4 arr harrLt]; exact harr₁
                      have ht0E4 : e4[baseTmp]? = some iVal := by simp only [e4]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E3
                      have htValE4 : e4[baseTmp + 1]? = some vVal := by simp only [e4]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact htValE3
                      have hi2b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 1, env := e3 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                        hF' hb2 (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                        hne0F (by simp [Lir.evalArgs]; try rfl) hbStore (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                      have haddrElI3 := elemAddrK_eval .boxed e3 ctx arr baseTmp vArr iVal harrE3 ht0E3
                      have haddrElI4 := elemAddrK_eval .boxed e4 ctx arr baseTmp vArr iVal harrE4 ht0E4
                      have hi3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e3 } :: rest₂ } =
                          .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e4 } :: rest₂ } false :=
                        Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl (by simp [elemAddr, Lir.Stmt.exec, Lir.Rhs.eval, haddrElI3, hold, e4]))
                      have hi3b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e4 } :: rest₂ } =
                          .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 2, env := e4 } :: rest₂ } false :=
                        Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl (by simp [elemAddr, Lir.Stmt.exec, haddrElI4, Lir.Arg.eval, htValE4, hwr]))
                      by_cases hoddOld : Lir.Cond.holds .tnz .w64 vOld 1 = true
                      · have hoddNat : (vOld &&& 1) ≠ 0 := of_decide_eq_true (by rwa [← cond_tnz_one])
                        have hdecStar := decArr_imm_star hr (mem := mem') (ctx := ctx) (caller := wFr3) (rest := caller₁' :: rest₁) hoddNat rfl
                        have hw3r : Lir.semStep raw { mem := mem', ctx, stack := { wFr3 with dsts := [] } :: caller₁' :: rest₁ } =
                            .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false :=
                          Lir.semStep_next.mpr (Lir.step_ret_caller (hr.wrapSet .boxed) (wrapSet_b2 l) (by simp [wFr3]) rfl
                            (by simp only [Lir.evalArgs, Lir.Arg.eval, wFr3, wEnv3, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                            (by simp [caller₁', Lir.bindParams]))
                        have hi3j := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 2, env := e4 }) (mem := mem') (ctx := ctx) (rest := rest₂)
                          (vals := [vArr]) (ρ' := e4.insert dst vArr) hF' hbStore (by simp) rfl
                          (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl) hoddOld
                          (by simp [Lir.evalArgs, Lir.Arg.eval, harrE4]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                        exact .sync hs₁ (hrawToDec.trans (hdecStar.trans (.single hw3r)))
                          hs₂a (.free hs₂r (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.free hi2a (.free hi2b (.free hi3a (.free hi3b (.single hi3j)))))))))) (by simp)
                          ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hag4.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                      · have hoddOldF : Lir.Cond.holds .tnz .w64 vOld 1 = false := by simpa using hoddOld
                        have hi3j := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 2, env := e4 }) (mem := mem') (ctx := ctx) (rest := rest₂)
                          hF' hbStore (by simp) rfl (by simp [Lir.Arg.eval, e4]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                          hoddOldF (by simp [Lir.evalArgs]; try rfl) hbDec (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                        have hDecP2 := inlineCoreProgram_decProc l raw hr
                        have hiDec : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e4 } :: rest₂ } =
                            .next { mem := mem', ctx, stack := dFr :: { fr₂ with label := fr₂.label + 4, pos := 1, env := e4, dsts := [] } :: rest₂ } true :=
                          Lir.semStep_next.mpr (Lir.step_call (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := e4 }) (vs := [vOld])
                            hF' hbDec (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, e4]; try rfl)
                            (by dsimp only [inl]; simp [Lir.enter, hDecP2, Rt.Rc.Gen.decArr, Lir.bindParams, dFr]))
                        have hw3_4 : wEnv3[4]? = some vArr := by simp only [wEnv3, Lir.env_insert_get]; rfl
                        exact .sync hs₁ hrawToDec
                          hs₂a (.free hs₂r (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.free hi2a (.free hi2b (.free hi3a (.free hi3b (.free hi3j (.charge hiDec (.refl _)))))))))))) (by simp)
                          ⟨rfl, rfl, .cons (.runtime (sourceCount_le_decProc l))
                            (.consArrSetDec ⟨_, _, 4, hr.wrapSet .boxed, wrapSet_b2 l, rfl, rfl, rfl, hw3_4⟩
                              hlt hfn hF rfl rfl ⟨rfl, rfl⟩
                              (by dsimp only [Lir.Label]; omega) hbDec rfl harrE4 ⟨jb, hjbGet, hjbParams⟩ hcpNext hag4 hrest),
                            fun _ _ h => by cases h; rfl⟩

set_option maxHeartbeats 600000 in
/-- Static-kind packed `arrSet dst arr idx val (.packed pw)` simulation across all 4 packed widths. -/
private theorem step_arrSet_packed {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {idx val : Lir.Arg} {pw : X86.Width}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (wrapSetId l (.packed pw)) [.v arr, idx, val])
    (hcls : classify l B.body[fr₁.pos] = some (.arrSet dst arr idx val (.packed pw)))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  let k : ElemKind := .packed pw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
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
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_3_none2 harr₁ hidx₁])
    | some vIdx =>
      cases hval₁ : val.eval fr₁.env with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_3_none3 harr₁ hidx₁ hval₁])
      | some vVal =>
        have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
        have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
        obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
          hcp.stmt_split hposLt hcls
        simp only [stepSingle, hcls, siteExtra, ElemKind.isBoxed, Bool.false_eq_true, ↓reduceIte] at hpre hjbGet hjbParams hcpNext
        have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
        have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
        have hb2 := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb2
        have hbStore := hpre 3 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbStore
        have hbSlow := hpre 4 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbSlow
        have hbTrap := hpre 5 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbTrap
        have hpos0Lt : fr₂.pos < (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray.size := by simp [hInPos]
        have hpos1Lt : fr₂.pos + 1 < (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray.size := by simp [hInPos]
        have hget0 : (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray[fr₂.pos] =
            .assign baseTmp (.arg idx) := by
          have : (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray[fr₂.pos]? =
              some (.assign baseTmp (.arg idx)) := by
            rw [← Array.getElem?_toList, List.toList_toArray, List.reverse_cons, List.reverse_cons, List.append_assoc, hInPos,
              List.getElem?_append_right (by simp), List.length_reverse]; simp
          rwa [Array.getElem?_eq_getElem hpos0Lt, Option.some.injEq] at this
        have hget1 : (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray[fr₂.pos + 1] =
            .assign (baseTmp + 1) (.arg val) := by
          have : (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray[fr₂.pos + 1]? =
              some (.assign (baseTmp + 1) (.arg val)) := by
            rw [← Array.getElem?_toList, List.toList_toArray, List.reverse_cons, List.reverse_cons, List.append_assoc, hInPos,
              List.getElem?_append_right (by simp), List.length_reverse]; simp
          rwa [Array.getElem?_eq_getElem hpos1Lt, Option.some.injEq] at this
        have hpos0End : fr₂.pos + 2 = (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray.size := by simp [hInPos]
        let e0 := fr₂.env.insert baseTmp vIdx
        let e1 := e0.insert (baseTmp + 1) vVal
        have hag0 := hagree.insert_ge hTmpGe vIdx
        have hag1 := hag0.insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) vVal
        have hvalE0 : val.eval e0 = some vVal := (hag0.arg_eval hvalLt).symm.trans hval₁
        have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
        have ht0E1 : e1[baseTmp]? = some vIdx := by simp only [e1]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
        have hs₂a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos0Lt hget0 rfl (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hidx₂]; rfl))
        have hs₂b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e1 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos1Lt hget1 rfl (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hvalE0]; rfl))
        let wEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 vIdx).insert 2 vVal
        let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
        let wFr0 : Lir.Frame := { fn := wrapSetId l k, label := 0, pos := 0, env := wEnv }
        have hwsP : raw.funcs[wrapSetId l (.packed pw)]? = some (wrapSetFunc l (.packed pw)) := hr.wrapSet (.packed pw)
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
            .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
          Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (evalArgs_3 harr₁ hidx₁ hval₁)
            (by simp [Lir.enter, hwsP, wrapSetFunc_params l (.packed pw), Lir.bindParams, wFr0, wEnv, k]))
        have hw0_0 : wEnv[0]? = some vArr := by simp only [wEnv, Lir.env_insert_get]; rfl
        by_cases hodd : Lir.Cond.holds .tnz .w64 vArr 1 = true
        · have hw0 := sem_br_true_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
            (hr.wrapSet k) (wrapSetRaw_b0 l pw) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) hodd (by simp [Lir.evalArgs]; try rfl)
            (wrapSetRaw_b1 l pw) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
          have hwTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { wFr0 with label := 1, pos := 0 }) (rest := caller₁' :: rest₁) (hr.wrapSet k) (wrapSetRaw_b1 l pw) rfl rfl
          have hiBr := sem_br_true_fwd (fr := { fr₂ with pos := fr₂.pos + 2, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
            hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            hodd (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
          have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 5, pos := 0, env := e1 }) (rest := rest₂) hF' hbTrap rfl rfl
          exact .sameTrap (c₁ := 1) (by omega)
            (.charge hs₁ (.free hw0 (.final (by rw [Lir.semStep, hwTrap]; exact .trap))))
            (.free hs₂a (.free hs₂b (.free hiBr (.final (by rw [Lir.semStep, hiTrap]; exact .trap)))))
        · have hoddF : Lir.Cond.holds .tnz .w64 vArr 1 = false := by simpa using hodd
          have hw0 := sem_br_false_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
            (hr.wrapSet k) (wrapSetRaw_b0 l pw) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) hoddF (by simp [Lir.evalArgs]; try rfl)
            (wrapSetRaw_b2 l pw) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
          let sEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 vIdx).insert 2 vVal
          let sFr0 : Lir.Frame := { fn := opsSetId l k, label := 0, pos := 0, env := sEnv }
          let wFr2 : Lir.Frame := { fn := wrapSetId l k, label := 2, pos := 1, env := wEnv, dsts := [3] }
          have hopsP : raw.funcs[opsSetId l (.packed pw)]? = some (Ops.set (opsFnsFor l (.packed pw)) (.packed pw)) := hr.opsSet (.packed pw)
          have hw2c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } true :=
            Lir.semStep_next.mpr (Lir.step_call (vs := [vArr, vIdx, vVal]) (hr.wrapSet k) (wrapSetRaw_b2 l pw) (by simp) rfl
              (by simp only [wFr0, Lir.evalArgs, Lir.Arg.eval, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
              (by simp [Lir.enter, hopsP, Ops.set, Lir.bindParams, sFr0, sEnv, k]))
          have haddrS0 := addr_cell_arr sEnv ctx 0 vArr 8 (by simp only [sEnv, Lir.env_insert_get]; rfl)
          cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
          | none =>
            have hstk : Lir.step raw { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
              step_stmt_none (hr.opsSet k) (opsSet_b0 _ k) (by simp [sFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, sFr0, haddrS0, hsz])
            exact .rawStuckWithin (c₁ := 2) (by omega)
              (.charge hs₁ (.free hw0 (.charge hw2c (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
          | some vSz =>
            let sEnv1 := sEnv.insert 3 vSz
            have hS0a : Lir.semStep raw { mem, ctx, stack := sFr0 :: wFr2 :: caller₁' :: rest₁ } =
                .next { mem, ctx, stack := { sFr0 with pos := 1, env := sEnv1 } :: wFr2 :: caller₁' :: rest₁ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt (hr.opsSet k) (opsSet_b0 _ k) (by simp [sFr0]) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, sFr0, haddrS0, hsz, sEnv1]))
            have hs1_1 : sEnv1[1]? = some vIdx := by simp only [sEnv1, sEnv, Lir.env_insert_get]; rfl
            let e2 := e1.insert (baseTmp + 2) vSz
            have hag2 := hag1.insert_ge (t := baseTmp + 2) (by dsimp only [Lir.VReg] at *; omega) vSz
            have hiBr0 := sem_br_false_fwd (fr := { fr₂ with pos := fr₂.pos + 2, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e1 ctx arr vArr 8 harrE1, hsz, e2]))
            have ht0E2 : e2[baseTmp]? = some vIdx := by
              simp only [e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E1
            by_cases huge : Lir.Cond.holds .uge .w64 vIdx vSz = true
            · have hultF : Lir.Cond.holds .ult .w64 vIdx vSz = false := cond_ult_of_uge_true huge
              have hS0b := sem_br_false_fwd (fr := { sFr0 with pos := 1, env := sEnv1 }) (rest := wFr2 :: caller₁' :: rest₁)
                (mem := mem) (ctx := ctx) (hr.opsSet k) (opsSet_b0 _ k) (by simp) rfl
                (by simp [Lir.Arg.eval, hs1_1]; try rfl) (by simp [Lir.Arg.eval, sEnv1]; try rfl)
                hultF (by simp [Lir.evalArgs]; try rfl) (opsSet_b5 _ k) (by simp [Lir.bindParams]; try rfl) (by simp [sFr0])
              have hSTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { sFr0 with label := 5, pos := 0, env := sEnv1 }) (rest := wFr2 :: caller₁' :: rest₁)
                (hr.opsSet k) (opsSet_b5 _ k) rfl rfl
              have hi1b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E2]; try rfl) (by simp [Lir.Arg.eval, e2]; try rfl)
                huge (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
              have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 5, pos := 0, env := e2 }) (rest := rest₂) hF' hbTrap rfl rfl
              exact .sameTrap (c₁ := 2) (by omega)
                (.charge hs₁ (.free hw0 (.charge hw2c (.free hS0a (.free hS0b (.final (by rw [Lir.semStep, hSTrap]; exact .trap)))))))
                (.free hs₂a (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.final (by rw [Lir.semStep, hiTrap]; exact .trap)))))))
            · have hugeF : Lir.Cond.holds .uge .w64 vIdx vSz = false := by simpa using huge
              have hult : Lir.Cond.holds .ult .w64 vIdx vSz = true := cond_ult_of_uge_false hugeF
              have hS0b := sem_br_true_fwd (fr := { sFr0 with pos := 1, env := sEnv1 }) (rest := wFr2 :: caller₁' :: rest₁)
                (mem := mem) (ctx := ctx) (hr.opsSet k) (opsSet_b0 _ k) (by simp) rfl
                (by simp [Lir.Arg.eval, hs1_1]; try rfl) (by simp [Lir.Arg.eval, sEnv1]; try rfl)
                hult (by simp [Lir.evalArgs]; try rfl) (opsSet_b1 _ k) (by simp [Lir.bindParams]; try rfl) (by simp [sFr0])
              have haddrS1 := addr_cell_arr sEnv1 ctx 0 vArr 4 (by simp only [sEnv1, sEnv, Lir.env_insert_get]; rfl)
              cases hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) with
              | none =>
                have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                  step_stmt_none (hr.opsSet k) (opsSet_b1 _ k) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrS1, hrc])
                exact .rawStuckWithin (c₁ := 2) (by omega)
                  (.charge hs₁ (.free hw0 (.charge hw2c (.free hS0a (.free hS0b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))
              | some vRc =>
                let e3 := e2.insert (baseTmp + 3) vRc
                have hag3 := hag2.insert_ge (t := baseTmp + 3) (by dsimp only [Lir.VReg] at *; omega) vRc
                have harrE2 : e2[arr]? = some vArr := by rw [← hag2 arr harrLt]; exact harr₁
                have harrE3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                have ht0E3 : e3[baseTmp]? = some vIdx := by simp only [e3]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E2
                have htValE3 : e3[baseTmp + 1]? = some vVal := by
                  simp only [e3, e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega),
                    Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e1]
                have hi1b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                  hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E2]; try rfl) (by simp [Lir.Arg.eval, e2]; try rfl)
                  hugeF (by simp [Lir.evalArgs]; try rfl) hb2 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                have hi2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e2 } :: rest₂ } =
                    .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e3 } :: rest₂ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF' hb2 (by simp) rfl rfl
                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e2 ctx arr vArr 4 harrE2, hrc, e3]))
                by_cases hne0 : Lir.Cond.holds .ne .w32 vRc 0 = true
                · -- Shared/static: both enter `Ops.set (.packed pw)`, synced via `consArrSetPackedSlow`!
                  have hi2b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 1, env := e3 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                    hF' hb2 (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                    hne0 (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                  have hOpsSet2 : inl.funcs[opsSetId l (.packed pw)]? = some (Ops.set (opsFnsFor l (.packed pw)) (.packed pw)) :=
                    inlineCoreProgram_opsSet l raw hr (.packed pw)
                  have hiSlow : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 } :: rest₂ } =
                      .next { mem, ctx, stack := sFr0 :: { fr₂ with label := fr₂.label + 4, pos := 1, env := e3, dsts := [baseTmp + 4] } :: rest₂ } true :=
                    Lir.semStep_next.mpr (Lir.step_call (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := e3 })
                      hF' hbSlow (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, harrE3, ht0E3, htValE3]; try rfl)
                      (by simp [Lir.enter, hOpsSet2, Ops.set, Lir.bindParams, sFr0, sEnv, k]))
                  exact .sync hs₁ (.free hw0 (.charge hw2c (.refl _)))
                    hs₂a (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.free hi2a (.free hi2b (.charge hiSlow (.refl _)))))))) (by simp)
                    ⟨rfl, rfl, .cons (.runtime (sourceCount_le_opsSetId l k))
                      (.consArrSetPackedSlow (pw := pw) ⟨rfl, rfl, rfl, rfl⟩ hlt hfn hF rfl rfl
                        (by dsimp only [Lir.VReg] at *; omega) ⟨rfl, rfl⟩ (by dsimp only [Lir.Label]; omega)
                        hbSlow rfl rfl ⟨jb, hjbGet, hjbParams⟩ hcpNext hag3 hrest),
                      fun _ _ h => by cases h; rfl⟩
                · -- Unique (`vRc == 0`): in-place `store k.width`!
                  have hne0F : Lir.Cond.holds .ne .w32 vRc 0 = false := by simpa using hne0
                  have heq0 : Lir.Cond.holds .eq .w32 vRc 0 = true := cond_eq_of_ne_false hne0F
                  let sEnv2 := sEnv1.insert 4 vRc
                  have hS1a : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 1, pos := 0, env := sEnv1 } :: wFr2 :: caller₁' :: rest₁ } =
                      .next { mem, ctx, stack := { sFr0 with label := 1, pos := 1, env := sEnv2 } :: wFr2 :: caller₁' :: rest₁ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt (hr.opsSet k) (opsSet_b1 _ k) (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrS1, hrc, sEnv2]))
                  have hS1b := sem_br_true_fwd (fr := { sFr0 with label := 1, pos := 1, env := sEnv2 }) (rest := wFr2 :: caller₁' :: rest₁)
                    (mem := mem) (ctx := ctx) (hr.opsSet k) (opsSet_b1 _ k) (by simp) rfl
                    (by simp [Lir.Arg.eval, sEnv2]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                    heq0 (by simp [Lir.evalArgs]; try rfl) (opsSet_b2 _ k) (by simp [Lir.bindParams]; try rfl) (by simp)
                  have haddrElS := opsElemAtK_eval k sEnv2 ctx 0 1 vArr vIdx
                    (by simp only [sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl) (by simp only [sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                  cases hold : Lir.loadWord mem k.width .zero (vArr + vIdx * k.scale.word + 24) with
                  | none =>
                    have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 2, pos := 0, env := sEnv2 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                      step_stmt_none (hr.opsSet k) (opsSet_b2 _ k) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElS, hold])
                    exact .rawStuckWithin (c₁ := 2) (by omega)
                      (.charge hs₁ (.free hw0 (.charge hw2c (.free hS0a (.free hS0b (.free hS1a (.free hS1b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))))
                  | some vOld =>
                    let sEnv3 := sEnv2.insert 5 vOld
                    have hS2a : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 2, pos := 0, env := sEnv2 } :: wFr2 :: caller₁' :: rest₁ } =
                        .next { mem, ctx, stack := { sFr0 with label := 2, pos := 1, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } false :=
                      Lir.semStep_next.mpr (Lir.step_stmt (hr.opsSet k) (opsSet_b2 _ k) (by simp) rfl rfl
                        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElS, hold, sEnv3]))
                    have haddrElS3 := opsElemAtK_eval k sEnv3 ctx 0 1 vArr vIdx
                      (by simp only [sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                      (by simp only [sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl)
                    have hs3_2 : sEnv3[2]? = some vVal := by simp only [sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get]; rfl
                    cases hwr : mem.write? k.width (vArr + vIdx * k.scale.word + 24) vVal with
                    | error _ =>
                      have hstk : Lir.step raw { mem, ctx, stack := { sFr0 with label := 2, pos := 1, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                        step_stmt_none (hr.opsSet k) (opsSet_b2 _ k) (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrElS3, Lir.Arg.eval, hs3_2, hwr])
                      exact .rawStuckWithin (c₁ := 2) (by omega)
                        (.charge hs₁ (.free hw0 (.charge hw2c (.free hS0a (.free hS0b (.free hS1a (.free hS1b (.free hS2a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))
                    | ok mem' =>
                      have hS2b : Lir.semStep raw { mem, ctx, stack := { sFr0 with label := 2, pos := 1, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := { sFr0 with label := 2, pos := 2, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } false :=
                        Lir.semStep_next.mpr (Lir.step_stmt (hr.opsSet k) (opsSet_b2 _ k) (by simp) rfl rfl
                          (by simp [Lir.Stmt.exec, haddrElS3, Lir.Arg.eval, hs3_2, hwr]))
                      have hS2r : Lir.semStep raw { mem := mem', ctx, stack := { sFr0 with label := 2, pos := 2, env := sEnv3 } :: wFr2 :: caller₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := { wFr2 with env := wEnv.insert 3 vArr, dsts := [] } :: caller₁' :: rest₁ } false :=
                        Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vArr]) (hr.opsSet k) (opsSet_b2 _ k) (by simp) rfl
                          (by simp only [Ops.results, ElemKind.isBoxed, Bool.false_eq_true, ↓reduceIte, Lir.evalArgs, Lir.Arg.eval, sEnv3, sEnv2, sEnv1, sEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil, k]; rfl)
                          (by simp [wFr2, Lir.bindParams]))
                      have hw2r : Lir.semStep raw { mem := mem', ctx, stack := { wFr2 with env := wEnv.insert 3 vArr, dsts := [] } :: caller₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false :=
                        Lir.semStep_next.mpr (Lir.step_ret_caller (hr.wrapSet k) (wrapSetRaw_b2 l pw) (by simp [wFr2]) rfl
                          (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]))
                      have hi2b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 1, env := e3 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                        hF' hb2 (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                        hne0F (by simp [Lir.evalArgs]; try rfl) hbStore (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                      have haddrElI3 := elemAddrK_eval k e3 ctx arr baseTmp vArr vIdx harrE3 ht0E3
                      have hi3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e3 } :: rest₂ } =
                          .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e3 } :: rest₂ } false :=
                        Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl (by
                          have hwr' : mem.write? pw (vArr + vIdx * (ElemKind.packed pw).scale.word + 24) vVal = .ok mem' := hwr
                          simp [Lir.Stmt.exec, haddrElI3, Lir.Arg.eval, htValE3, k, hwr']))
                      have hi3j := sem_jump_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 1, env := e3 }) (mem := mem') (ctx := ctx) (rest := rest₂)
                        (vals := [vArr]) (ρ' := e3.insert dst vArr) hF' hbStore (by simp) rfl
                        (by simp [Lir.evalArgs, Lir.Arg.eval, harrE3]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                      exact .sync hs₁ (.free hw0 (.charge hw2c (.free hS0a (.free hS0b (.free hS1a (.free hS1b (.free hS2a (.free hS2b (.free hS2r (.single hw2r))))))))))
                        hs₂a (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.free hi2a (.free hi2b (.free hi3a (.single hi3j)))))))) (by simp)
                        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hag3.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

/-- Uniform static-kind `arrPush dst arr val k` simulation across ALL 5 `ElemKind`s! -/
private theorem step_arrPush_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {val : Lir.Arg} {k : ElemKind}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (wrapPushId l k) [.v arr, val])
    (hcls : classify l B.body[fr₁.pos] = some (.arrPush dst arr val k))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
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
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_2_none harr₁ hval₁])
    | some vVal =>
      have hval₂ : val.eval fr₂.env = some vVal := (hagree.arg_eval hvalLt).symm.trans hval₁
      obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
        hcp.stmt_split hposLt hcls
      simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
      have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
      have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
      have hb2 := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb2
      have hbStore := hpre 3 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbStore
      have hbSlow := hpre 4 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbSlow
      have hpos0Lt : fr₂.pos < (Lir.Stmt.assign baseTmp (.arg val) :: acc).reverse.toArray.size := by simp [hInPos]
      have hget0 : (Lir.Stmt.assign baseTmp (.arg val) :: acc).reverse.toArray[fr₂.pos] = .assign baseTmp (.arg val) := by
        have : (Lir.Stmt.assign baseTmp (.arg val) :: acc).reverse.toArray[fr₂.pos]? = some (.assign baseTmp (.arg val)) := by
          rw [← Array.getElem?_toList, List.toList_toArray, List.reverse_cons, hInPos,
            List.getElem?_append_right (by simp), List.length_reverse]; simp
        rwa [Array.getElem?_eq_getElem hpos0Lt, Option.some.injEq] at this
      have hpos0End : fr₂.pos + 1 = (Lir.Stmt.assign baseTmp (.arg val) :: acc).reverse.toArray.size := by simp [hInPos]
      let e0 := fr₂.env.insert baseTmp vVal
      have hag0 := hagree.insert_ge hTmpGe vVal
      have harrE0 : e0[arr]? = some vArr := by rw [← hag0 arr harrLt]; exact harr₁
      have hs₂a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } false :=
        Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos0Lt hget0 rfl (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hval₂]; rfl))
      let wEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vVal
      let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
      let wFr0 : Lir.Frame := { fn := wrapPushId l k, label := 0, pos := 0, env := wEnv }
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
          .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
        Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (evalArgs_2 harr₁ hval₁)
          (by simp [Lir.enter, hr.wrapPush k, wrapPushFunc_params l k, Lir.bindParams, wFr0, wEnv]))
      have hSlowSync : ∀ (envS : Lir.Env), AgreeBelow (freshBase F) fr₁.env envS →
          envS[baseTmp]? = some vVal →
          Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } 0
            { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := envS } :: rest₂ } →
          MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
        intro envS hagS htValS htoSlow
        have harrS : envS[arr]? = some vArr := by rw [← hagS arr harrLt]; exact harr₁
        have hWP2 := inlineCoreProgram_wrapPush l raw hr k
        have hCallSlow : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 4, pos := 0, env := envS } :: rest₂ } =
            .next { mem, ctx, stack := wFr0 :: { fr₂ with label := fr₂.label + 4, pos := 1, env := envS, dsts := [baseTmp + 5] } :: rest₂ } true :=
          Lir.semStep_next.mpr (Lir.step_call (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := envS })
            hF' hbSlow (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, harrS, htValS]; try rfl)
            (by dsimp only [inl]; simp [Lir.enter, hWP2, wrapPushFunc_params l k, Lir.bindParams, wFr0, wEnv]))
        exact .sync hs₁ (.refl _) hs₂a (htoSlow.trans (.charge hCallSlow (.refl _))) (by simp)
          ⟨rfl, rfl, .cons (.runtime (sourceCount_le_wrapPushId l k))
            (.consColdRedirect hlt hfn hF rfl rfl (by dsimp only [Lir.VReg] at *; omega) ⟨rfl, rfl⟩
              (by dsimp only [Lir.Label]; omega) hbSlow rfl rfl ⟨jb, hjbGet, hjbParams⟩ hcpNext hagS hrest),
            fun _ _ h => by cases h; rfl⟩
      by_cases hodd : Lir.Cond.holds .tnz .w64 vArr 1 = true
      · exact hSlowSync e0 hag0 (by simp [e0]) (.single (sem_br_true_fwd (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 })
          (mem := mem) (ctx := ctx) (rest := rest₂) hF' hb0 hpos0End rfl
          (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
          hodd (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)))
      · have hoddF : Lir.Cond.holds .tnz .w64 vArr 1 = false := by simpa using hodd
        have hw0 := sem_br_false_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
          (hr.wrapPush k) (wrapPushFunc_b0 l k) rfl rfl (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; rfl)
          (by simp [Lir.Arg.eval]; try rfl) hoddF (by simp [Lir.evalArgs]; try rfl)
          (wrapPushFunc_b2 l k) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
        let pEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vVal
        let pFr0 : Lir.Frame := { fn := opsPushId l k, label := 0, pos := 0, env := pEnv }
        let wFr2 : Lir.Frame := { fn := wrapPushId l k, label := 2, pos := 1, env := wEnv, dsts := [3] }
        have hw2c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := pFr0 :: wFr2 :: caller₁' :: rest₁ } true :=
          Lir.semStep_next.mpr (Lir.step_call (vs := [vArr, vVal]) (hr.wrapPush k) (wrapPushFunc_b2 l k) (by simp) rfl
            (by simp only [wFr0, Lir.evalArgs, Lir.Arg.eval, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
            (by simp [Lir.enter, hr.opsPush k, Ops.push, Lir.bindParams, pFr0, pEnv]))
        have haddrP8 := addr_cell_arr pEnv ctx 0 vArr 8 (by simp only [pEnv, Lir.env_insert_get]; rfl)
        cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
        | none =>
          have hstk : Lir.step raw { mem, ctx, stack := pFr0 :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
            step_stmt_none (hr.opsPush k) (opsPush_b0 _ k) (by simp [pFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddrP8, hsz])
          exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hs₁ (.free hw0 (.charge hw2c (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
        | some vSz =>
          let pEnv1 := pEnv.insert 2 vSz
          have hP0a : Lir.semStep raw { mem, ctx, stack := pFr0 :: wFr2 :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: wFr2 :: caller₁' :: rest₁ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPush k) (opsPush_b0 _ k) (by simp [pFr0]) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddrP8, hsz, pEnv1]))
          have haddrP16 := addr_cell_arr pEnv1 ctx 0 vArr 16 (by simp only [pEnv1, pEnv, Lir.env_insert_get]; rfl)
          cases hcap : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 16) with
          | none =>
            have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
              step_stmt_none (hr.opsPush k) (opsPush_b0 _ k) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrP16, hcap])
            exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hs₁ (.free hw0 (.charge hw2c (.free hP0a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
          | some vCap =>
            let pEnv2 := pEnv1.insert 3 vCap
            have hP0b : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: wFr2 :: caller₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: wFr2 :: caller₁' :: rest₁ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPush k) (opsPush_b0 _ k) (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrP16, hcap, pEnv2]))
            have haddrP4 := addr_cell_arr pEnv2 ctx 0 vArr 4 (by simp only [pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
            cases hrc : Lir.loadWord mem .w32 .zero (vArr + Lir.dispWord 4) with
            | none =>
              have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                step_stmt_none (hr.opsPush k) (opsPush_b0 _ k) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrP4, hrc])
              exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hs₁ (.free hw0 (.charge hw2c (.free hP0a (.free hP0b (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))
            | some vRc =>
              let e1 := e0.insert (baseTmp + 1) vSz
              let e2 := e1.insert (baseTmp + 2) vCap
              let e3 := e2.insert (baseTmp + 3) vRc
              have hag1 := hag0.insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) vSz
              have hag2 := hag1.insert_ge (t := baseTmp + 2) (by dsimp only [Lir.VReg] at *; omega) vCap
              have hag3 := hag2.insert_ge (t := baseTmp + 3) (by dsimp only [Lir.VReg] at *; omega) vRc
              have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
              have harrE2 : e2[arr]? = some vArr := by rw [← hag2 arr harrLt]; exact harr₁
              have harrE3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
              have htValE3 : e3[baseTmp]? = some vVal := by
                simp only [e3, e2, e1]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega),
                  Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega), Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
              have htSzE3 : e3[baseTmp + 1]? = some vSz := by
                simp only [e3, e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega),
                  Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e1]
              have htCapE3 : e3[baseTmp + 2]? = some vCap := by
                simp only [e3]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e2]
              have hiBr0 := sem_br_false_fwd (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
              have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false :=
                Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e0 ctx arr vArr 8 harrE0, hsz, e1]))
              have hi1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } false :=
                Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e1 ctx arr vArr 16 harrE1, hcap, e2]))
              have hi1c : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } =
                  .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 } :: rest₂ } false :=
                Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e2 ctx arr vArr 4 harrE2, hrc, e3]))
              by_cases hne0 : Lir.Cond.holds .ne .w32 vRc 0 = true
              · have hi1d := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                  hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                  hne0 (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                exact hSlowSync e3 hag3 htValE3 (.free hiBr0 (.free hi1a (.free hi1b (.free hi1c (.single hi1d)))))
              · have hne0F : Lir.Cond.holds .ne .w32 vRc 0 = false := by simpa using hne0
                have heq0 : Lir.Cond.holds .eq .w32 vRc 0 = true := cond_eq_of_ne_false hne0F
                have hi1d := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 3, env := e3 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                  hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                  hne0F (by simp [Lir.evalArgs]; try rfl) hb2 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                by_cases huge : Lir.Cond.holds .uge .w64 vSz vCap = true
                · have hi2b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := e3 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                    hF' hb2 rfl rfl (by simp [Lir.Arg.eval, htSzE3]; try rfl) (by simp [Lir.Arg.eval, htCapE3]; try rfl)
                    huge (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                  exact hSlowSync e3 hag3 htValE3 (.free hiBr0 (.free hi1a (.free hi1b (.free hi1c (.free hi1d (.single hi2b))))))
                · have hugeF : Lir.Cond.holds .uge .w64 vSz vCap = false := by simpa using huge
                  have hult : Lir.Cond.holds .ult .w64 vSz vCap = true := cond_ult_of_uge_false hugeF
                  let pEnv3 := pEnv2.insert 4 vRc
                  have hP0c : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: wFr2 :: caller₁' :: rest₁ } =
                      .next { mem, ctx, stack := { pFr0 with pos := 3, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPush k) (opsPush_b0 _ k) (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrP4, hrc, pEnv3]))
                  have hP0d := sem_br_true_fwd (fr := { pFr0 with pos := 3, env := pEnv3 }) (rest := wFr2 :: caller₁' :: rest₁)
                    (mem := mem) (ctx := ctx) (hr.opsPush k) (opsPush_b0 _ k) (by simp) rfl
                    (by simp [Lir.Arg.eval, pEnv3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                    heq0 (by simp [Lir.evalArgs]; try rfl) (opsPush_b1 _ k) (by simp [Lir.bindParams]; try rfl) (by simp [pFr0])
                  have hP1 := sem_br_true_fwd (fr := { pFr0 with label := 1, pos := 0, env := pEnv3 }) (rest := wFr2 :: caller₁' :: rest₁)
                    (mem := mem) (ctx := ctx) (hr.opsPush k) (opsPush_b1 _ k) rfl rfl
                    (by simp only [Lir.Arg.eval, pEnv3, pEnv2, pEnv1, Lir.env_insert_get]; rfl)
                    (by simp only [Lir.Arg.eval, pEnv3, pEnv2, Lir.env_insert_get]; rfl)
                    hult (by simp [Lir.evalArgs]; try rfl) (opsPush_b2 _ k) (by simp [Lir.bindParams]; try rfl) (by simp)
                  have haddrElP := opsElemAtK_eval k pEnv3 ctx 0 2 vArr vSz
                    (by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
                    (by simp only [pEnv3, pEnv2, pEnv1, Lir.env_insert_get]; rfl)
                  have hp3_1 : pEnv3[1]? = some vVal := by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl
                  cases hwr1 : mem.write? k.width (vArr + vSz * k.scale.word + 24) vVal with
                  | error _ =>
                    have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                      step_stmt_none (hr.opsPush k) (opsPush_b2 _ k) (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrElP, Lir.Arg.eval, hp3_1, hwr1])
                    exact .rawStuckWithin (c₁ := 2) (by omega)
                      (.charge hs₁ (.free hw0 (.charge hw2c (.free hP0a (.free hP0b (.free hP0c (.free hP0d (.free hP1 (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))
                  | ok mem1 =>
                    let newSz : Lir.Word := vSz + 1
                    let pEnv4 := pEnv3.insert 5 newSz
                    have hP2a : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 2, pos := 0, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } =
                        .next { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } false :=
                      Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPush k) (opsPush_b2 _ k) (by simp) rfl rfl
                        (by simp [Lir.Stmt.exec, haddrElP, Lir.Arg.eval, hp3_1, hwr1]))
                    have hp3_2 : pEnv3[2]? = some vSz := by simp only [pEnv3, pEnv2, pEnv1, Lir.env_insert_get]; rfl
                    have hP2b : Lir.semStep raw { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 1, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } =
                        .next { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 2, env := pEnv4 } :: wFr2 :: caller₁' :: rest₁ } false :=
                      Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPush k) (opsPush_b2 _ k) (by simp) rfl rfl
                        (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hp3_2, pEnv4, newSz]))
                    have haddrP4_8 := addr_cell_arr pEnv4 ctx 0 vArr 8 (by simp only [pEnv4, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
                    cases hwr2 : mem1.write? .w64 (vArr + Lir.dispWord 8) newSz with
                    | error _ =>
                      have hstk : Lir.step raw { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 2, env := pEnv4 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                        step_stmt_none (hr.opsPush k) (opsPush_b2 _ k) (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrP4_8, Lir.Arg.eval, pEnv4, hwr2])
                      exact .rawStuckWithin (c₁ := 2) (by omega)
                        (.charge hs₁ (.free hw0 (.charge hw2c (.free hP0a (.free hP0b (.free hP0c (.free hP0d (.free hP1 (.free hP2a (.free hP2b (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))))
                    | ok mem' =>
                      have hP2c : Lir.semStep raw { mem := mem1, ctx, stack := { pFr0 with label := 2, pos := 2, env := pEnv4 } :: wFr2 :: caller₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := { pFr0 with label := 2, pos := 3, env := pEnv4 } :: wFr2 :: caller₁' :: rest₁ } false :=
                        Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPush k) (opsPush_b2 _ k) (by simp) rfl rfl
                          (by simp [Lir.Stmt.exec, haddrP4_8, Lir.Arg.eval, pEnv4, hwr2]))
                      have hP2r : Lir.semStep raw { mem := mem', ctx, stack := { pFr0 with label := 2, pos := 3, env := pEnv4 } :: wFr2 :: caller₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := { wFr2 with env := wEnv.insert 3 vArr, dsts := [] } :: caller₁' :: rest₁ } false :=
                        Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vArr]) (hr.opsPush k) (opsPush_b2 _ k) (by simp) rfl
                          (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv4, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                          (by simp [wFr2, Lir.bindParams]))
                      have hw2r : Lir.semStep raw { mem := mem', ctx, stack := { wFr2 with env := wEnv.insert 3 vArr, dsts := [] } :: caller₁' :: rest₁ } =
                          .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false :=
                        Lir.semStep_next.mpr (Lir.step_ret_caller (hr.wrapPush k) (wrapPushFunc_b2 l k) (by simp [wFr2]) rfl
                          (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]))
                      let e4 := e3.insert (baseTmp + 4) newSz
                      have hag4 := hag3.insert_ge (t := baseTmp + 4) (by dsimp only [Lir.VReg] at *; omega) newSz
                      have harrE4 : e4[arr]? = some vArr := by rw [← hag4 arr harrLt]; exact harr₁
                      have hi2b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := e3 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                        hF' hb2 rfl rfl (by simp [Lir.Arg.eval, htSzE3]; try rfl) (by simp [Lir.Arg.eval, htCapE3]; try rfl)
                        hugeF (by simp [Lir.evalArgs]; try rfl) hbStore (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                      have haddrElI := elemAddrK_eval k e3 ctx arr (baseTmp + 1) vArr vSz harrE3 htSzE3
                      have hi3a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e3 } :: rest₂ } =
                          .next { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e3 } :: rest₂ } false :=
                        Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrElI, Lir.Arg.eval, htValE3, hwr1]))
                      have hi3b : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e3 } :: rest₂ } =
                          .next { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 2, env := e4 } :: rest₂ } false :=
                        Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl
                          (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htSzE3, e4, newSz]))
                      have hi3c : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 2, env := e4 } :: rest₂ } =
                          .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 3, env := e4 } :: rest₂ } false :=
                        Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl
                          (by simp [Lir.Stmt.exec, addr_cell_arr e4 ctx arr vArr 8 harrE4, Lir.Arg.eval, e4, hwr2]))
                      have hi3j := sem_jump_fwd (fr := { fr₂ with label := fr₂.label + 3, pos := 3, env := e4 }) (mem := mem') (ctx := ctx) (rest := rest₂)
                        (vals := [vArr]) (ρ' := e4.insert dst vArr) hF' hbStore (by simp) rfl
                        (by simp [Lir.evalArgs, Lir.Arg.eval, harrE4]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                      exact .sync hs₁ (.free hw0 (.charge hw2c (.free hP0a (.free hP0b (.free hP0c (.free hP0d (.free hP1 (.free hP2a (.free hP2b (.free hP2c (.free hP2r (.single hw2r))))))))))))
                        hs₂a (.free hiBr0 (.free hi1a (.free hi1b (.free hi1c (.free hi1d (.free hi2b (.free hi3a (.free hi3b (.free hi3c (.single hi3j)))))))))) (by simp)
                        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hag4.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

set_option maxHeartbeats 600000 in
/-- Count-free `arrPushUniq dst arr val pw` simulation (lane D, D3): `step_arrPush_site` without the
count load and its test, against `wrapPushUniqFunc` and `Ops.pushUniq`. -/
private theorem step_arrPushUniq_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {val : Lir.Arg} {pw : X86.Width}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (pushUniqWrapId l pw) [.v arr, val])
    (hcls : classify l B.body[fr₁.pos] = some (.arrPushUniq dst arr val pw))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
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
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_2_none harr₁ hval₁])
    | some vVal =>
      have hval₂ : val.eval fr₂.env = some vVal := (hagree.arg_eval hvalLt).symm.trans hval₁
      obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
        hcp.stmt_split hposLt hcls
      simp only [stepSingle, hcls, siteExtra] at hpre hjbGet hjbParams hcpNext
      have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
      have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
      have hbStore := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbStore
      have hbSlow := hpre 3 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbSlow
      have hpos0Lt : fr₂.pos < (Lir.Stmt.assign baseTmp (.arg val) :: acc).reverse.toArray.size := by simp [hInPos]
      have hget0 : (Lir.Stmt.assign baseTmp (.arg val) :: acc).reverse.toArray[fr₂.pos] = .assign baseTmp (.arg val) := by
        have : (Lir.Stmt.assign baseTmp (.arg val) :: acc).reverse.toArray[fr₂.pos]? = some (.assign baseTmp (.arg val)) := by
          rw [← Array.getElem?_toList, List.toList_toArray, List.reverse_cons, hInPos,
            List.getElem?_append_right (by simp), List.length_reverse]; simp
        rwa [Array.getElem?_eq_getElem hpos0Lt, Option.some.injEq] at this
      have hpos0End : fr₂.pos + 1 = (Lir.Stmt.assign baseTmp (.arg val) :: acc).reverse.toArray.size := by simp [hInPos]
      let e0 := fr₂.env.insert baseTmp vVal
      have hag0 := hagree.insert_ge hTmpGe vVal
      have harrE0 : e0[arr]? = some vArr := by rw [← hag0 arr harrLt]; exact harr₁
      have hs₂a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
          .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } false :=
        Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos0Lt hget0 rfl (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hval₂]; rfl))
      let wEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vVal
      let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
      let wFr0 : Lir.Frame := { fn := pushUniqWrapId l pw, label := 0, pos := 0, env := wEnv }
      have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
          .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
        Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (evalArgs_2 harr₁ hval₁)
          (by simp [Lir.enter, hr.wrapPushUniq pw, wrapPushUniqFunc_params l pw, Lir.bindParams, wFr0, wEnv]))
      have hSlowSync : ∀ (envS : Lir.Env), AgreeBelow (freshBase F) fr₁.env envS →
          envS[baseTmp]? = some vVal →
          Sem.Star (Lir.semStep inl) { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } 0
            { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := envS } :: rest₂ } →
          MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
        intro envS hagS htValS htoSlow
        have harrS : envS[arr]? = some vArr := by rw [← hagS arr harrLt]; exact harr₁
        have hWP2 := inlineCoreProgram_wrapPushUniq l raw hr pw
        have hCallSlow : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := envS } :: rest₂ } =
            .next { mem, ctx, stack := wFr0 :: { fr₂ with label := fr₂.label + 3, pos := 1, env := envS, dsts := [baseTmp + 4] } :: rest₂ } true :=
          Lir.semStep_next.mpr (Lir.step_call (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := envS })
            hF' hbSlow (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, harrS, htValS]; try rfl)
            (by dsimp only [inl]; simp [Lir.enter, hWP2, wrapPushUniqFunc_params l pw, Lir.bindParams, wFr0, wEnv]))
        exact .sync hs₁ (.refl _) hs₂a (htoSlow.trans (.charge hCallSlow (.refl _))) (by simp)
          ⟨rfl, rfl, .cons (.runtime (sourceCount_le_pushUniqWrapId l pw))
            (.consColdRedirect hlt hfn hF rfl rfl (by dsimp only [Lir.VReg] at *; omega) ⟨rfl, rfl⟩
              (by dsimp only [Lir.Label]; omega) hbSlow rfl rfl ⟨jb, hjbGet, hjbParams⟩ hcpNext hagS hrest),
            fun _ _ h => by cases h; rfl⟩
      by_cases hodd : Lir.Cond.holds .tnz .w64 vArr 1 = true
      · exact hSlowSync e0 hag0 (by simp [e0]) (.single (sem_br_true_fwd (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 })
          (mem := mem) (ctx := ctx) (rest := rest₂) hF' hb0 hpos0End rfl
          (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
          hodd (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)))
      · have hoddF : Lir.Cond.holds .tnz .w64 vArr 1 = false := by simpa using hodd
        have hw0 := sem_br_false_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
          (hr.wrapPushUniq pw) (wrapPushUniqFunc_b0 l pw) rfl rfl (by simp only [Lir.Arg.eval, wFr0, wEnv, Lir.env_insert_get]; rfl)
          (by simp [Lir.Arg.eval]; try rfl) hoddF (by simp [Lir.evalArgs]; try rfl)
          (wrapPushUniqFunc_b2 l pw) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
        let pEnv : Lir.Env := (({} : Lir.Env).insert 0 vArr).insert 1 vVal
        let pFr0 : Lir.Frame := { fn := opsPushUniqId l pw, label := 0, pos := 0, env := pEnv }
        let wFr2 : Lir.Frame := { fn := pushUniqWrapId l pw, label := 2, pos := 1, env := wEnv, dsts := [3] }
        have hw2c : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0 } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := pFr0 :: wFr2 :: caller₁' :: rest₁ } true :=
          Lir.semStep_next.mpr (Lir.step_call (vs := [vArr, vVal]) (hr.wrapPushUniq pw) (wrapPushUniqFunc_b2 l pw) (by simp) rfl
            (by simp only [wFr0, Lir.evalArgs, Lir.Arg.eval, wEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
            (by simp [Lir.enter, hr.opsPushUniq pw, Ops.pushUniq, Lir.bindParams, pFr0, pEnv]))
        have haddrP8 := addr_cell_arr pEnv ctx 0 vArr 8 (by simp only [pEnv, Lir.env_insert_get]; rfl)
        cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
        | none =>
          have hstk : Lir.step raw { mem, ctx, stack := pFr0 :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
            step_stmt_none (hr.opsPushUniq pw) (opsPushUniq_b0 _ _) (by simp [pFr0]) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddrP8, hsz])
          exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hs₁ (.free hw0 (.charge hw2c (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))
        | some vSz =>
          let pEnv1 := pEnv.insert 2 vSz
          have hP0a : Lir.semStep raw { mem, ctx, stack := pFr0 :: wFr2 :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: wFr2 :: caller₁' :: rest₁ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPushUniq pw) (opsPushUniq_b0 _ _) (by simp [pFr0]) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, pFr0, haddrP8, hsz, pEnv1]))
          have haddrP16 := addr_cell_arr pEnv1 ctx 0 vArr 16 (by simp only [pEnv1, pEnv, Lir.env_insert_get]; rfl)
          cases hcap : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 16) with
          | none =>
            have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
              step_stmt_none (hr.opsPushUniq pw) (opsPushUniq_b0 _ _) (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrP16, hcap])
            exact .rawStuckWithin (c₁ := 2) (by omega) (.charge hs₁ (.free hw0 (.charge hw2c (.free hP0a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
          | some vCap =>
            let pEnv2 := pEnv1.insert 3 vCap
            have hP0b : Lir.semStep raw { mem, ctx, stack := { pFr0 with pos := 1, env := pEnv1 } :: wFr2 :: caller₁' :: rest₁ } =
                .next { mem, ctx, stack := { pFr0 with pos := 2, env := pEnv2 } :: wFr2 :: caller₁' :: rest₁ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPushUniq pw) (opsPushUniq_b0 _ _) (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrP16, hcap, pEnv2]))
            let e1 := e0.insert (baseTmp + 1) vSz
            let e2 := e1.insert (baseTmp + 2) vCap
            have hag1 := hag0.insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) vSz
            have hag2 := hag1.insert_ge (t := baseTmp + 2) (by dsimp only [Lir.VReg] at *; omega) vCap
            have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
            have harrE2 : e2[arr]? = some vArr := by rw [← hag2 arr harrLt]; exact harr₁
            have htValE2 : e2[baseTmp]? = some vVal := by
              simp only [e2, e1]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega),
                Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
            have htSzE2 : e2[baseTmp + 1]? = some vSz := by
              simp only [e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e1]
            have htCapE2 : e2[baseTmp + 2]? = some vCap := by simp [e2]
            have hiBr0 := sem_br_false_fwd (fr := { fr₂ with pos := fr₂.pos + 1, env := e0 }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE0]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e0 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e0 ctx arr vArr 8 harrE0, hsz, e1]))
            have hi1b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e1 ctx arr vArr 16 harrE1, hcap, e2]))
            by_cases huge : Lir.Cond.holds .uge .w64 vSz vCap = true
            · have hi1c := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, htSzE2]; try rfl) (by simp [Lir.Arg.eval, htCapE2]; try rfl)
                huge (by simp [Lir.evalArgs]; try rfl) hbSlow (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
              exact hSlowSync e2 hag2 htValE2 (.free hiBr0 (.free hi1a (.free hi1b (.single hi1c))))
            · have hugeF : Lir.Cond.holds .uge .w64 vSz vCap = false := by simpa using huge
              have hult : Lir.Cond.holds .ult .w64 vSz vCap = true := cond_ult_of_uge_false hugeF
              have hP0c := sem_br_true_fwd (fr := { pFr0 with pos := 2, env := pEnv2 }) (rest := wFr2 :: caller₁' :: rest₁)
                (mem := mem) (ctx := ctx) (hr.opsPushUniq pw) (opsPushUniq_b0 _ _) (by simp) rfl
                (by simp only [Lir.Arg.eval, pEnv2, pEnv1, Lir.env_insert_get]; rfl)
                (by simp only [Lir.Arg.eval, pEnv2, Lir.env_insert_get]; rfl)
                hult (by simp [Lir.evalArgs]; try rfl) (opsPushUniq_b1 _ _) (by simp [Lir.bindParams]; try rfl) (by simp [pFr0])
              have haddrElP := opsElemAtK_eval (.packed pw) pEnv2 ctx 0 2 vArr vSz
                (by simp only [pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
                (by simp only [pEnv2, pEnv1, Lir.env_insert_get]; rfl)
              have hp2_1 : pEnv2[1]? = some vVal := by simp only [pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl
              cases hwr1 : mem.write? pw (vArr + vSz * (ElemKind.packed pw).scale.word + 24) vVal with
              | error _ =>
                have hstk : Lir.step raw { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv2 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                  step_stmt_none (hr.opsPushUniq pw) (opsPushUniq_b1 _ _) (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrElP, Lir.Arg.eval, hp2_1, hwr1])
                exact .rawStuckWithin (c₁ := 2) (by omega)
                  (.charge hs₁ (.free hw0 (.charge hw2c (.free hP0a (.free hP0b (.free hP0c (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))
              | ok mem1 =>
                let newSz : Lir.Word := vSz + 1
                let pEnv3 := pEnv2.insert 5 newSz
                have hP1a : Lir.semStep raw { mem, ctx, stack := { pFr0 with label := 1, pos := 0, env := pEnv2 } :: wFr2 :: caller₁' :: rest₁ } =
                    .next { mem := mem1, ctx, stack := { pFr0 with label := 1, pos := 1, env := pEnv2 } :: wFr2 :: caller₁' :: rest₁ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPushUniq pw) (opsPushUniq_b1 _ _) (by simp) rfl rfl
                    (by simp [Lir.Stmt.exec, haddrElP, Lir.Arg.eval, hp2_1, hwr1]))
                have hp2_2 : pEnv2[2]? = some vSz := by simp only [pEnv2, pEnv1, Lir.env_insert_get]; rfl
                have hP1b : Lir.semStep raw { mem := mem1, ctx, stack := { pFr0 with label := 1, pos := 1, env := pEnv2 } :: wFr2 :: caller₁' :: rest₁ } =
                    .next { mem := mem1, ctx, stack := { pFr0 with label := 1, pos := 2, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPushUniq pw) (opsPushUniq_b1 _ _) (by simp) rfl rfl
                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, hp2_2, pEnv3, newSz]))
                have haddrP3_8 := addr_cell_arr pEnv3 ctx 0 vArr 8 (by simp only [pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get]; rfl)
                cases hwr2 : mem1.write? .w64 (vArr + Lir.dispWord 8) newSz with
                | error _ =>
                  have hstk : Lir.step raw { mem := mem1, ctx, stack := { pFr0 with label := 1, pos := 2, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } = .stuck :=
                    step_stmt_none (hr.opsPushUniq pw) (opsPushUniq_b1 _ _) (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrP3_8, Lir.Arg.eval, pEnv3, hwr2])
                  exact .rawStuckWithin (c₁ := 2) (by omega)
                    (.charge hs₁ (.free hw0 (.charge hw2c (.free hP0a (.free hP0b (.free hP0c (.free hP1a (.free hP1b (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))))
                | ok mem' =>
                  have hP1c : Lir.semStep raw { mem := mem1, ctx, stack := { pFr0 with label := 1, pos := 2, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } =
                      .next { mem := mem', ctx, stack := { pFr0 with label := 1, pos := 3, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt (hr.opsPushUniq pw) (opsPushUniq_b1 _ _) (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, haddrP3_8, Lir.Arg.eval, pEnv3, hwr2]))
                  have hP1r : Lir.semStep raw { mem := mem', ctx, stack := { pFr0 with label := 1, pos := 3, env := pEnv3 } :: wFr2 :: caller₁' :: rest₁ } =
                      .next { mem := mem', ctx, stack := { wFr2 with env := wEnv.insert 3 vArr, dsts := [] } :: caller₁' :: rest₁ } false :=
                    Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vArr]) (hr.opsPushUniq pw) (opsPushUniq_b1 _ _) (by simp) rfl
                      (by simp only [Lir.evalArgs, Lir.Arg.eval, pEnv3, pEnv2, pEnv1, pEnv, Lir.env_insert_get, List.mapM_cons, List.mapM_nil]; rfl)
                      (by simp [wFr2, Lir.bindParams]))
                  have hw2r : Lir.semStep raw { mem := mem', ctx, stack := { wFr2 with env := wEnv.insert 3 vArr, dsts := [] } :: caller₁' :: rest₁ } =
                      .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false :=
                    Lir.semStep_next.mpr (Lir.step_ret_caller (hr.wrapPushUniq pw) (wrapPushUniqFunc_b2 l pw) (by simp [wFr2]) rfl
                      (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]))
                  let e3 := e2.insert (baseTmp + 3) newSz
                  have hag3 := hag2.insert_ge (t := baseTmp + 3) (by dsimp only [Lir.VReg] at *; omega) newSz
                  have harrE3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                  have hi1c := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 2, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                    hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, htSzE2]; try rfl) (by simp [Lir.Arg.eval, htCapE2]; try rfl)
                    hugeF (by simp [Lir.evalArgs]; try rfl) hbStore (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                  have haddrElI := elemAddrK_eval (.packed pw) e2 ctx arr (baseTmp + 1) vArr vSz harrE2 htSzE2
                  have hi2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e2 } :: rest₂ } =
                      .next { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl (by simp [Lir.Stmt.exec, haddrElI, Lir.Arg.eval, htValE2, hwr1]))
                  have hi2b : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e2 } :: rest₂ } =
                      .next { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := e3 } :: rest₂ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, X86.Encode.truncate64, htSzE2, e3, newSz]))
                  have hi2c : Lir.semStep inl { mem := mem1, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := e3 } :: rest₂ } =
                      .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 3, env := e3 } :: rest₂ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, addr_cell_arr e3 ctx arr vArr 8 harrE3, Lir.Arg.eval, e3, hwr2]))
                  have hi2j := sem_jump_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 3, env := e3 }) (mem := mem') (ctx := ctx) (rest := rest₂)
                    (vals := [vArr]) (ρ' := e3.insert dst vArr) hF' hbStore (by simp) rfl
                    (by simp [Lir.evalArgs, Lir.Arg.eval, harrE3]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                  exact .sync hs₁ (.free hw0 (.charge hw2c (.free hP0a (.free hP0b (.free hP0c (.free hP1a (.free hP1b (.free hP1c (.free hP1r (.single hw2r))))))))))
                    hs₂a (.free hiBr0 (.free hi1a (.free hi1b (.free hi1c (.free hi2a (.free hi2b (.free hi2c (.single hi2j)))))))) (by simp)
                    ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hag3.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

set_option maxHeartbeats 600000 in
/-- Static-kind boxed `@unique` `arrSetUniq dst arr idx val .boxed` simulation (0 RC check, 0 cold `Ops.set`). -/
private theorem step_arrSetUniq_boxed {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {idx val : Lir.Arg}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (ArrayUniq.setUniqId l .boxed) [.v arr, idx, val])
    (hcls : classify l B.body[fr₁.pos] = some (.arrSetUniq dst arr idx val .boxed))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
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
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_3_none2 harr₁ hidx₁])
    | some vIdx =>
      cases hval₁ : val.eval fr₁.env with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_3_none3 harr₁ hidx₁ hval₁])
      | some vVal =>
        have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
        have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
        obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
          hcp.stmt_split hposLt hcls
        simp only [stepSingle, hcls, siteExtra, ArrayUniq.expandArrSetUniq, ArrayUniq.setUniqExtra,
          ElemKind.isBoxed, ↓reduceIte] at hpre hjbGet hjbParams hcpNext
        have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
        have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
        have hbStore := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbStore
        have hbDec := hpre 3 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbDec
        have hbTrap := hpre 4 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbTrap
        let iVal : Lir.Word := untagIdx .boxed vIdx
        let xVal : Lir.Word := X86.Width.truncate .w64 (vIdx - 1)
        let body0 := (Lir.Stmt.assign (baseTmp + 1) (.arg val) ::
          Lir.Stmt.assign baseTmp (.bin .ror .w64 (.v (baseTmp + 4)) (.imm 1)) ::
          Lir.Stmt.assign (baseTmp + 4) (.bin .sub .w64 idx (.imm 1)) :: acc).reverse.toArray
        have hbody : body0.toList = acc.reverse ++ Lir.Stmt.assign (baseTmp + 4) (.bin .sub .w64 idx (.imm 1)) ::
            Lir.Stmt.assign baseTmp (.bin .ror .w64 (.v (baseTmp + 4)) (.imm 1)) ::
            [Lir.Stmt.assign (baseTmp + 1) (.arg val)] := by
          simp [body0]
        obtain ⟨hpos0Lt, hget0⟩ := body_at (xs := body0) (n := fr₂.pos) hbody (by rw [hInPos, List.length_reverse])
        obtain ⟨hpos1Lt, hget1⟩ := body_at (xs := body0)
          (pre := acc.reverse ++ [Lir.Stmt.assign (baseTmp + 4) (.bin .sub .w64 idx (.imm 1))])
          (s := Lir.Stmt.assign baseTmp (.bin .ror .w64 (.v (baseTmp + 4)) (.imm 1)))
          (post := [Lir.Stmt.assign (baseTmp + 1) (.arg val)]) (n := fr₂.pos + 1) (by rw [hbody]; simp) (by simp [hInPos])
        obtain ⟨hpos2Lt, hget2⟩ := body_at (xs := body0)
          (pre := acc.reverse ++ [Lir.Stmt.assign (baseTmp + 4) (.bin .sub .w64 idx (.imm 1)),
            Lir.Stmt.assign baseTmp (.bin .ror .w64 (.v (baseTmp + 4)) (.imm 1))])
          (s := Lir.Stmt.assign (baseTmp + 1) (.arg val)) (post := []) (n := fr₂.pos + 2) (by rw [hbody]; simp) (by simp [hInPos])
        have hpos0End : fr₂.pos + 3 = body0.size := by
          rw [← Array.length_toList, hbody]; simp [hInPos]
        let ex := fr₂.env.insert (baseTmp + 4) xVal
        let e0 := ex.insert baseTmp iVal
        let e1 := e0.insert (baseTmp + 1) vVal
        have hag0 := (hagree.insert_ge (t := baseTmp + 4) (by dsimp only [Lir.VReg] at *; omega) xVal).insert_ge
          hTmpGe iVal
        have hag1 := hag0.insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) vVal
        have hvalE0 : val.eval e0 = some vVal := (hag0.arg_eval hvalLt).symm.trans hval₁
        have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
        have ht0E1 : e1[baseTmp]? = some iVal := by simp only [e1]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
        have hs₂a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := ex } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos0Lt hget0 rfl
            (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hidx₂]; simp [Lir.BinOp.eval, Lir.Arg.eval, ex, xVal]))
        have hs₂r : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := ex } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos1Lt hget1 rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, ex, e0, iVal, xVal, untagIdx,
              ElemKind.isBoxed]))
        have hs₂b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 3, env := e1 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos2Lt hget2 rfl (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hvalE0]; rfl))
        let wEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 vIdx).insert 2 vVal
        let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
        let wFr0 : Lir.Frame := { fn := ArrayUniq.setUniqId l .boxed, label := 0, pos := 0, env := wEnv }
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
            .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
          Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (evalArgs_3 harr₁ hidx₁ hval₁)
            (by simp [Lir.enter, hr.wrapSetUniq .boxed, wrapSetUniq_boxed_params l, Lir.bindParams, wFr0, wEnv]))
        have hw0_0 : wEnv[0]? = some vArr := by simp only [wEnv, Lir.env_insert_get]; rfl
        have hw0_1 : wEnv[1]? = some vIdx := by simp only [wEnv, Lir.env_insert_get]; rfl
        by_cases hodd : Lir.Cond.holds .tnz .w64 vArr 1 = true
        · have hw0 := sem_br_true_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
            (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b0 l) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) hodd (by simp [Lir.evalArgs]; try rfl)
            (wrapSetUniq_boxed_b4 l) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
          have hwTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { wFr0 with label := 4, pos := 0 }) (rest := caller₁' :: rest₁)
            (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b4 l) rfl rfl
          have hiBr := sem_br_true_fwd (fr := { fr₂ with pos := fr₂.pos + 3, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
            hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            hodd (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
          have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := e1 }) (rest := rest₂) hF' hbTrap rfl rfl
          exact .sameTrap (c₁ := 1) (by omega)
            (.charge hs₁ (.free hw0 (.final (by rw [Lir.semStep, hwTrap]; exact .trap))))
            (.free hs₂a (.free hs₂r (.free hs₂b (.free hiBr (.final (by rw [Lir.semStep, hiTrap]; exact .trap))))))
        · have hoddF : Lir.Cond.holds .tnz .w64 vArr 1 = false := by simpa using hodd
          have hw0 := sem_br_false_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
            (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b0 l) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) hoddF (by simp [Lir.evalArgs]; try rfl)
            (wrapSetUniq_boxed_b1 l) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
          let wEnvX := wEnv.insert 6 xVal
          let wEnv1 := wEnvX.insert 3 iVal
          have hw1x : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 1, pos := 1, env := wEnvX } :: caller₁' :: rest₁ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b1 l) (by simp) rfl rfl
              (by simp [wFr0, Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, hw0_1, wEnvX, xVal]))
          have hw1a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 1, pos := 1, env := wEnvX } :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { wFr0 with label := 1, pos := 2, env := wEnv1 } :: caller₁' :: rest₁ } false :=
            Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b1 l) (by simp) rfl rfl
              (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.BinOp.eval, Lir.Arg.eval, wEnvX, wEnv1, iVal, xVal, untagIdx,
                ElemKind.isBoxed]))
          have haddrW8 := addr_cell_arr wEnv1 ctx 0 vArr 8 (by simp only [wEnv1, wEnvX, wEnv, Lir.env_insert_get]; rfl)
          cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
          | none =>
            have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 1, pos := 2, env := wEnv1 } :: caller₁' :: rest₁ } = .stuck :=
              step_stmt_none (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b1 l) (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW8, hsz])
            exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hs₁ (.free hw0 (.free hw1x (.free hw1a (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
          | some vSz =>
            let wEnv2 := wEnv1.insert 4 vSz
            have hw1b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 1, pos := 2, env := wEnv1 } :: caller₁' :: rest₁ } =
                .next { mem, ctx, stack := { wFr0 with label := 1, pos := 3, env := wEnv2 } :: caller₁' :: rest₁ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b1 l) (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrW8, hsz, wEnv2]))
            have hw2_0 : wEnv2[0]? = some vArr := by simp only [wEnv2, wEnv1, wEnvX, wEnv, Lir.env_insert_get]; rfl
            have hw2_2 : wEnv2[2]? = some vVal := by simp only [wEnv2, wEnv1, wEnvX, wEnv, Lir.env_insert_get]; rfl
            have hw2_3 : wEnv2[3]? = some iVal := by simp only [wEnv2, wEnv1, Lir.env_insert_get]; rfl
            let e2 := e1.insert (baseTmp + 2) vSz
            have hag2 := hag1.insert_ge (t := baseTmp + 2) (by dsimp only [Lir.VReg] at *; omega) vSz
            have harrE2 : e2[arr]? = some vArr := by rw [← hag2 arr harrLt]; exact harr₁
            have ht0E2 : e2[baseTmp]? = some iVal := by
              simp only [e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E1
            have htValE2 : e2[baseTmp + 1]? = some vVal := by
              simp only [e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e1]
            have hiBr0 := sem_br_false_fwd (fr := { fr₂ with pos := fr₂.pos + 3, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e1 ctx arr vArr 8 harrE1, hsz, e2]))
            by_cases huge : Lir.Cond.holds .uge .w64 iVal vSz = true
            · have hw1c := sem_br_true_fwd (fr := { wFr0 with label := 1, pos := 3, env := wEnv2 }) (rest := caller₁' :: rest₁)
                (mem := mem) (ctx := ctx) (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b1 l) (by simp) rfl
                (by simp [Lir.Arg.eval, hw2_3]; try rfl) (by simp [Lir.Arg.eval, wEnv2]; try rfl)
                huge (by simp [Lir.evalArgs]; try rfl) (wrapSetUniq_boxed_b4 l) (by simp [Lir.bindParams]; try rfl) (by simp)
              have hwTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { wFr0 with label := 4, pos := 0, env := wEnv2 }) (rest := caller₁' :: rest₁)
                (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b4 l) rfl rfl
              have hi1b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E2]; try rfl) (by simp [Lir.Arg.eval, e2]; try rfl)
                huge (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
              have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 4, pos := 0, env := e2 }) (rest := rest₂) hF' hbTrap rfl rfl
              exact .sameTrap (c₁ := 1) (by omega)
                (.charge hs₁ (.free hw0 (.free hw1x (.free hw1a (.free hw1b (.free hw1c (.final (by rw [Lir.semStep, hwTrap]; exact .trap))))))))
                (.free hs₂a (.free hs₂r (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.final (by rw [Lir.semStep, hiTrap]; exact .trap))))))))
            · have hugeF : Lir.Cond.holds .uge .w64 iVal vSz = false := by simpa using huge
              have hw1c := sem_br_false_fwd (fr := { wFr0 with label := 1, pos := 3, env := wEnv2 }) (rest := caller₁' :: rest₁)
                (mem := mem) (ctx := ctx) (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b1 l) (by simp) rfl
                (by simp [Lir.Arg.eval, hw2_3]; try rfl) (by simp [Lir.Arg.eval, wEnv2]; try rfl)
                hugeF (by simp [Lir.evalArgs]; try rfl) (wrapSetUniq_boxed_b2 l) (by simp [Lir.bindParams]; try rfl) (by simp)
              have haddrElW := opsElemAtK_eval .boxed wEnv2 ctx 0 3 vArr iVal hw2_0 hw2_3
              cases hold : Lir.loadWord mem .w64 .zero (vArr + iVal * ElemKind.boxed.scale.word + 24) with
              | none =>
                have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0, env := wEnv2 } :: caller₁' :: rest₁ } = .stuck :=
                  step_stmt_none (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b2 l) (by simp) rfl rfl
                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElW, hold])
                exact .rawStuckWithin (c₁ := 1) (by omega)
                  (.charge hs₁ (.free hw0 (.free hw1x (.free hw1a (.free hw1b (.free hw1c (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))))
              | some vOld =>
                let wEnv3 := wEnv2.insert 5 vOld
                have hw2a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0, env := wEnv2 } :: caller₁' :: rest₁ } =
                    .next { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv3 } :: caller₁' :: rest₁ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b2 l) (by simp) rfl rfl
                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElW, hold, wEnv3]))
                have hw3_0 : wEnv3[0]? = some vArr := by simp only [wEnv3, wEnv2, wEnv1, wEnvX, wEnv, Lir.env_insert_get]; rfl
                have hw3_2 : wEnv3[2]? = some vVal := by simp only [wEnv3, wEnv2, wEnv1, wEnvX, wEnv, Lir.env_insert_get]; rfl
                have hw3_3 : wEnv3[3]? = some iVal := by simp only [wEnv3, wEnv2, wEnv1, Lir.env_insert_get]; rfl
                have haddrElW3 := opsElemAtK_eval .boxed wEnv3 ctx 0 3 vArr iVal hw3_0 hw3_3
                cases hwr : mem.write? .w64 (vArr + iVal * ElemKind.boxed.scale.word + 24) vVal with
                | error _ =>
                  have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv3 } :: caller₁' :: rest₁ } = .stuck :=
                    step_stmt_none (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b2 l) (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, haddrElW3, Lir.Arg.eval, hw3_2, hwr])
                  exact .rawStuckWithin (c₁ := 1) (by omega)
                    (.charge hs₁ (.free hw0 (.free hw1x (.free hw1a (.free hw1b (.free hw1c (.free hw2a (.final (by rw [Lir.semStep, hstk]; exact .stuck)))))))))
                | ok mem' =>
                  have hw2b : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv3 } :: caller₁' :: rest₁ } =
                      .next { mem := mem', ctx, stack := { wFr0 with label := 2, pos := 2, env := wEnv3 } :: caller₁' :: rest₁ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b2 l) (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, haddrElW3, Lir.Arg.eval, hw3_2, hwr]))
                  let e3 := e2.insert (baseTmp + 3) vOld
                  have hag3 := hag2.insert_ge (t := baseTmp + 3) (by dsimp only [Lir.VReg] at *; omega) vOld
                  have harrE3 : e3[arr]? = some vArr := by rw [← hag3 arr harrLt]; exact harr₁
                  have ht0E3 : e3[baseTmp]? = some iVal := by
                    simp only [e3]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E2
                  have htValE3 : e3[baseTmp + 1]? = some vVal := by
                    simp only [e3]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact htValE2
                  have hi1b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                    hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E2]; try rfl) (by simp [Lir.Arg.eval, e2]; try rfl)
                    hugeF (by simp [Lir.evalArgs]; try rfl) hbStore (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                  have haddrElI2 : Lir.Addr.eval e2 ctx (ArrayUniq.elemAddrK .boxed arr baseTmp) = some (vArr + iVal * ElemKind.boxed.scale.word + 24) :=
                    elemAddrK_eval .boxed e2 ctx arr baseTmp vArr iVal harrE2 ht0E2
                  have haddrElI3 : Lir.Addr.eval e3 ctx (ArrayUniq.elemAddrK .boxed arr baseTmp) = some (vArr + iVal * ElemKind.boxed.scale.word + 24) :=
                    elemAddrK_eval .boxed e3 ctx arr baseTmp vArr iVal harrE3 ht0E3
                  have hi2a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e2 } :: rest₂ } =
                      .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e3 } :: rest₂ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, Lir.Rhs.eval, haddrElI2, hold, e3]))
                  have hi2b : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 1, env := e3 } :: rest₂ } =
                      .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 2, env := e3 } :: rest₂ } false :=
                    Lir.semStep_next.mpr (Lir.step_stmt hF' hbStore (by simp) rfl rfl
                      (by simp [Lir.Stmt.exec, haddrElI3, Lir.Arg.eval, htValE3, hwr]))
                  by_cases hoddOld : Lir.Cond.holds .tnz .w64 vOld 1 = true
                  · have hw2c := sem_br_true_fwd (fr := { wFr0 with label := 2, pos := 2, env := wEnv3 }) (rest := caller₁' :: rest₁)
                      (mem := mem') (ctx := ctx) (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b2 l) (by simp) rfl
                      (by simp [Lir.Arg.eval, wEnv3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                      hoddOld (by simp [Lir.evalArgs]; try rfl) (wrapSetUniq_boxed_b5 l) (by simp [Lir.bindParams]; try rfl) (by simp)
                    have hw5r : Lir.semStep raw { mem := mem', ctx, stack := { wFr0 with label := 5, pos := 0, env := wEnv3 } :: caller₁' :: rest₁ } =
                        .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false :=
                      Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vArr]) (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b5 l) rfl rfl
                        (by simp [Lir.evalArgs, Lir.Arg.eval, hw3_0]; try rfl) (by simp [caller₁', Lir.bindParams]))
                    have hi2j := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := e3 }) (mem := mem') (ctx := ctx) (rest := rest₂)
                      (vals := [vArr]) (ρ' := e3.insert dst vArr) hF' hbStore (by simp) rfl
                      (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl) hoddOld
                      (by simp [Lir.evalArgs, Lir.Arg.eval, harrE3]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                    exact .sync hs₁ (.free hw0 (.free hw1x (.free hw1a (.free hw1b (.free hw1c (.free hw2a (.free hw2b (.free hw2c (.single hw5r)))))))))
                      hs₂a (.free hs₂r (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.free hi2a (.free hi2b (.single hi2j)))))))) (by simp)
                      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hag3.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
                  · have hoddOldF : Lir.Cond.holds .tnz .w64 vOld 1 = false := by simpa using hoddOld
                    let dFr : Lir.Frame := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 vOld }
                    have hw2c := sem_br_false_fwd (fr := { wFr0 with label := 2, pos := 2, env := wEnv3 }) (rest := caller₁' :: rest₁)
                      (mem := mem') (ctx := ctx) (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b2 l) (by simp) rfl
                      (by simp [Lir.Arg.eval, wEnv3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                      hoddOldF (by simp [Lir.evalArgs]; try rfl) (wrapSetUniq_boxed_b3 l) (by simp [Lir.bindParams]; try rfl) (by simp)
                    have hw3d : Lir.semStep raw { mem := mem', ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv3 } :: caller₁' :: rest₁ } =
                        .next { mem := mem', ctx, stack := dFr :: { wFr0 with label := 3, pos := 1, env := wEnv3, dsts := [] } :: caller₁' :: rest₁ } true :=
                      Lir.semStep_next.mpr (Lir.step_call (vs := [vOld]) (hr.wrapSetUniq .boxed) (wrapSetUniq_boxed_b3 l) (by simp) rfl
                        (by simp [Lir.evalArgs, Lir.Arg.eval, wEnv3]; try rfl)
                        (by simp [Lir.enter, hr.decProc, Rt.Rc.Gen.decArr, Lir.bindParams, dFr]))
                    have hi2j := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 2, pos := 2, env := e3 }) (mem := mem') (ctx := ctx) (rest := rest₂)
                      hF' hbStore (by simp) rfl (by simp [Lir.Arg.eval, e3]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
                      hoddOldF (by simp [Lir.evalArgs]; try rfl) hbDec (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                    have hDecP2 := inlineCoreProgram_decProc l raw hr
                    have hiDec : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e3 } :: rest₂ } =
                        .next { mem := mem', ctx, stack := dFr :: { fr₂ with label := fr₂.label + 3, pos := 1, env := e3, dsts := [] } :: rest₂ } true :=
                      Lir.semStep_next.mpr (Lir.step_call (fr := { fr₂ with label := fr₂.label + 3, pos := 0, env := e3 }) (vs := [vOld])
                        hF' hbDec (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, e3]; try rfl)
                        (by dsimp only [inl]; simp [Lir.enter, hDecP2, Rt.Rc.Gen.decArr, Lir.bindParams, dFr]))
                    exact .sync hs₁ (.free hw0 (.free hw1x (.free hw1a (.free hw1b (.free hw1c (.free hw2a (.free hw2b (.free hw2c (.charge hw3d (.refl _))))))))))
                      hs₂a (.free hs₂r (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.free hi2a (.free hi2b (.free hi2j (.charge hiDec (.refl _)))))))))) (by simp)
                      ⟨rfl, rfl, .cons (.runtime (sourceCount_le_decProc l))
                        (.consArrSetDec ⟨_, _, 0, hr.wrapSetUniq .boxed, wrapSetUniq_boxed_b3 l, rfl, rfl, rfl, hw3_0⟩
                          hlt hfn hF rfl rfl ⟨rfl, rfl⟩
                          (by dsimp only [Lir.Label]; omega) hbDec rfl harrE3 ⟨jb, hjbGet, hjbParams⟩ hcpNext hag3 hrest),
                        fun _ _ h => by cases h; rfl⟩

set_option maxHeartbeats 600000 in
/-- Static-kind packed `@unique` `arrSetUniq dst arr idx val (.packed pw)` simulation (3 blocks, 0 calls, 0 join block!). -/
private theorem step_arrSetUniq_packed {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst arr : Lir.VReg} {idx val : Lir.Arg} {pw : X86.Width}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (ArrayUniq.setUniqId l (.packed pw)) [.v arr, idx, val])
    (hcls : classify l B.body[fr₁.pos] = some (.arrSetUniq dst arr idx val (.packed pw)))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  let k : ElemKind := .packed pw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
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
    | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_3_none2 harr₁ hidx₁])
    | some vIdx =>
      cases hval₁ : val.eval fr₁.env with
      | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, evalArgs_3_none3 harr₁ hidx₁ hval₁])
      | some vVal =>
        have harr₂ : fr₂.env[arr]? = some vArr := by rw [← hagree arr harrLt]; exact harr₁
        have hidx₂ : idx.eval fr₂.env = some vIdx := (hagree.arg_eval hidxLt).symm.trans hidx₁
        obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, tail, hjbGet, hjbParams, hjbBody⟩, hcpNext⟩ :=
          hcp.stmt_split hposLt hcls
        simp only [stepSingle, hcls, siteExtra, ArrayUniq.expandArrSetUniq, ArrayUniq.setUniqExtra,
          ElemKind.isBoxed, Bool.false_eq_true, ↓reduceIte] at hpre hjbGet hjbParams hjbBody hcpNext
        have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
        have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
        have hbTrap := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbTrap
        have hpos0Lt : fr₂.pos < (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray.size := by simp [hInPos]
        have hpos1Lt : fr₂.pos + 1 < (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray.size := by simp [hInPos]
        have hget0 : (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray[fr₂.pos] =
            .assign baseTmp (.arg idx) := by
          have : (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray[fr₂.pos]? =
              some (.assign baseTmp (.arg idx)) := by
            rw [← Array.getElem?_toList, List.toList_toArray, List.reverse_cons, List.reverse_cons, List.append_assoc, hInPos,
              List.getElem?_append_right (by simp), List.length_reverse]; simp
          rwa [Array.getElem?_eq_getElem hpos0Lt, Option.some.injEq] at this
        have hget1 : (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray[fr₂.pos + 1] =
            .assign (baseTmp + 1) (.arg val) := by
          have : (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray[fr₂.pos + 1]? =
              some (.assign (baseTmp + 1) (.arg val)) := by
            rw [← Array.getElem?_toList, List.toList_toArray, List.reverse_cons, List.reverse_cons, List.append_assoc, hInPos,
              List.getElem?_append_right (by simp), List.length_reverse]; simp
          rwa [Array.getElem?_eq_getElem hpos1Lt, Option.some.injEq] at this
        have hpos0End : fr₂.pos + 2 = (Lir.Stmt.assign (baseTmp + 1) (.arg val) :: Lir.Stmt.assign baseTmp (.arg idx) :: acc).reverse.toArray.size := by simp [hInPos]
        let e0 := fr₂.env.insert baseTmp vIdx
        let e1 := e0.insert (baseTmp + 1) vVal
        have hag0 := hagree.insert_ge hTmpGe vIdx
        have hag1 := hag0.insert_ge (t := baseTmp + 1) (by dsimp only [Lir.VReg] at *; omega) vVal
        have hvalE0 : val.eval e0 = some vVal := (hag0.arg_eval hvalLt).symm.trans hval₁
        have harrE1 : e1[arr]? = some vArr := by rw [← hag1 arr harrLt]; exact harr₁
        have ht0E1 : e1[baseTmp]? = some vIdx := by simp only [e1]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e0]
        have hs₂a : Lir.semStep inl { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos0Lt hget0 rfl (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hidx₂]; rfl))
        have hs₂b : Lir.semStep inl { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 1, env := e0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with pos := fr₂.pos + 2, env := e1 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb0 hpos1Lt hget1 rfl (by simp only [Lir.Stmt.exec, Lir.Rhs.eval]; rw [hvalE0]; rfl))
        let wEnv : Lir.Env := ((({} : Lir.Env).insert 0 vArr).insert 1 vIdx).insert 2 vVal
        let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
        let wFr0 : Lir.Frame := { fn := ArrayUniq.setUniqId l k, label := 0, pos := 0, env := wEnv }
        have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
            .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
          Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hposLt hstmt (evalArgs_3 harr₁ hidx₁ hval₁)
            (by simp [Lir.enter, hr.wrapSetUniq (.packed pw), wrapSetUniq_packed_params l pw, Lir.bindParams, wFr0, wEnv, k]))
        have hw0_0 : wEnv[0]? = some vArr := by simp only [wEnv, Lir.env_insert_get]; rfl
        by_cases hodd : Lir.Cond.holds .tnz .w64 vArr 1 = true
        · have hw0 := sem_br_true_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
            (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b0 l pw) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) hodd (by simp [Lir.evalArgs]; try rfl)
            (wrapSetUniq_packed_b3 l pw) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
          have hwTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { wFr0 with label := 3, pos := 0 }) (rest := caller₁' :: rest₁)
            (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b3 l pw) rfl rfl
          have hiBr := sem_br_true_fwd (fr := { fr₂ with pos := fr₂.pos + 2, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
            hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            hodd (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
          have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 }) (rest := rest₂) hF' hbTrap rfl rfl
          exact .sameTrap (c₁ := 1) (by omega)
            (.charge hs₁ (.free hw0 (.final (by rw [Lir.semStep, hwTrap]; exact .trap))))
            (.free hs₂a (.free hs₂b (.free hiBr (.final (by rw [Lir.semStep, hiTrap]; exact .trap)))))
        · have hoddF : Lir.Cond.holds .tnz .w64 vArr 1 = false := by simpa using hodd
          have hw0 := sem_br_false_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
            (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b0 l pw) rfl rfl (by simp [Lir.Arg.eval, wFr0, hw0_0]; try rfl)
            (by simp [Lir.Arg.eval]; try rfl) hoddF (by simp [Lir.evalArgs]; try rfl)
            (wrapSetUniq_packed_b1 l pw) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
          have haddrW8 := addr_cell_arr wEnv ctx 0 vArr 8 hw0_0
          cases hsz : Lir.loadWord mem .w64 .zero (vArr + Lir.dispWord 8) with
          | none =>
            have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } = .stuck :=
              step_stmt_none (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b1 l pw) (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, wFr0, haddrW8, hsz])
            exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hs₁ (.free hw0 (.final (by rw [Lir.semStep, hstk]; exact .stuck))))
          | some vSz =>
            let wEnv1 := wEnv.insert 3 vSz
            have hw1a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } =
                .next { mem, ctx, stack := { wFr0 with label := 1, pos := 1, env := wEnv1 } :: caller₁' :: rest₁ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b1 l pw) (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, wFr0, haddrW8, hsz, wEnv1]))
            have hw1_0 : wEnv1[0]? = some vArr := by simp only [wEnv1, wEnv, Lir.env_insert_get]; rfl
            have hw1_1 : wEnv1[1]? = some vIdx := by simp only [wEnv1, wEnv, Lir.env_insert_get]; rfl
            have hw1_2 : wEnv1[2]? = some vVal := by simp only [wEnv1, wEnv, Lir.env_insert_get]; rfl
            let e2 := e1.insert (baseTmp + 2) vSz
            have hag2 := hag1.insert_ge (t := baseTmp + 2) (by dsimp only [Lir.VReg] at *; omega) vSz
            have harrE2 : e2[arr]? = some vArr := by rw [← hag2 arr harrLt]; exact harr₁
            have ht0E2 : e2[baseTmp]? = some vIdx := by
              simp only [e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; exact ht0E1
            have htValE2 : e2[baseTmp + 1]? = some vVal := by
              simp only [e2]; rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at *; omega)]; simp [e1]
            have hiBr0 := sem_br_false_fwd (fr := { fr₂ with pos := fr₂.pos + 2, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
              hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, harrE1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
              hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
            have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0, env := e1 } :: rest₂ } =
                .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 } :: rest₂ } false :=
              Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl
                (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr e1 ctx arr vArr 8 harrE1, hsz, e2]))
            by_cases huge : Lir.Cond.holds .uge .w64 vIdx vSz = true
            · have hw1b := sem_br_true_fwd (fr := { wFr0 with label := 1, pos := 1, env := wEnv1 }) (rest := caller₁' :: rest₁)
                (mem := mem) (ctx := ctx) (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b1 l pw) (by simp) rfl
                (by simp [Lir.Arg.eval, hw1_1]; try rfl) (by simp [Lir.Arg.eval, wEnv1]; try rfl)
                huge (by simp [Lir.evalArgs]; try rfl) (wrapSetUniq_packed_b3 l pw) (by simp [Lir.bindParams]; try rfl) (by simp)
              have hwTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { wFr0 with label := 3, pos := 0, env := wEnv1 }) (rest := caller₁' :: rest₁)
                (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b3 l pw) rfl rfl
              have hi1b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E2]; try rfl) (by simp [Lir.Arg.eval, e2]; try rfl)
                huge (by simp [Lir.evalArgs]; try rfl) hbTrap (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
              have hiTrap := Lir.step_trap (mem := mem) (ctx := ctx) (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := e2 }) (rest := rest₂) hF' hbTrap rfl rfl
              exact .sameTrap (c₁ := 1) (by omega)
                (.charge hs₁ (.free hw0 (.free hw1a (.free hw1b (.final (by rw [Lir.semStep, hwTrap]; exact .trap))))))
                (.free hs₂a (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.final (by rw [Lir.semStep, hiTrap]; exact .trap)))))))
            · have hugeF : Lir.Cond.holds .uge .w64 vIdx vSz = false := by simpa using huge
              have hw1b := sem_br_false_fwd (fr := { wFr0 with label := 1, pos := 1, env := wEnv1 }) (rest := caller₁' :: rest₁)
                (mem := mem) (ctx := ctx) (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b1 l pw) (by simp) rfl
                (by simp [Lir.Arg.eval, hw1_1]; try rfl) (by simp [Lir.Arg.eval, wEnv1]; try rfl)
                hugeF (by simp [Lir.evalArgs]; try rfl) (wrapSetUniq_packed_b2 l pw) (by simp [Lir.bindParams]; try rfl) (by simp)
              have haddrElW := opsElemAtK_eval k wEnv1 ctx 0 1 vArr vIdx hw1_0 hw1_1
              cases hwr : mem.write? pw (vArr + vIdx * (ElemKind.packed pw).scale.word + 24) vVal with
              | error _ =>
                have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0, env := wEnv1 } :: caller₁' :: rest₁ } = .stuck :=
                  step_stmt_none (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b2 l pw) (by simp) rfl rfl
                    (by simp [Lir.Stmt.exec, haddrElW, Lir.Arg.eval, hw1_2, hwr, k, ElemKind.width])
                exact .rawStuckWithin (c₁ := 1) (by omega)
                  (.charge hs₁ (.free hw0 (.free hw1a (.free hw1b (.final (by rw [Lir.semStep, hstk]; exact .stuck))))))
              | ok mem' =>
                have hw2a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 2, pos := 0, env := wEnv1 } :: caller₁' :: rest₁ } =
                    .next { mem := mem', ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv1 } :: caller₁' :: rest₁ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b2 l pw) (by simp) rfl rfl
                    (by simp [Lir.Stmt.exec, haddrElW, Lir.Arg.eval, hw1_2, hwr, k, ElemKind.width]))
                have hw2r : Lir.semStep raw { mem := mem', ctx, stack := { wFr0 with label := 2, pos := 1, env := wEnv1 } :: caller₁' :: rest₁ } =
                    .next { mem := mem', ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vArr, dsts := [] } :: rest₁ } false :=
                  Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vArr]) (hr.wrapSetUniq (.packed pw)) (wrapSetUniq_packed_b2 l pw) (by simp) rfl
                    (by simp [Lir.evalArgs, Lir.Arg.eval, hw1_0]; try rfl) (by simp [caller₁', Lir.bindParams]))
                have hjbSz0 : 0 < jb.body.size := by
                  have := congrArg List.length hjbBody; rw [Array.length_toList] at this; simp at this; omega
                have hjbSz1 : 1 < jb.body.size := by
                  have := congrArg List.length hjbBody; rw [Array.length_toList] at this; simp at this; omega
                have hjb0 : jb.body[0] = .store k.width (ArrayUniq.elemAddrK k arr baseTmp) (.v (baseTmp + 1)) := by
                  have : jb.body.toList[0]? = some (.store k.width (ArrayUniq.elemAddrK k arr baseTmp) (.v (baseTmp + 1))) := by
                    rw [hjbBody]; simp [k]
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbSz0] at this; exact Option.some.inj this
                have hjb1 : jb.body[1] = .assign dst (.arg (.v arr)) := by
                  have : jb.body.toList[1]? = some (.assign dst (.arg (.v arr))) := by
                    rw [hjbBody]; simp
                  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hjbSz1] at this; exact Option.some.inj this
                have hi1b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e2 }) (mem := mem) (ctx := ctx) (rest := rest₂)
                  hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, ht0E2]; try rfl) (by simp [Lir.Arg.eval, e2]; try rfl)
                  hugeF (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
                have haddrElI : Lir.Addr.eval e2 ctx (ArrayUniq.elemAddrK k arr baseTmp) = some (vArr + vIdx * k.scale.word + 24) :=
                  elemAddrK_eval k e2 ctx arr baseTmp vArr vIdx harrE2 ht0E2
                have hiCont0 : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 0, env := e2 } :: rest₂ } =
                    .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e2 } :: rest₂ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF' hjbGet hjbSz0 hjb0 rfl
                    (by simp [Lir.Stmt.exec, haddrElI, Lir.Arg.eval, htValE2, hwr, k, ElemKind.width]))
                have hiCont1 : Lir.semStep inl { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 1, env := e2 } :: rest₂ } =
                    .next { mem := mem', ctx, stack := { fr₂ with label := fr₂.label + 3, pos := 2, env := e2.insert dst vArr } :: rest₂ } false :=
                  Lir.semStep_next.mpr (Lir.step_stmt hF' hjbGet hjbSz1 hjb1 rfl
                    (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, harrE2]))
                exact .sync hs₁ (.free hw0 (.free hw1a (.free hw1b (.free hw2a (.single hw2r)))))
                  hs₂a (.free hs₂b (.free hiBr0 (.free hi1a (.free hi1b (.free hiCont0 (.single hiCont1)))))) (by simp)
                  ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hag2.insert_same dst vArr) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩

set_option maxHeartbeats 600000 in
/-- Uniform static-kind 3-block `arrEnsureUniq dst src k` simulation across ALL 5 `ElemKind`s! -/
private theorem step_arrEnsureUniq_site {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr₁ fr₂ : Lir.Frame} {rest₁ rest₂ : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst src : Lir.VReg} {k : ElemKind}
    (hlt : fr₁.fn < l.sourceCount) (hfn : fr₂.fn = fr₁.fn) (hF : raw.funcs[fr₁.fn]? = some F)
    (hcp : ChunkPos l F fr₁.label B fr₁.pos fr₂.label fr₂.pos)
    (hagree : AgreeBelow (freshBase F) fr₁.env fr₂.env) (hdst₂ : fr₂.dsts = [])
    (hposLt : fr₁.pos < B.body.size)
    (hstmt : B.body[fr₁.pos] = .call [dst] (ArrayUniq.ensureUniqId l k) [.v src])
    (hcls : classify l B.body[fr₁.pos] = some (.arrEnsureUniq dst src k))
    (hrest : StackRel l raw rest₁ rest₂) :
    MatchedStep l raw { mem, ctx, stack := fr₁ :: rest₁ } { mem, ctx, stack := fr₂ :: rest₂ } := by
  let inl := inlineCoreProgram l raw
  have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
  have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hstmt]; exact Array.getElem_mem hposLt))
  have hsrcLt : (src : Nat) < freshBase F := Nat.lt_of_le_of_lt (mem_le_argsMax List.mem_cons_self) hargsLt
  cases hsrc₁ : fr₁.env[src]? with
  | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hposLt, hstmt, Lir.evalArgs, Lir.Arg.eval, hsrc₁])
  | some vSrc =>
    have hsrc₂ : fr₂.env[src]? = some vSrc := by rw [← hagree src hsrcLt]; exact hsrc₁
    obtain ⟨baseTmp, params, acc, hTmpGe, hInPos, hpre, ⟨jb, _, hjbGet, hjbParams, _⟩, hcpNext⟩ :=
      hcp.stmt_split hposLt hcls
    simp only [stepSingle, hcls, siteExtra, ArrayUniq.expandEnsureUniq, ArrayUniq.ensureUniqExtra]
      at hpre hjbGet hjbParams hcpNext
    have hb0 := hpre 0 (by decide); simp only [Nat.add_zero, List.getElem?_cons_zero] at hb0
    have hb1 := hpre 1 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hb1
    have hbCold := hpre 2 (by decide); simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hbCold
    have hpos0End : fr₂.pos = acc.reverse.toArray.size := by simp [hInPos]
    let wEnv : Lir.Env := ({} : Lir.Env).insert 0 vSrc
    let caller₁' : Lir.Frame := { fr₁ with pos := fr₁.pos + 1, dsts := [dst] }
    let wFr0 : Lir.Frame := { fn := ArrayUniq.ensureUniqId l k, label := 0, pos := 0, env := wEnv }
    have hs₁ : Lir.semStep raw { mem, ctx, stack := fr₁ :: rest₁ } =
        .next { mem, ctx, stack := wFr0 :: caller₁' :: rest₁ } true :=
      Lir.semStep_next.mpr (Lir.step_call (vs := [vSrc]) hF hcp.hB hposLt hstmt (by simp [Lir.evalArgs, Lir.Arg.eval, hsrc₁])
        (by simp [Lir.enter, hr.wrapEnsureUniq k, wrapEnsureUniq_params l k, Lir.bindParams, wFr0, wEnv]))
    by_cases hodd : Lir.Cond.holds .tnz .w64 vSrc 1 = true
    · have hw0 := sem_br_true_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
        (vals := [vSrc]) (ρ' := wEnv.insert 4 vSrc)
        (hr.wrapEnsureUniq k) (wrapEnsureUniq_b0 l k) rfl rfl (by simp [Lir.Arg.eval, wFr0, wEnv]; try rfl)
        (by simp [Lir.Arg.eval]; try rfl) hodd (by simp [Lir.evalArgs, Lir.Arg.eval, wFr0, wEnv]; try rfl)
        (wrapEnsureUniq_b3 l k) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
      have hw3r : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv.insert 4 vSrc } :: caller₁' :: rest₁ } =
          .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vSrc, dsts := [] } :: rest₁ } false :=
        Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vSrc]) (hr.wrapEnsureUniq k) (wrapEnsureUniq_b3 l k) rfl rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]))
      have hiBr0 := sem_br_true_fwd (fr := fr₂) (mem := mem) (ctx := ctx) (rest := rest₂)
        (vals := [vSrc]) (ρ' := fr₂.env.insert dst vSrc)
        hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, hsrc₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
        hodd (by simp [Lir.evalArgs, Lir.Arg.eval, hsrc₂]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)
        (by dsimp only [Lir.Label]; omega)
      exact .sync hs₁ (.free hw0 (.single hw3r)) hiBr0 (.refl _) (by simp)
        ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst vSrc) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
    · have hoddF : Lir.Cond.holds .tnz .w64 vSrc 1 = false := by simpa using hodd
      have hw0 := sem_br_false_fwd (fr := wFr0) (rest := caller₁' :: rest₁) (mem := mem) (ctx := ctx)
        (hr.wrapEnsureUniq k) (wrapEnsureUniq_b0 l k) rfl rfl (by simp [Lir.Arg.eval, wFr0, wEnv]; try rfl)
        (by simp [Lir.Arg.eval]; try rfl) hoddF (by simp [Lir.evalArgs]; try rfl)
        (wrapEnsureUniq_b1 l k) (by simp [Lir.bindParams]; try rfl) (by simp [wFr0])
      have haddrW4 := addr_cell_arr wEnv ctx 0 vSrc 4 (by simp [wEnv])
      cases hrc : Lir.loadWord mem .w32 .zero (vSrc + Lir.dispWord 4) with
      | none =>
        have hstk : Lir.step raw { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } = .stuck :=
          step_stmt_none (hr.wrapEnsureUniq k) (wrapEnsureUniq_b1 l k) (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, wFr0, haddrW4, hrc])
        exact .rawStuckWithin (c₁ := 1) (by omega) (.charge hs₁ (.free hw0 (.final (by rw [Lir.semStep, hstk]; exact .stuck))))
      | some vRc =>
        let wEnv1 := wEnv.insert 1 vRc
        have hw1a : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 1, pos := 0 } :: caller₁' :: rest₁ } =
            .next { mem, ctx, stack := { wFr0 with label := 1, pos := 1, env := wEnv1 } :: caller₁' :: rest₁ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt (hr.wrapEnsureUniq k) (wrapEnsureUniq_b1 l k) (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, wFr0, haddrW4, hrc, wEnv1]))
        have hw1_0 : wEnv1[0]? = some vSrc := by simp only [wEnv1, wEnv, Lir.env_insert_get]; rfl
        let e1 := fr₂.env.insert baseTmp vRc
        have hag1 := hagree.insert_ge hTmpGe vRc
        have hsrcE1 : e1[src]? = some vSrc := by rw [← hag1 src hsrcLt]; exact hsrc₁
        have hiBr0 := sem_br_false_fwd (fr := fr₂) (mem := mem) (ctx := ctx) (rest := rest₂)
          hF' hb0 hpos0End rfl (by simp [Lir.Arg.eval, hsrc₂]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
          hoddF (by simp [Lir.evalArgs]; try rfl) hb1 (by simp [Lir.bindParams]; try rfl) (by dsimp only [Lir.Label]; omega)
        have hi1a : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 0 } :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 } :: rest₂ } false :=
          Lir.semStep_next.mpr (Lir.step_stmt hF' hb1 (by simp) rfl rfl
            (by simp [Lir.Stmt.exec, Lir.Rhs.eval, addr_cell_arr fr₂.env ctx src vSrc 4 hsrc₂, hrc, e1]))
        by_cases heq0 : Lir.Cond.holds .eq .w32 vRc 0 = true
        · have hw1b := sem_br_true_fwd (fr := { wFr0 with label := 1, pos := 1, env := wEnv1 }) (rest := caller₁' :: rest₁)
            (mem := mem) (ctx := ctx) (vals := [vSrc]) (ρ' := wEnv1.insert 4 vSrc)
            (hr.wrapEnsureUniq k) (wrapEnsureUniq_b1 l k) (by simp) rfl
            (by simp [Lir.Arg.eval, wEnv1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            heq0 (by simp [Lir.evalArgs, Lir.Arg.eval, hw1_0]; try rfl)
            (wrapEnsureUniq_b3 l k) (by simp [Lir.bindParams]; try rfl) (by simp)
          have hw3r : Lir.semStep raw { mem, ctx, stack := { wFr0 with label := 3, pos := 0, env := wEnv1.insert 4 vSrc } :: caller₁' :: rest₁ } =
              .next { mem, ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := fr₁.env.insert dst vSrc, dsts := [] } :: rest₁ } false :=
            Lir.semStep_next.mpr (Lir.step_ret_caller (vals := [vSrc]) (hr.wrapEnsureUniq k) (wrapEnsureUniq_b3 l k) rfl rfl
              (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [caller₁', Lir.bindParams]))
          have hi1b := sem_br_true_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
            (vals := [vSrc]) (ρ' := e1.insert dst vSrc)
            hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, e1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            heq0 (by simp [Lir.evalArgs, Lir.Arg.eval, hsrcE1]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)
            (by dsimp only [Lir.Label]; omega)
          exact .sync hs₁ (.free hw0 (.free hw1a (.free hw1b (.single hw3r))))
            hiBr0 (.free hi1a (.single hi1b)) (by simp)
            ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hag1.insert_same dst vSrc) hdst₂) hrest, fun _ _ h => by cases h; rfl⟩
        · have heq0F : Lir.Cond.holds .eq .w32 vRc 0 = false := by simpa using heq0
          have hi1b := sem_br_false_fwd (fr := { fr₂ with label := fr₂.label + 1, pos := 1, env := e1 }) (mem := mem) (ctx := ctx) (rest := rest₂)
            hF' hb1 (by simp) rfl (by simp [Lir.Arg.eval, e1]; try rfl) (by simp [Lir.Arg.eval]; try rfl)
            heq0F (by simp [Lir.evalArgs]; try rfl) hbCold (by simp [Lir.bindParams]; try rfl)
            (by dsimp only [Lir.Label]; omega)
          have hWE2 := inlineCoreProgram_wrapEnsureUniq l raw hr k
          have hCallCold : Lir.semStep inl { mem, ctx, stack := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 } :: rest₂ } =
              .next { mem, ctx, stack := wFr0 :: { fr₂ with label := fr₂.label + 2, pos := 1, env := e1, dsts := [baseTmp + 1] } :: rest₂ } true :=
            Lir.semStep_next.mpr (Lir.step_call (fr := { fr₂ with label := fr₂.label + 2, pos := 0, env := e1 })
              hF' hbCold (by simp) rfl (by simp [Lir.evalArgs, Lir.Arg.eval, hsrcE1]; try rfl)
              (by dsimp only [inl]; simp [Lir.enter, hWE2, wrapEnsureUniq_params l k, Lir.bindParams, wFr0, wEnv]))
          exact .sync hs₁ (.refl _) hiBr0 (.free hi1a (.free hi1b (.charge hCallCold (.refl _)))) (by simp)
            ⟨rfl, rfl, .cons (.runtime (ArrayUniq.sourceCount_le_ensureUniqId l k))
              (.consColdRedirect hlt hfn hF rfl rfl (by dsimp only [Lir.VReg] at *; omega) ⟨rfl, rfl⟩
                (by dsimp only [Lir.Label]; omega) hbCold rfl rfl ⟨jb, hjbGet, hjbParams⟩ hcpNext hag1 hrest),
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
    (hstep₂ : Lir.step (inlineCoreProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
      Lir.takeEdge (inlineCoreFunc l F) { mem, ctx, stack := fr₂ :: rest₂ } fr₂ rest₂ env₂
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
        have hs₂ : Lir.semStep (inlineCoreProgram l raw) { mem, ctx, stack := fr₂ :: rest₂ } =
            .next { mem, ctx, stack := { fr₂ with label := newLabel l F e.target, pos := 0, env := env₂' } :: rest₂ }
              (decide (e.target ≤ fr₁.label)) := by
          apply Lir.semStep_next.mpr; rw [hstep₂, ← hchg]
          exact Lir.takeEdge_ok (s := { mem, ctx, stack := fr₂ :: rest₂ }) (vals := vs)
            (by simp [relabelEdge, ← hargsEq, hargs]) hT' (by rw [hT'p]; exact hbp₂)
        exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
          ⟨rfl, rfl, .cons (.source hlt hfn hF (ChunkPos.entry l F hT) hag' hdsts) hrest,
            fun _ _ h => by cases h; exact hdst0⟩

set_option maxHeartbeats 600000 in
private theorem step_match {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    {s₁ s₂ : Lir.State} (hrel : StateRel l raw s₁ s₂) :
    MatchedStep l raw s₁ s₂ := by
  let inl := inlineCoreProgram l raw
  obtain ⟨mem₁, ctx₁, stack₁⟩ := s₁
  obtain ⟨mem₂, ctx₂, stack₂⟩ := s₂
  obtain ⟨hmem, hctx, hstack, htop⟩ := hrel
  dsimp only at hmem hctx hstack htop; subst hmem; subst hctx
  cases hstack with
  | nil => exact .rawStuck (by simp [Lir.step])
  | consDecSlow hwrap =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst x inLbl hlt hfn hF hdsts₁ hdsts₂ hfree hfreeBlk hjoinBlk hcpNext hagree hrest'
    rcases hwrap with ⟨hwFn, hwLbl, hwPos, _⟩; rcases hfree with ⟨hfLbl, hfPos⟩
    obtain ⟨jb, hjbGet, hjbParams, hjbSz, hjbStmt⟩ := hjoinBlk
    have hF' : inl.funcs[c₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
    have hrawRet : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := wrapFr :: c₁ :: rs₁ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₁ with env := c₁.env.insert dst 1, dsts := [] } :: rs₁ } false :=
      Lir.semStep_next.mpr (Lir.step_ret_caller (p := raw) (by rw [hwFn]; exact hr.decWrap) (by rw [hwLbl]; exact decWrap_b0 l.decProc)
        (by simp [hwPos]) rfl (by simp [Lir.evalArgs, Lir.Arg.eval]; try rfl) (by simp [hdsts₁, Lir.bindParams]; try rfl))
    have hinlJmp := sem_jump_fwd (p := inl) (mem := mem₁) (ctx := ctx₁) (rest := rs₂) (vals := []) (ρ' := c₂.env) hF' (by rw [hfLbl]; exact hfreeBlk)
      (by simp [hfPos]) rfl (by simp [Lir.evalArgs]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)
      (by dsimp only [Lir.Label]; rw [hfLbl]; omega)
    have hjb0 : jb.body[0] = .assign dst (.arg (.imm 1)) := by
      rw [Array.getElem?_eq_getElem hjbSz] at hjbStmt; exact Option.some.inj hjbStmt
    have hinlAsgn : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := inLbl + 5, pos := 0 } :: rs₂ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₂ with label := inLbl + 5, pos := 1, env := c₂.env.insert dst 1 } :: rs₂ } false :=
      Lir.semStep_next.mpr (Lir.step_stmt (p := inl) hF' hjbGet hjbSz hjb0 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval]))
    exact .sync hrawRet (.refl _) hinlJmp (.single hinlAsgn) (by simp)
      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst 1) hdsts₂) hrest', fun _ _ h => by cases h; rfl⟩
  | consArrSetDec hwrap =>
    rename_i F B wrapFr c₁ c₂ rs₁ rs₂ dst retReg vRet decLbl joinLbl decBlk hlt hfn hF hdsts₁ hdsts₂ hdecPos hltLbl hdecBlk hdecTerm hret hjoinBlk hcpNext hagree hrest'
    rcases hwrap with ⟨wF, wB, wReg, hwFn, hwBlk, hwPos, _, hwTerm, hwReg⟩; rcases hdecPos with ⟨hdLbl, hdPos⟩
    obtain ⟨jb, hjbGet, hjbParams⟩ := hjoinBlk
    have hF' : inl.funcs[c₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
    have hrawRet : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := wrapFr :: c₁ :: rs₁ } =
        .next { mem := mem₁, ctx := ctx₁, stack := { c₁ with env := c₁.env.insert dst vRet, dsts := [] } :: rs₁ } false :=
      Lir.semStep_next.mpr (Lir.step_ret_caller (p := raw) hwFn hwBlk hwPos hwTerm
        (by simp [Lir.evalArgs, Lir.Arg.eval, hwReg]; try rfl) (by simp [hdsts₁, Lir.bindParams]; try rfl))
    have hinlJmp := sem_jump_fwd (p := inl) (mem := mem₁) (ctx := ctx₁) (rest := rs₂) (vals := [vRet]) (ρ' := c₂.env.insert dst vRet) hF'
      (by rw [hdLbl]; exact hdecBlk) (by simp [hdPos]) hdecTerm
      (by simp [Lir.evalArgs, Lir.Arg.eval, hret]; try rfl) hjbGet (by simp [hjbParams, Lir.bindParams]; try rfl)
      (by rw [hdLbl]; exact hltLbl)
    exact .sync hrawRet (.refl _) hinlJmp (.refl _) (by simp)
      ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext (hagree.insert_same dst vRet) hdsts₂) hrest', fun _ _ h => by cases h; rfl⟩
  | consArrSetBoxedSlow hwrap =>
    have h0 := htop _ _ rfl; rw [hwrap.2.2.2] at h0; cases h0
  | consArrSetPackedSlow hwrap =>
    have h0 := htop _ _ rfl; rw [hwrap.2.2.2] at h0; cases h0
  | consColdRedirect _ _ _ hdsts₁ =>
    have h0 := htop _ _ rfl; rw [hdsts₁] at h0; cases h0
  | cons hfr hrest =>
    rename_i fr₁ fr₂ rest₁ rest₂
    have hdst0 : fr₁.dsts = [] := htop _ _ rfl
    cases hfr with
    | runtime hge =>
      have hget := inlineCoreProgram_get_ge l raw hge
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
                obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
                cases hent : Lir.enter raw g vs with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, hs, hargs, hent])
                | some callee₁ =>
                  obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
                  exact .sync (Lir.semStep_next.mpr (Lir.step_call hF hB hpos hs hargs hent)) (.refl _)
                    (Lir.semStep_next.mpr (Lir.step_call hF' hB hpos hs hargs hent₂)) (.refl _) (by simp)
                    ⟨rfl, rfl, .cons hfrC (.cons (.runtime hge) hrest), fun _ _ h => by cases h; exact hdstC⟩
            | assign _ _ | limb _ _ _ | store _ _ _ =>
              have hnc : B.body[fr₁.pos].isCall = false := by simp [hs, Lir.Stmt.isCall]
              cases hex : B.body[fr₁.pos].exec fr₁.env mem₁ ctx₁ with
              | none => exact .rawStuck (step_stmt_none hF hB hpos rfl hnc hex)
              | some pair =>
                exact .sync (Lir.semStep_next.mpr (Lir.step_stmt hF hB hpos rfl hnc hex)) (.refl _)
                  (Lir.semStep_next.mpr (Lir.step_stmt hF' hB hpos rfl hnc hex)) (.refl _) (by simp)
                  ⟨rfl, rfl, .cons (.runtime hge) hrest, fun _ _ h => by cases h; exact hdst0⟩
          · have takeEdgeRt : ∀ (env' : Lir.Env) (e : Lir.Edge),
                Lir.step raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                  Lir.takeEdge F { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } fr₁ rest₁ env' e →
                Lir.step inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                  Lir.takeEdge F { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } fr₁ rest₂ env' e →
                MatchedStep l raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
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
                    have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                        .next { mem := mem₁, ctx := ctx₁, stack := { fr₁ with label := e.target, pos := 0, env := env'' } :: rest₁ }
                          (decide (e.target ≤ fr₁.label)) :=
                      Lir.semStep_next.mpr (by rw [h1]; exact Lir.takeEdge_ok hargs hT hbp)
                    have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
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
                obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
                cases hent : Lir.enter raw g vs with
                | none => exact .rawStuck (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs, hent])
                | some callee₁ =>
                  obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
                  have hent₂' : Lir.enter inl g vs = some callee₂ := hent₂
                  have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                      .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: rest₁ } true :=
                    Lir.semStep_next.mpr (by unfold Lir.step; simp [hF, hB, hpos, ht, hargs, hent])
                  have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₂ } =
                      .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: rest₂ } true :=
                    Lir.semStep_next.mpr (by unfold Lir.step; simp [hF', hB, hpos, ht, hargs, hent₂'])
                  exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
                    ⟨rfl, rfl, .cons hfrC hrest, fun _ _ h => by cases h; exact hdstC⟩
            | fail r =>
              exact .sameFinal (r := .resource r)
                (by rw [Lir.semStep]; unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte, ht]; exact .fail)
                (by change Sem.Final (Lir.semStep inl _) _; rw [Lir.semStep]; unfold Lir.step; simp only [hF', hB, hpos, ↓reduceDIte, ht]; exact .fail)
            | trap =>
              exact .sameFinal (r := .trap)
                (by rw [Lir.semStep]; unfold Lir.step; simp only [hF, hB, hpos, ↓reduceDIte, ht]; exact .trap)
                (by change Sem.Final (Lir.semStep inl _) _; rw [Lir.semStep]; unfold Lir.step; simp only [hF', hB, hpos, ↓reduceDIte, ht]; exact .trap)
    | emptySource hlt hF hnone => exact .rawStuck (by unfold Lir.step; simp [hF, hnone])
    | source hlt hfn hF hcp hagree hdsts =>
      rename_i F B
      have hF' : inl.funcs[fr₂.fn]? = some (inlineCoreFunc l F) := by rw [hfn, inlineCoreProgram_get_lt l raw hlt, hF]; rfl
      have hdst₂ : fr₂.dsts = [] := hdsts.trans hdst0
      by_cases hpos : fr₁.pos < B.body.size
      · cases hcls : classify l B.body[fr₁.pos] with
        | none =>
          obtain ⟨⟨blk, hblk, hinPosLt, hstmt2⟩, hcpNext⟩ := hcp.stmt_none hpos hcls
          have hstmt2' : blk.body[fr₂.pos] = B.body[fr₁.pos] := by
            rw [Array.getElem?_eq_getElem hinPosLt] at hstmt2; exact Option.some.inj hstmt2
          have hstmtLt : stmtMax B.body[fr₁.pos] 0 < freshBase F := by
            have := stmt_le_maxVReg hcp.hB (Array.mem_toList_iff.mpr (Array.getElem_mem hpos)); unfold freshBase; omega
          have stepLocalSrc : B.body[fr₁.pos].isCall = false →
              MatchedStep l raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ }
                { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } := by
            intro hnc
            cases hexec₁ : B.body[fr₁.pos].exec fr₁.env mem₁ ctx₁ with
            | none => exact .rawStuck (step_stmt_none hF hcp.hB hpos rfl hnc hexec₁)
            | some pair =>
              obtain ⟨env₂', hexec₂, hag'⟩ := (hagree.stmt_exec hstmtLt mem₁ ctx₁).1 pair.1 pair.2 hexec₁
              exact .sync (Lir.semStep_next.mpr (Lir.step_stmt hF hcp.hB hpos rfl hnc hexec₁)) (.refl _)
                (Lir.semStep_next.mpr (Lir.step_stmt hF' hblk hinPosLt hstmt2' hnc hexec₂)) (.refl _) (by simp)
                ⟨rfl, rfl, .cons (.source hlt hfn hF hcpNext hag' hdsts) hrest, fun _ _ h => by cases h; exact hdst0⟩
          cases hs : B.body[fr₁.pos] with
          | assign _ _ | limb _ _ _ | store _ _ _ => exact stepLocalSrc (by simp [hs, Lir.Stmt.isCall])
          | call dsts g as =>
            have hargsLt := call_args_lt_freshBase hcp.hB (Array.mem_toList_iff.mpr (by rw [← hs]; exact Array.getElem_mem hpos))
            have hargsEq : Lir.evalArgs fr₁.env as = Lir.evalArgs fr₂.env as := hagree.evalArgs_eq hargsLt
            cases hargs : Lir.evalArgs fr₁.env as with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, hs, hargs])
            | some vs =>
              obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
              cases hent : Lir.enter raw g vs with
              | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, hs, hargs, hent])
              | some callee₁ =>
                obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
                exact .sync (Lir.semStep_next.mpr (Lir.step_call hF hcp.hB hpos hs hargs hent)) (.refl _)
                  (Lir.semStep_next.mpr (Lir.step_call hF' hblk hinPosLt (hstmt2'.trans hs) (hargsEq.symm.trans hargs) hent₂))
                  (.refl _) (by simp)
                  ⟨rfl, rfl, .cons hfrC (.cons (.source hlt hfn hF hcpNext hagree rfl) hrest), fun _ _ h => by cases h; exact hdstC⟩
        | some site =>
          have hcs := classify_eq_some hcls
          cases site with
          | inc dst x => obtain ⟨wLit, hstmt⟩ := hcs; exact step_inc_site hr hlt hfn hF hcp hagree hdst₂ hpos hstmt hcls hrest
          | dec dst x => exact step_dec_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
          | alloc dst idx lay cls args =>
            obtain ⟨c, hc, hlay, hclsOpt, hlen, hok, hnoDst, hstmt⟩ := hcs
            exact step_alloc_site hr hlt hfn hF hcp hagree hdst₂ hpos hc hlay hclsOpt hok hlen hnoDst hstmt hcls hrest
          | arrEmpty dst cap => exact step_arrEmpty_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
          | arrSize dst arr => exact step_arrSize_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
          | arrGet dst arr idx k => exact step_arrGet_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
          | arrSet dst arr idx val k =>
            cases k with
            | boxed => exact step_arrSet_boxed hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
            | packed pw => exact step_arrSet_packed hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
          | arrPush dst arr val k => exact step_arrPush_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
          | arrSetUniq dst arr idx val k =>
            cases k with
            | boxed => exact step_arrSetUniq_boxed hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
            | packed pw => exact step_arrSetUniq_packed hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
          | arrEnsureUniq dst src k => exact step_arrEnsureUniq_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
          | arrPushUniq dst arr val pw => exact step_arrPushUniq_site hr hlt hfn hF hcp hagree hdst₂ hpos hcs hcls hrest
      · obtain ⟨blk, hblk, hlblEnd, hinPosEq, htermEq⟩ := hcp.end_block (Nat.le_of_not_lt hpos)
        have htermLt : termMax B.term 0 < freshBase F := by have := term_le_maxVReg hcp.hB; unfold freshBase; omega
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
          have haEq := hagree.arg_eval haLt; have hbEq := hagree.arg_eval hbLt
          cases ha : a.eval fr₁.env with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha])
          | some va =>
            cases hb : b'.eval fr₁.env with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb])
            | some vb =>
              have hyesLt := (edge_lt_of_chain (Nat.lt_of_le_of_lt (le_edgeMax no _) htermLt)).1
              have hnoLt := (edge_lt_of_chain htermLt).1
              by_cases hc : c.holds w va vb
              · exact takeEdge_match hlt hfn hF hcp.hB hlblEnd hagree hdsts hdst0 hyesLt
                  (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb, hc])
                  (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [← haEq, ha, ← hbEq, hb, hc]) hrest
              · exact takeEdge_match hlt hfn hF hcp.hB hlblEnd hagree hdsts hdst0 hnoLt
                  (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb, hc])
                  (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [← haEq, ha, ← hbEq, hb, hc]) hrest
        | brOvf op x a b' ok ovf =>
          rw [ht] at htermLt
          have haLt : argMax a 0 < freshBase F := by
            have h1 : argMax a 0 ≤ argMax a (max 0 x) := by cases a <;> simp [argMax] <;> omega
            exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans (le_argMax b' _) (Nat.le_trans (le_edgeMax ok _) (le_edgeMax ovf _)))) htermLt
          have hbLt : argMax b' 0 < freshBase F := by
            have h1 : argMax b' 0 ≤ argMax b' (argMax a (max 0 x)) := by cases b' <;> simp [argMax] <;> omega
            exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans (le_edgeMax ok _) (le_edgeMax ovf _))) htermLt
          have haEq := hagree.arg_eval haLt; have hbEq := hagree.arg_eval hbLt
          cases ha : a.eval fr₁.env with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha])
          | some va =>
            cases hb : b'.eval fr₁.env with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, ha, hb])
            | some vb =>
              have hokLt := (edge_lt_of_chain (Nat.lt_of_le_of_lt (le_edgeMax ovf _) htermLt)).1
              have hovfLt := (edge_lt_of_chain htermLt).1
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
          have hargsEq := hagree.evalArgs_eq htermLt
          cases hargs : Lir.evalArgs fr₁.env as with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs])
          | some vs =>
            exact finish_ret_step (hr := hr) (vs := vs)
              (by unfold Lir.step; simp only [hF, hcp.hB, hpos, ↓reduceDIte, ht, hargs]; try rfl)
              (by change Lir.step inl _ = _; rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp only [← hargsEq, hargs]; try rfl) hrest
        | tail g as =>
          rw [ht] at htermLt
          have hargsEq := hagree.evalArgs_eq htermLt
          cases hargs : Lir.evalArgs fr₁.env as with
          | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs])
          | some vs =>
            obtain ⟨heFwd, _⟩ := enter_rel l raw (g := g) (vs := vs)
            cases hent : Lir.enter raw g vs with
            | none => exact .rawStuck (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs, hent])
            | some callee₁ =>
              obtain ⟨callee₂, hent₂, hfrC, hdstC⟩ := heFwd callee₁ hent
              have hent₂' : Lir.enter inl g vs = some callee₂ := hent₂
              have hs₁ : Lir.semStep raw { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } =
                  .next { mem := mem₁, ctx := ctx₁, stack := callee₁ :: rest₁ } true :=
                Lir.semStep_next.mpr (by unfold Lir.step; simp [hF, hcp.hB, hpos, ht, hargs, hent])
              have hs₂ : Lir.semStep inl { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } =
                  .next { mem := mem₁, ctx := ctx₁, stack := callee₂ :: rest₂ } true :=
                Lir.semStep_next.mpr (by rw [Lir.step_term hF' hblk hinPosEq, htermEq, ht, relabelTerm]; simp [← hargsEq, hargs, hent₂'])
              exact .sync hs₁ (.refl _) hs₂ (.refl _) (by simp)
                ⟨rfl, rfl, .cons hfrC hrest, fun _ _ h => by cases h; exact hdstC⟩
        | fail r =>
          exact .sameFinal (r := .resource r)
            (by rw [Lir.semStep]; unfold Lir.step; simp [hF, hcp.hB, hpos, ht]; exact .fail)
            (by rw [Lir.semStep, Lir.step_fail hF' hblk hinPosEq (by rw [htermEq, ht]; try rfl)]; exact .fail)
        | trap =>
          exact .sameFinal (r := .trap)
            (by rw [Lir.semStep]; unfold Lir.step; simp [hF, hcp.hB, hpos, ht]; exact .trap)
            (by rw [Lir.semStep, Lir.step_trap hF' hblk hinPosEq (by rw [htermEq, ht]; try rfl)]; exact .trap)

/-! ## Section 8: Forward/Backward Clocked Runs & Top-Level `inlineCoreProgram_sim` -/

private theorem forward_run {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw) :
    ∀ fuel k s₁ s₂ r, StateRel l raw s₁ s₂ →
      Sem.runClocked (Lir.semStep raw) fuel k s₁ = r →
      r ≠ .timeout → r ≠ .stuck →
      ∃ k' r₂, Sem.Reaches (Lir.semStep (inlineCoreProgram l raw)) s₂ k' r₂ ∧ Sem.Result.Refines Eq r r₂ := by
  intro fuel; induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro k s₁ s₂ r hrel hrun hnt hns
    have hr1 : Sem.Reaches (Lir.semStep raw) s₁ k r := Sem.runClocked_sound hrun hnt
    cases step_match hr hrel with
    | rawStuck hst => exact absurd (hr1.det (.final (by rw [Lir.semStep, hst]; exact .stuck))) hns
    | @rawStuckWithin c₁ _ hst =>
      exact absurd ((hr1.mono hnt (Nat.le_max_left k c₁)).det (hst.mono (by simp) (Nat.le_max_right k c₁))) hns
    | sameFinal hf₁ hf₂ =>
      have heq : r = _ := hr1.det (.final hf₁); subst heq
      exact ⟨0, _, .final hf₂, Sem.Result.Refines.refl (fun _ => rfl)⟩
    | @sameOom c₁ c₂ _ hoom₁ hoom₂ =>
      have heq := (hr1.mono hnt (Nat.le_max_left k c₁)).det (hoom₁.mono (by simp) (Nat.le_max_right k c₁))
      subst heq; exact ⟨c₂, .resource .heap, hoom₂, .resource .heap⟩
    | @sameTrap c₁ _ htrap₁ htrap₂ =>
      have heq := (hr1.mono hnt (Nat.le_max_left k c₁)).det (htrap₁.mono (by simp) (Nat.le_max_right k c₁))
      subst heq; exact ⟨0, .trap, htrap₂, .trap⟩
    | sync hs₁ hstar₁ hs₂ hstar₂ _ hrel' =>
      obtain ⟨fuel', k', hflt, _, hrun'⟩ := runClocked_star_inv_lt hs₁ hstar₁ hrun hnt
      obtain ⟨k₂, r₂, hreach₂, href⟩ := ih fuel' hflt k' _ _ r hrel' hrun' hnt hns
      exact ⟨_, r₂, reaches_of_star_reaches (Sem.Star.head hs₂ hstar₂) hreach₂, href⟩

private theorem backward_run {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw) :
    ∀ fuel k s₁ s₂ r, StateRel l raw s₁ s₂ →
      Sem.runClocked (Lir.semStep (inlineCoreProgram l raw)) fuel k s₂ = r →
      r ≠ .timeout → (∀ fail, r ≠ .resource fail) →
      ∃ r₁, r₁ ≠ .timeout ∧ Sem.Reaches (Lir.semStep raw) s₁ (k + 4 * fuel) r₁ := by
  intro fuel; induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro k s₁ s₂ r hrel hrun hnt hnr
    have hfuelPos : 1 ≤ fuel := by
      cases fuel with
      | zero => simp [Sem.runClocked] at hrun; exact absurd hrun.symm hnt
      | succ _ => omega
    have hr2 : Sem.Reaches (Lir.semStep (inlineCoreProgram l raw)) s₂ k r := Sem.runClocked_sound hrun hnt
    cases step_match hr hrel with
    | rawStuck hst => exact ⟨.stuck, by simp, .final (by rw [Lir.semStep, hst]; exact .stuck)⟩
    | rawStuckWithin hc hst => exact ⟨.stuck, by simp, hst.mono (by simp) (by omega)⟩
    | sameFinal hf₁ hf₂ => have heq : r = _ := hr2.det (.final hf₂); subst heq; exact ⟨r, hnt, .final hf₁⟩
    | @sameOom c₁ c₂ _ hoom₁ hoom₂ =>
      exact absurd ((hr2.mono hnt (Nat.le_max_left k c₂)).det (hoom₂.mono (by simp) (Nat.le_max_right k c₂))) (hnr .heap)
    | @sameTrap c₁ hc htrap₁ _ => exact ⟨.trap, by simp, htrap₁.mono (by simp) (by omega)⟩
    | @sync s₁' s₂' s₁'' s₂'' b₁ b₂ c₁ c₂ hs₁ hstar₁ hs₂ hstar₂ hchg hrel' =>
      obtain ⟨fuel', k', hflt, hkEq, hrun'⟩ := runClocked_star_inv_lt hs₂ hstar₂ hrun hnt
      obtain ⟨r₁, hr₁nt, hreach₁⟩ := ih fuel' hflt k' s₁'' s₂'' r hrel' hrun' hnt hnr
      exact ⟨r₁, hr₁nt, (reaches_of_star_reaches (Sem.Star.head hs₁ hstar₁) hreach₁).mono hr₁nt
        (by cases b₁ <;> cases b₂ <;> simp at hchg hkEq ⊢ <;> omega)⟩

/-- Clock scaling function for the array-inlined LIR program. -/
def arrInlineClock (p : Lir.Program) (k : Nat) : Nat :=
  let k1 := k + 4 * Lir.fuelFor p k
  k1 + 4 * Lir.fuelFor p k1

/-- Clock scaling function for the lowered array program: `arrInlineClock` after the clock
`FastDecArr.install_sim_clock` needs for the specialised release. -/
def arrLoweredClock (p : Lir.Program) (k : Nat) : Nat :=
  arrInlineClock p (k + 3 * Lir.fuelFor p k)

/-- Entry clock map composing `Nat.succ` with `arrLoweredClock`. -/
def arrInlineEntryClock (p : Lir.Program) (k : Nat) : Nat := Nat.succ (arrLoweredClock p k)

/-- **Main simulation theorem for `inlineCoreProgram l`**. -/
theorem inlineCoreProgram_sim {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word) :
    Sem.Sim Eq (fun k => k + 4 * Lir.fuelFor (inlineCoreProgram l raw) k)
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineCoreProgram l raw) k args mem ctx) := by
  let inl := inlineCoreProgram l raw
  have hmain : inl.main = raw.main := rfl
  obtain ⟨heFwd, heNone⟩ := enter_rel l raw (g := raw.main) (vs := args)
  cases hent : Lir.enter raw raw.main args with
  | none =>
    have hent₂ : Lir.enter inl inl.main args = none := by rw [hmain]; exact heNone.mp hent
    have he1 : ∀ k, Lir.eval raw k args mem ctx = .stuck := fun k => by simp [Lir.eval, Lir.State.initial, hent]
    have he2 : ∀ k, Lir.eval inl k args mem ctx = .stuck := fun k => by simp [Lir.eval, Lir.State.initial, hent₂]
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
    have hrel : StateRel l raw s₁ s₂ := ⟨rfl, rfl, .cons hfr .nil, fun _ _ h => by cases h; exact hdst₁⟩
    exact {
      forward := fun k hk => by
        by_cases hst : Lir.eval raw k args mem ctx = .stuck
        · exact ⟨0, hst ▸ .stuck⟩
        · have hrun : Sem.runClocked (Lir.semStep raw) (Lir.fuelFor raw k) k s₁ = Lir.eval raw k args mem ctx := by
            rw [Lir.eval_eq, hinit₁]
          obtain ⟨k', r₂, hreach₂, href⟩ := forward_run hr (Lir.fuelFor raw k) k s₁ s₂ _ hrel hrun hk hst
          exact ⟨k', hruns₂.eq hreach₂ ▸ href⟩
      timeout := fun k hk => by
        by_cases hto : Lir.eval inl k args mem ctx = .timeout
        · exact .inl hto
        · by_cases hres : ∃ fail, Lir.eval inl k args mem ctx = .resource fail
          · exact .inr hres
          · have hres' : ∀ fail, Lir.eval inl k args mem ctx ≠ .resource fail := fun fail h => hres ⟨fail, h⟩
            have hrun₂ : Sem.runClocked (Lir.semStep inl) (Lir.fuelFor inl k) k s₂ = Lir.eval inl k args mem ctx := by
              rw [Lir.eval_eq, hinit₂]
            obtain ⟨r₁, hr₁nt, hreach₁⟩ := backward_run hr (Lir.fuelFor inl k) k s₁ s₂ _ hrel hrun₂ hto hres'
            exact absurd (hreach₁.det (hk ▸ hruns₁ (k + 4 * Lir.fuelFor inl k))) hr₁nt }

/-- Clock-weakened form of `inlineCoreProgram_sim` for any upper bound `f`. -/
theorem inlineCoreProgram_sim_clock {l : Layout} {raw : Lir.Program} (hr : ArrRuntimeFuncs l raw)
    (args : List Lir.Word) (mem : X86.Memory) (ctx : Lir.Word)
    {f : Nat → Nat} (hf : ∀ k, k + 4 * Lir.fuelFor (inlineCoreProgram l raw) k ≤ f k) :
    Sem.Sim Eq f
      (fun k => Lir.eval raw k args mem ctx)
      (fun k => Lir.eval (inlineCoreProgram l raw) k args mem ctx) :=
  let hsim := inlineCoreProgram_sim hr args mem ctx
  { forward := hsim.forward
    timeout := fun k hk => by
      apply hsim.timeout k
      by_cases h0 : Lir.eval raw (k + 4 * Lir.fuelFor (inlineCoreProgram l raw) k) args mem ctx = .timeout
      · exact h0
      · have heq := Lir.eval_mono raw args mem ctx (hf k) h0
        dsimp only at heq; rw [hk] at heq; exact absurd heq.symm h0 }

end IxCC.Cfg.Rc.ArrayInline
