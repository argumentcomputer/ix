import IxCC.Cfg.Rc.Proof.Array.CellsRcResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcUnique
import IxCC.Cfg.Rc.Proof.Array.CellsCtlResult
import IxCC.Cfg.Rc.Proof.Array.CellsAdmissionFacts

/-! # `ensureUnique` in the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_ensureUnique_result`: in the consumed program an `ensureUnique dst src` is the call
`.bind dst (.fir (.call (ensureUniqId l k) [.var src]))` of the `ensureUnique` wrapper at the
array kind `k` of `src` (`ArrayNative.consume`), whose operand and result registers are tagged.
The call step is `cells_ensureUniq_arrK_step`, at any kind, over `cells_uniqCall_step` and
`arr_wrapEnsureUniq_spec`; the model's step is `Own.Plain.ensureUnique_step`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Shapes above an array -/

/-- A shape at or above an array shape: anything, or an array. -/
def AboveArr (σ : Shape.Shape) : Prop :=
  σ = .any ∨ ∃ e n, σ = .arr e n

theorem AboveArr.le {σ τ : Shape.Shape} (h : AboveArr σ) (hle : σ.le τ = true) : AboveArr τ := by
  rcases h with rfl | ⟨e, n, rfl⟩
  · cases τ <;> simp_all [Shape.Shape.le, AboveArr]
  · cases τ <;> simp_all [Shape.Shape.le, AboveArr]

theorem AboveArr.not_natLt {σ : Shape.Shape} (h : AboveArr σ) (b : Nat) :
    σ.le (.natLt b) = false := by
  rcases h with rfl | ⟨e, n, rfl⟩ <;> simp [Shape.Shape.le]

/-- A register whose certified shape is at or above an array shape has no raw width. -/
theorem cells_aboveArr_tagged {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow}
    (facts : CellsFunFacts F bodies P pairs slow) {f x : Nat}
    (h : AboveArr (((cellsArrL F).cert.fn f).var x)) :
    (cellsTablesOf F P pairs slow).varWidth f x = none := by
  rw [cellsTablesOf_varWidth]
  cases hw : (cellsL F P).varWidth f x with
  | none => rfl
  | some w =>
    have hk := facts.keepsVar f x w hw
    simp only [NatCells.keepsRaw, h.not_natLt, Bool.false_and, Bool.false_eq_true] at hk

/-! ## The context -/

private theorem eu_setImm_avail_ne {Γ : Ctx} {x z : Fir.Var} (hne : z ≠ x)
    (hz : (Γ.setImm x).avail z = true) : Γ.avail z = true := by
  simp only [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImm, Own.Plain.Ctx.isImm,
    Own.Plain.Ctx.tokens, Own.Plain.Ctx.borrowed, Own.Plain.Ctx.isPbrw,
    Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.getD, Src.NatMap.get?_insert,
    Src.NatMap.get?_erase, hne, ↓reduceIte] at hz ⊢
  exact hz

/-- What `Ctx.ensureUnique` keeps: `src` was available, and every other register available after
it was available before. -/
theorem rcCtx_ensureUnique_avail_sub {Γ Γ' : Ctx} {dst src : Fir.Var}
    (hepoch : ∀ y e, Γ.brw.get? y = some e → e ≤ Γ.epoch)
    (h : Γ.ensureUnique dst src = .ok Γ') :
    (Γ.avail src = true) ∧ (∀ z, z ≠ dst → Γ'.avail z = true → Γ.avail z = true) := by
  unfold Own.Plain.Ctx.ensureUnique at h
  cases hk : Γ.known dst with
  | true =>
    simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at h; cases h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : Γ.isImm src with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      refine ⟨by simp [Own.Plain.Ctx.avail_eq, hi], fun z hne hz => ?_⟩
      split at hz
      · exact eu_setImm_avail_ne hne hz
      · exact eu_setImm_avail_ne hne hz
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; subst h
        have hw := Own.Plain.Ctx.take_weaker ht
        have he1 : ∀ y e, Γ₁.brw.get? y = some e → e ≤ Γ₁.epoch := by
          rw [hw.brw, hw.epoch]; exact hepoch
        refine ⟨rcCtx_take_avail ht, fun z hne hz =>
          hw.avail (rcCtx_release_avail_sub he1 (rcCtx_addOwn_avail_ne hne hz))⟩

/-- `dst` is available after `Ctx.ensureUnique dst src`. -/
theorem rcCtx_ensureUnique_avail_self {Γ Γ' : Ctx} {dst src : Fir.Var}
    (h : Γ.ensureUnique dst src = .ok Γ') : Γ'.avail dst = true := by
  unfold Own.Plain.Ctx.ensureUnique at h
  cases hk : Γ.known dst with
  | true =>
    simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at h; cases h
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : Γ.isImm src with
    | true =>
      simp only [hi, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      split <;> simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.setImmUniq, Own.Plain.Ctx.setImm,
        Own.Plain.Ctx.isImm, Src.NatMap.contains, Src.NatSet.insert, Src.NatMap.get?_insert_self]
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at h
      | ok Γ₁ =>
        simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h; subst h
        simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.addUniqOwn, Own.Plain.Ctx.addOwn,
          Own.Plain.Ctx.tokens, Src.NatMap.getD, Src.NatMap.get?_insert_self]

/-! ## The marker and its consumed form -/

/-- The consumed form of an `ensureUnique` marker, in either mode: the call of the wrapper at the
array kind of `src`, which is an array register of `dst`'s kind. -/
theorem cellsConsume_ensureUnique {P : Program} {l : Layout} {L : Raw.ArrLayout}
    {f dst src : Nat} {out : Cfg.Instr} {uniqSets : ArrayUniq.ProgramUniqSets}
    {allowReuse natCells : Bool}
    (hc : ArrayNative.consume P l L f (ensureUniqMarker P.base.size dst src) uniqSets allowReuse
      natCells = .ok out) :
    ArrayUniq.isArrVar L f src = true ∧ L.arrKind f dst = L.arrKind f src ∧
    out = .bind dst (.fir (.call (ArrayUniq.ensureUniqId l (L.arrKind f src)) [.var src])) := by
  have hnotRes : reserved P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, reserved]
  have hnotRu : isReuseOp P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, isReuseOp]
  have hEu : isEnsureUniqOp P.base.size (ensureUniqMarker P.base.size dst src) = true := by
    simp [ensureUniqMarker, isEnsureUniqOp]
  have hDec : decodeEnsureUniq P.base.size (ensureUniqMarker P.base.size dst src) =
      some (dst, src) := by
    simp [ensureUniqMarker, decodeEnsureUniq]
  simp only [ArrayNative.consume, hnotRes, hnotRu, hEu, hDec, Bool.false_eq_true,
    ↓reduceIte] at hc
  by_cases hcond : (ArrayUniq.isArrVar L f src && (L.arrKind f dst == L.arrKind f src)) = true
  · simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨hcond.1, hcond.2, hc.symm⟩
  · simp [hcond, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

/-- The frame at an `ensureUnique`: its rest starts with the marker, and binding `dst` to any value
lays the frame out for the code that follows. -/
theorem cells_ensureUnique_continuation {F : Fir.Program} {P : Program} {fr : Cfg.Frame}
    {ρ : Own.Env} {saved : List Own.Plain.JEntry} {dst src : Fir.Var} {k : Own.Plain.Code}
    {rslots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.ensureUnique dst src k) rslots) :
    ∃ rest, fr.rest = ensureUniqMarker P.base.size dst src :: rest ∧
      ∀ v, At F P { fr with rest, env := fr.env.insert dst v } (ρ.insert dst v) saved k
        rslots := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, cursor,
    env, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [names, Bool.and_eq_true, decide_eq_true_eq] at scopedNames
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  change reuseCtorsOk F.ctors k = true at rc
  change Cfg.Proof.Impl fd.block? fr.fn scope fr.blk params
    (ensureUniqMarker P.base.size dst src :: acc) next
    (skeleton P.base.size first k F.ctors slotBase) at layout
  change fr.rest = ensureUniqMarker P.base.size dst src ::
    Cfg.Proof.spine (skeleton P.base.size first k F.ctors slotBase) at cursor
  refine ⟨_, cursor, fun v => ?_⟩
  refine ⟨fd, scope, params, ensureUniqMarker P.base.size dst src :: acc, next, first, dst + 1,
    slotBase, lookup, range, layout, rfl, Cfg.Proof.Sub.insert env dst v, ?_, ⟨vb.1, loSlot.2⟩,
    slotSub.insert_var vb.1 v, scopedNames.2, vb.2, rc, ?_⟩
  · intro y value hy
    by_cases eq : y = dst
    · subst y; exact Nat.lt_succ_self dst
    · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
      exact Nat.lt_of_lt_of_le (below y value hy) (by omega)
  · apply (joins.agree ?_).mono (show lo ≤ dst + 1 by omega)
    intro y hy
    exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ dst)

/-- The destination of an `ensureUnique` is below the frame bound `funcFirst`. -/
theorem checked_ensureUniq_realN {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {nc : Bool}
    (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry}
    {dst src : Fir.Var} {k : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (before : At F P source ρ saved (.ensureUnique dst src k) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction) :
    dst < funcFirst bodies source.fn sourceFunction := by
  obtain ⟨fd, scope, params, acc, next, first, lo, slotBase, lookup, range, layout, _,
    _, _, _, _, _, _, _, _⟩ := before
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
  have bound := functionBounds_block
    (checked_source_boundsN checked range sourceLookup lookup) blockLookup
  have member : ensureUniqMarker P.base.size dst src ∈
      acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.ensureUnique dst src k) F.ctors slotBase) := by
    simp [skeleton, ensureUniqMarker, Cfg.Proof.spine]
  have hbi := List.all_eq_true.mp bound.2.1 _ member
  have hnr : reserved P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, reserved]
  have hnru : isReuseOp P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, isReuseOp]
  have heu : isEnsureUniqOp P.base.size (ensureUniqMarker P.base.size dst src) = true := by
    simp [ensureUniqMarker, isEnsureUniqOp]
  simp only [instrBound, hnr, hnru, heu, Bool.false_eq_true, ↓reduceIte] at hbi
  simp only [decodeEnsureUniq, ensureUniqMarker, beq_self_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at hbi
  exact hbi.1

/-! ## The wrapper's call -/

/-- No consumed function has an id from `P.base.size` on. -/
theorem cellsConsumed_fun_none {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse natCells = .ok pairs) {g : Nat}
    (hg : P.base.size ≤ g) : (consumed P pairs).fun? g = none := by
  have hkeys := cellsConsumeAll_keys h
  have hnd : (pairs.map Prod.fst).Nodup := by rw [hkeys]; exact List.nodup_range
  have hnm : g ∉ pairs.map Prod.fst := by
    rw [hkeys, List.mem_range]; omega
  exact (Src.NatMap.get?_foldl_insert (fun _ _ => rfl) pairs .leaf hnd).1 g hnm

/-- The `ensureUnique` wrappers are not packed element reads. -/
theorem isPackedGet_ensureUniqId (l : Layout) (k : ElemKind) :
    WordDefs.isPackedGet l (ArrayUniq.ensureUniqId l k) = false := by
  have hk := ArrayUniq.elemKindIndex_lt k
  cases h : WordDefs.isPackedGet l (ArrayUniq.ensureUniqId l k) with
  | false => rfl
  | true =>
    simp only [WordDefs.isPackedGet, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at h
    simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
      Option.some.injEq, ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase,
      ArrayNative.arrBase, ArrayNative.packedKindIndex, ArrayUniq.ensureUniqId,
      ArrayUniq.ensureUniqBase] at h
    omega

/-- **The destination of an `ensureUnique` wrapper's call is not word-defined**: a member is bound
by a call only of a function in `W.rets`, which is a consumed function, or of a packed element
read's wrapper. -/
theorem cells_ensureUniq_notWord {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (facts : CellsFunFacts F bodies P pairs slow) {f : Nat} {fd : Cfg.Fun}
    (hf : f < P.base.size) (lookup : (consumed P pairs).fun? f = some fd)
    {b : Cfg.Block} (hb : b ∈ fd.blocks) {dst src : Nat} {k : ElemKind}
    (hi : Cfg.Instr.bind dst (.fir (.call (ArrayUniq.ensureUniqId (layoutOf P) k) [.var src])) ∈
      b.body) :
    (cellsW F P).mem f dst = false := by
  cases hm : (cellsW F P).mem f dst with
  | false => rfl
  | true =>
    exfalso
    have hF := facts.funOk f fd hf lookup
    rcases NatCells.WordLits.wordRhs_call (hF.bind b hb dst _ hi hm) with hr | hp
    · have hs := (NatCells.WordLits.checkWordDefs_sound adm.wordDefs.1).rets _ hr
      have hge : P.base.size ≤ ArrayUniq.ensureUniqId (layoutOf P) k := by
        cases k with
        | boxed =>
          simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
            Layout.init, Layout.incProc, layoutOf, Lir.FunId]
          omega
        | packed pw =>
          cases pw <;> simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase,
            ArrayUniq.elemKindIndex, Layout.init, Layout.incProc, layoutOf, Lir.FunId] <;> omega
      rw [cellsConsumed_fun_none adm.consuming hge] at hs
      cases hs
    · rw [isPackedGet_ensureUniqId] at hp
      cases hp

/-- **`ensureUnique` on an array of kind `k` at `Heap true`** (`cells_ensureUniq_arr_step` at any
kind). The call `.bind dst (.fir (.call g [.var x]))` of the `ensureUnique` wrapper of kind `k`
on a register holding an array binds `dst` to the model's result `res` of `evalEnsureUnique`
(`heval`). The result keeps the array's kind, and the cursor and the register relation move past
the call. Otherwise the run stops with `.heap`. -/
theorem cells_ensureUniq_arrK_step {R : Rt.NatCells.CellTables}
    {P : Cfg.Program} {lp : Lir.Program} {W : WordDefs.WordDefs} {source : Cfg.Frame}
    {target : Lir.Frame} {fd : Cfg.Fun} (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target) {dst x g : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind dst (.fir (.call g [.var x])) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn g [.var x] = false)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (tagged : R.varWidth source.fn x = none) (dstTagged : R.varWidth source.fn dst = none)
    {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll) {k : ElemKind}
    (hwrap : lp.funcs[g]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t k))
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (notWord : W.mem source.fn dst = false)
    (hnotSize : R.wrapSizeId ≠ some g)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    {fs : List Own.RVal} (has : value.asArr H = some fs)
    (hc0 : ∀ c, value = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat} {ctx base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (hkA : ∀ l, value = .loc l → Rt.Rc.Array.LiveArrKind addresses mem l k)
    {res : Own.RVal} {H' : Own.Heap true}
    (heval : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 value) H 0 = .ok (res, H'))
    (bounded : Own.Plain.EnvBounded H.size source.env)
    (ready : UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [value]) ctx
      base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    {bound : Nat} (env : CellsEnvRel R W fd addresses bound source target.env)
    (hdst : dst < bound) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ (addresses' : AddressMap) (mem' : X86.Memory) (bump' : Lir.Word) (slots' : List Slot)
        (lists' : Nat → List Lir.Word) (cost : Nat) (after : Lir.Frame),
      after.dsts = [] ∧
      UnifiedAllocatorReady H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [res]) ctx base
        bump' limit slots' lists' ∧
      (∀ l, l < H.size → addresses' l = addresses l) ∧
      ArrKindsPreserved H H' addresses addresses' mem mem' ∧
      (∀ l, res = .loc l → Rt.Rc.Array.LiveArrKind addresses' mem' l k) ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert dst res } after ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := tail, env := source.env.insert dst res } after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  rcases cells_uniqCall_step lookup cursor head hnoElide hparams hret tagged dstTagged hwrap rfl
      hdefs
      notWord hnotSize frameLookup bounded env hdst running callers
      (fun r H'' a' m' => r = res ∧ H'' = H' ∧
        ∀ l, r = .loc l → Rt.Rc.Array.LiveArrKind a' m' l k)
      (fun w hvw => by
        obtain ⟨wObj, entryEnv, hfnW, hbind, hout⟩ :=
          arr_wrapEnsureUniq_spec hok hwrap ready hHok hc0 (fun _ => Nat.le_add_left _ _) hvw
            has hkA heval
        rw [hwrap] at hfnW
        cases hfnW
        have henv : entryEnv = ({} : Lir.Env).insert 0 w := by
          have h2 : Lir.bindParams {}
              (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t k).params [w] =
              some (({} : Lir.Env).insert 0 w) := by
            simp [Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc, Cfg.Rc.ArrayUniq.wrapEnsureUniq,
              Lir.bindParams]
          exact Option.some.inj (hbind.symm.trans h2)
        subst henv
        rcases hout with
          ⟨resW, mem', bump', addresses', slots', lists', charges, hret1, ready', -, hres,
            hkeep, kinds, hresK, -, -⟩ | hfail
        · have hext : (fun l' => (ext l' + Own.Rc.refsIn l' [value]) - Own.Rc.refsIn l' [value] +
                Own.Rc.refsIn l' [res]) = (fun k => ext k + Own.Rc.refsIn k [res]) :=
            funext fun l' => by omega
          exact .inl ⟨resW, mem', H', addresses', res, bump', slots', lists', charges, hret1,
            ready'.congr_external hext, hres, ⟨rfl, rfl, hresK⟩, hkeep, kinds⟩
        · exact .inr hfail) with
    ⟨H'', addresses', r, mem', bump', slots', lists', cost, after, hd, ⟨rfl, rfl, hresK⟩, ready',
      hkeep, kinds, star, cur, rel⟩ | hfail
  · exact .inl ⟨addresses', mem', bump', slots', lists', cost, after, hd, ready', hkeep, kinds,
      hresK, star, cur, rel⟩
  · exact .inr hfail


/-! ## The model's `ensureUnique` -/

/-- **The two outcomes of `evalEnsureUnique`**: the operand itself, on the heap unchanged; or, on
a cell of body `bd`, a fresh copy of `bd` after incrementing its fields, with one reference to
the old cell released. -/
theorem evalEnsureUnique_cases {H H' : Own.Heap true} {ρ : Own.Env} {src : Fir.Var}
    {a res : Own.RVal} (hg : ρ.get? src = some a)
    (h : Own.Plain.evalEnsureUnique ρ H src = .ok (res, H')) :
    (res = a ∧ H' = H) ∨
    ∃ l rc m bd H₁, a = .loc l ∧ H.cell? l = some (.live rc m bd) ∧
      Own.Plain.incList H bd.fields = some H₁ ∧
      Own.Rc.dropAll (H₁.alloc .rc bd).2 [.loc l] = some H' ∧ res = (H₁.alloc .rc bd).1 := by
  unfold Own.Plain.evalEnsureUnique at h
  rw [hg] at h
  cases a with
  | lit _ | ctor0 _ | erased =>
    simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at h
    exact .inl ⟨h.1.symm, h.2.symm⟩
  | loc l =>
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live rc m b =>
        by_cases hu : rc = 1 ∧ m = .dyn
        · obtain ⟨rfl, rfl⟩ := hu
          simp only [hc, Sem.Result.ok.injEq, Prod.mk.injEq] at h
          exact .inl ⟨h.1.symm, h.2.symm⟩
        · have hcl : Own.Plain.evalClone H l b = .ok (res, H') := by
            simp only [hc] at h
            cases rc with
            | zero => exact h
            | succ r' => cases r' with
              | zero => cases m with | dyn => exact absurd ⟨rfl, rfl⟩ hu | static => exact h
              | succ _ => exact h
          rw [Own.Plain.evalClone_eq] at hcl
          cases hi : Own.Plain.incList H b.fields with
          | none => simp [hi] at hcl
          | some H₁ =>
            simp only [hi] at hcl
            cases hd : Own.Rc.dropAll (H₁.alloc .rc b).2 [.loc l] with
            | none => simp [hd, Sem.Result.ofOption] at hcl
            | some H₃ =>
              simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                Prod.mk.injEq] at hcl
              obtain ⟨rfl, rfl⟩ := hcl
              exact .inr ⟨l, rc, m, b, H₁, rfl, hc, hi, hd, rfl⟩

/-- An array operand is compatible with the tables: the empty array is `arrInfo 0`. -/
theorem arrValueCtorOk_of_asArr {tables : RTables} {a : Own.RVal} {H : Own.Heap true}
    {fs : List Own.RVal} (has : a.asArr H = some fs)
    (hc0 : ∀ c, a = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0) :
    ArrValueCtorOk tables a := by
  cases a with
  | ctor0 c =>
    have hk : c.key = .arr := by
      simp only [Own.RVal.asArr] at has
      split at has
      · assumption
      · cases has
    exact .inr (hc0 c rfl hk)
  | lit _ | loc _ | erased => trivial

/-- `evalEnsureUnique` keeps the heap compatible with the tables, and its result is. -/
theorem ensureUnique_ctorOk {tables : RTables} {H H' : Own.Heap true} {a res : Own.RVal}
    (hc : ArrHeapCtorOk tables H) (haOk : ArrValueCtorOk tables a)
    (heval : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 a) H 0 = .ok (res, H')) :
    ArrHeapCtorOk tables H' ∧ ArrValueCtorOk tables res := by
  rcases evalEnsureUnique_cases (Src.NatMap.get?_insert_self ..) heval with
    ⟨rfl, rfl⟩ | ⟨l, rc, m, bd, H₁, rfl, hcl, hi, hd, rfl⟩
  · exact ⟨hc, haOk⟩
  · exact ⟨((hc.incList hi).alloc (hc l rc m bd hcl)).dropAll _ _ hd, by
      rw [Own.Proof.alloc_fst]; trivial⟩

/-- **The result of `evalEnsureUnique` on an array keeps the array's representation**: the
operand itself, carried across the run, or the fresh copy at `H.size`, which records the array's
kind (`hresK`) and holds the old cell's fields. -/
theorem ensureUnique_resRep {cert : Fir.Shape.ShapeCert} {H H' : Own.Heap true}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {ext : Nat → Nat}
    {ctx base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H) (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlb : LiveBack H H') {e : Shape.Shape} {len : Option Nat} {a res : Own.RVal}
    (hrep : RawW.ValRepOk cert (arrRepModel H addresses mem) (.arr e len) a)
    (hbnd : Own.Plain.Bounded H.size a)
    (heval : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 a) H 0 = .ok (res, H'))
    (hden : ∃ w, Own.Proof.Den H' res w)
    (hresK : ∀ l, res = .loc l →
      LiveArrKind addresses' mem' l (Cfg.Rc.Raw.shapeElemKindToRt e.elemKind)) :
    RawW.ValRepOk cert (arrRepModel H' addresses' mem') (.arr e len) res := by
  rcases evalEnsureUnique_cases (Src.NatMap.get?_insert_self ..) heval with
    ⟨rfl, rfl⟩ | ⟨l, rc, m, bd, H₁, rfl, hcl, hi, hd, rfl⟩
  · exact ValRepOk_preserve ready hHok hak hlb.2 hrep hden hbnd
  · cases hrep with | @arr _ _ _ _ xs0 hAsArr hKMatch hElemsRep =>
    have hsz1 : H₁.size = H.size := incList_size hi
    have hresL : (H₁.alloc .rc bd).1 = .loc H.size := by rw [Own.Proof.alloc_fst, hsz1]
    rw [hresL]
    rw [hresL] at hden hresK
    obtain ⟨wd, hdenRes⟩ := hden
    have hcellNew2 : (H₁.alloc .rc bd).2.cell? H.size = some (.live 1 .dyn bd) := by
      rw [← hsz1]; exact Own.Proof.alloc_cell .rc H₁ bd
    have hresK' := hresK H.size rfl
    have ⟨hbdCtor, hxsEq⟩ : bd.ctor = Fir.arrInfo bd.fields.length ∧ xs0 = bd.fields := by
      simp only [arrRepModel, hcl] at hAsArr
      split at hAsArr
      · rename_i hct
        simp only [Option.some.injEq, Prod.mk.injEq] at hAsArr
        exact ⟨beq_iff_eq.mp hct, hAsArr.2.symm⟩
      · cases hAsArr
    obtain ⟨r3, m3, bd3, hcell3, hbr⟩ := Own.Proof.den_locN hdenRes
    have hbd3Eq : bd3 = bd ∧ m3 = .dyn := by
      obtain ⟨r2, hc2⟩ := (LiveBack.of_dropAll (H₁.alloc .rc bd).2 [.loc l] hd).2
        H.size r3 m3 bd3 (Own.Proof.cell?_some hcellNew2) hcell3
      rw [hcellNew2] at hc2; cases hc2; exact ⟨rfl, rfl⟩
    obtain ⟨hbd3, hm3⟩ := hbd3Eq; subst bd3; subst m3
    have hnat : Own.natCellAt true .dyn bd = none :=
      Own.natCellAt_of_ctor_ne (by rw [hbdCtor]; simp [Fir.arrInfo, Own.natInfo])
    obtain ⟨ws3, hds3⟩ : ∃ ws, Own.toFirList H' H'.size bd.fields = some ws := by
      rcases hbr with ⟨n, hn, -⟩ | ⟨-, ws, -, hws⟩
      · rw [hnat] at hn; cases hn
      · exact ⟨ws, hws⟩
    have hdenField : ∀ u ∈ bd.fields, ∃ w, Own.Proof.Den H' u w := by
      have haux : ∀ (as : List Own.RVal) (bs : List Fir.Val),
          Own.toFirList H' H'.size as = some bs → ∀ u ∈ as, ∃ w, Own.Proof.Den H' u w := by
        intro as
        induction as with
        | nil => intro _ _ _ hm; cases hm
        | cons a as' ih =>
          intro bs h
          simp only [Own.toFirList] at h
          cases ha : Own.toFir H' H'.size a with
          | none => simp [ha] at h
          | some w =>
            cases has' : Own.toFirList H' H'.size as' with
            | none => simp [ha, has'] at h
            | some ws' =>
              intro u hm; rcases List.mem_cons.mp hm with rfl | hm'
              · exact ⟨w, Own.Proof.toFir_ext (Own.Proof.Ext.refl H') (Nat.le_succ _) ha⟩
              · exact ih ws' has' u hm'
      exact haux bd.fields ws3 hds3
    have hElems3 : ∀ u ∈ bd.fields,
        RawW.ValRepOk cert (arrRepModel H' addresses' mem') e u := by
      intro u huMem
      have huRep : RawW.ValRepOk cert (arrRepModel H addresses mem) e u :=
        hElemsRep u (hxsEq ▸ huMem)
      have huBnd : Own.Plain.Bounded H.size u := by
        cases huEq : u with
        | lit _ | ctor0 _ | erased => trivial
        | loc ch =>
          rw [huEq] at huMem
          have := (hHok l rc m bd hcl).2.2.2.2 ch huMem
          have hll : l < H.size := Own.Proof.cell?_some hcl
          show ch < H.size; omega
      exact ValRepOk_preserve ready hHok hak hlb.2 huRep (hdenField u huMem) huBnd
    have hcellK : cellShapeElemKind addresses' mem' H.size = e.elemKind := by
      rw [cellShapeElemKind_of_liveArrKind hresK']
      cases e.elemKind with
      | boxed => rfl
      | packed w => cases w <;> rfl
    refine .arr (k := some (cellShapeElemKind addresses' mem' H.size)) (xs := bd.fields)
      ?_ (fun k' hk' => by cases hk'; exact hcellK) hElems3
    simp only [arrRepModel, hcell3, hbdCtor, beq_self_eq_true, ↓reduceIte]

/-- **The packed-literal clause across `evalEnsureUnique` on an array of kind `k`**: an old cell
keeps its kind and body; the fresh copy records `k` and holds the old cell's body. -/
theorem PackedLitsAt.of_ensureUnique {H H' : Own.Heap true} {addresses addresses' : AddressMap}
    {mem mem' : X86.Memory} {ext : Nat → Nat} {ctx base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word} {a res : Own.RVal} {k : ElemKind}
    (hp : PackedLitsAt H addresses mem)
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem') (hlb : LiveBack H H')
    (heval : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 a) H 0 = .ok (res, H'))
    (hkA : ∀ l, a = .loc l → LiveArrKind addresses mem l k)
    (hresK : ∀ l, res = .loc l → LiveArrKind addresses' mem' l k) :
    PackedLitsAt H' addresses' mem' := by
  intro ℓ w rc m b hc harr hkind
  by_cases hlt : ℓ < H.size
  · obtain ⟨r0, h0⟩ := hlb.2 ℓ rc m b hlt hc
    obtain ⟨k0, hk0⟩ := liveArrKind_of_ready ready h0 harr
    have hk1 := hak ℓ rc m b k0 hlt hc hk0
    rw [LiveArrKind.unique hk1 hkind] at hk0
    exact hp ℓ w r0 m b h0 harr hk0
  · rcases evalEnsureUnique_cases (Src.NatMap.get?_insert_self ..) heval with
      ⟨-, rfl⟩ | ⟨l, rc', m', bd, H₁, rfl, hcl, hi, hd, rfl⟩
    · exact absurd (Own.Proof.cell?_some hc) hlt
    · have hsz1 : H₁.size = H.size := incList_size hi
      have hsz : H'.size = H.size + 1 := by
        rw [dropAll_size _ _ hd, Own.Proof.alloc_size, hsz1]
      have hℓ : ℓ = H.size := by have := Own.Proof.cell?_some hc; omega
      subst hℓ
      have hcellNew : (H₁.alloc .rc bd).2.cell? H.size = some (.live 1 .dyn bd) := by
        rw [← hsz1]; exact Own.Proof.alloc_cell .rc H₁ bd
      obtain ⟨r2, hc2⟩ := (LiveBack.of_dropAll (H₁.alloc .rc bd).2 [.loc l] hd).2
        H.size rc m b (Own.Proof.cell?_some hcellNew) hc
      rw [hcellNew] at hc2
      simp only [Option.some.injEq, Own.Cell.live.injEq] at hc2
      obtain ⟨-, -, rfl⟩ := hc2
      have hres : (H₁.alloc .rc bd).1 = .loc H.size := by rw [Own.Proof.alloc_fst, hsz1]
      have hkk := LiveArrKind.unique (hresK H.size hres) hkind
      subst hkk
      exact hp l w rc' m' bd hcl harr (hkA l rfl)


/-! ## The operand and the destination -/

/-- An operand represented at an array shape is an array, and as the empty array it is
`arrInfo 0`. -/
theorem arrRep_facts {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {addresses : AddressMap}
    {mem : X86.Memory} {e : Shape.Shape} {len : Option Nat} {a : Own.RVal}
    (hrep : RawW.ValRepOk cert (arrRepModel H addresses mem) (.arr e len) a) :
    (∃ fs, a.asArr H = some fs) ∧ (∀ c, a = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0) := by
  cases hrep with | @arr _ _ _ _ xs0 hAsArr _ _ =>
  cases a with
  | lit _ | erased => simp [arrRepModel] at hAsArr
  | ctor0 c =>
    simp only [arrRepModel] at hAsArr
    split at hAsArr
    · rename_i hEq
      have hEq' := beq_iff_eq.mp hEq
      subst hEq'
      exact ⟨⟨[], by simp [Own.RVal.asArr, Fir.arrInfo]⟩, fun c' hc' _ => by cases hc'; rfl⟩
    · cases hAsArr
  | loc l =>
    refine ⟨?_, fun _ h _ => by cases h⟩
    simp only [arrRepModel] at hAsArr
    cases hcl : H.cell? l with
    | none => simp [hcl] at hAsArr
    | some cell =>
      cases cell with
      | dead => simp [hcl] at hAsArr
      | live r m bd =>
        simp only [hcl] at hAsArr
        split at hAsArr
        · rename_i hct
          have hct' := beq_iff_eq.mp hct
          have hnat : Own.natCell? m bd = none :=
            Own.natCell?_of_ctor_ne (by rw [hct']; simp [Fir.arrInfo, Own.natInfo])
          exact ⟨bd.fields, by simp [Own.RVal.asArr, hcl, hct', hnat, Fir.arrInfo]⟩
        · cases hAsArr

/-- The shape a copy `x := y` is checked at lies above `y`'s, so above an array shape when `y`'s
is. -/
theorem rhsOk_argVar_aboveArr {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {src : Fir.Var} (hsrc : AboveArr (fs.var src)) :
    ∀ {r : Fir.Rhs} {τ : Shape.Shape}, Fir.Shape.RhsOk F cert fs r τ →
      r = .arg (.var src) → AboveArr τ := by
  intro r τ h heq
  induction h with
  | arg ha =>
    cases heq
    cases ha with | var hle => exact hsrc.le hle
  | weaken _ hle ih => exact (ih heq).le hle
  | _ => cases heq

/-- The shape a copy `x := y` is checked at lies above `y`'s, in the representation order. -/
theorem rhsOk_argVar_leRep {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {src : Fir.Var} :
    ∀ {r : Fir.Rhs} {τ : Shape.Shape}, Fir.Shape.RhsOk F cert fs r τ →
      r = .arg (.var src) → ShapeLeRep (fs.var src) τ := by
  intro r τ h heq
  induction h with
  | arg ha =>
    cases heq
    cases ha with | var hle => exact ShapeLeRep.of_le hle
  | weaken _ hle ih => exact ShapeLeRep.trans (ih heq) (ShapeLeRep.of_le hle)
  | _ => cases heq

/-- The references an `ensureUnique`'s operand holds are counted in the frame's roots. -/
theorem ensureUnique_operand_refs {functions : Own.Plain.Signatures} {H : Own.Heap true}
    {external : Nat → Nat} {live : List Fir.Var} {Γ Γ' : Ctx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List Own.RVal} {lex : Own.Plain.Joins} {Δ : JCtx} {Jf : List Fir.JEntry}
    {Jo : List Own.Plain.JEntry} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {retUniq : Bool} {ctors : List Lam.CtorInfo} {known : Lam.Known} {priv : Nat → Prop}
    {slots : Src.NatMap Own.RVal} {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {strict : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo borrows uniqs
      retUniq ctors known priv slots slotVals jUniqs strict duns retDun jDuns)
    {dst src : Fir.Var} (hEU : Γ.ensureUnique dst src = .ok Γ') {a : Own.RVal}
    (ha : ρo.get? src = some a) :
    ∀ l', Own.Rc.refsIn l' [a] ≤ Own.Rc.holdRoots external (owned ++ slotVals) l' := by
  intro l'
  unfold Own.Plain.Ctx.ensureUnique at hEU
  cases hk : Γ.known dst with
  | true =>
    simp only [hk, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
      bind, Except.bind] at hEU; cases hEU
  | false =>
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at hEU
    cases hi : Γ.isImm src with
    | true =>
      obtain ⟨v', hv', himmV⟩ := st.immOk src hi
      have : v' = a := Option.some.inj (hv'.symm.trans ha); subst v'
      cases a with
      | loc l => exact absurd rfl (himmV l)
      | lit _ | ctor0 _ | erased => simp [refsIn]
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at hEU
      cases ht : Γ.take src with
      | error _ => simp [ht, bind, Except.bind] at hEU
      | ok Γ₁ =>
        obtain ⟨v', _, owned₁, hv', _, _, _, hs₁, _⟩ := Own.Plain.take_sem st.takeInv ht
        have : v' = a := Option.some.inj (hv'.symm.trans ha); subst v'
        have := hs₁ l'; simp only [holdRoots, refsIn_append, refsIn] at this ⊢; omega

/-- The premises of a checked copy binding. -/
theorem codeOk_bindArg_inv {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {fs : Fir.Shape.FunShapes} {x : Fir.Var} {a : Fir.Arg} {k : Fir.Code}
    (h : Fir.Shape.CodeOk F cert fs (.bind x (.arg a) k)) :
    Fir.Shape.RhsOk F cert fs (.arg a) (fs.var x) ∧ Fir.Shape.CodeOk F cert fs k := by
  cases h with
  | bind hr hk => exact ⟨hr, hk⟩

/-- The flow of a checked copy binding `x := y`. -/
theorem codeFlows_bindVar {F : Fir.Program} {cert : Fir.Shape.ShapeCert} {tbl : Array Bool}
    {fs : Fir.Shape.FunShapes} {x y : Fir.Var} {k : Fir.Code}
    (h : Fir.ShapeInfer.codeFlowsData F cert tbl fs (.bind x (.arg (.var y)) k) = true) :
    Fir.ShapeInfer.flowOkRep tbl (fs.var y) (fs.var x) = true := by
  simp only [Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData, Bool.and_eq_true] at h
  exact h.1

/-- The representation of a copy `x := y` of an array: `y`'s array shape flows to `x`'s. -/
theorem copy_resRep {α : Type} {cert cert' : Fir.Shape.ShapeCert} {rep : RawW.RepModel α}
    {tbl : Array Bool} {F : Fir.Program} {fs fs0 : Fir.Shape.FunShapes} {src dst : Fir.Var}
    {e : Shape.Shape} {len : Option Nat} {v : α}
    (htbl : Fir.ShapeInfer.allBoxedTableOk cert tbl = true) (href : FsRefines fs fs0)
    (hrhs : Fir.Shape.RhsOk F cert' fs (.arg (.var src)) (fs.var dst))
    (hfs : fs.var src = .arr e len)
    (hfl : Fir.ShapeInfer.flowOkRep tbl (fs0.var src) (fs0.var dst) = true)
    (hfs0 : fs0.var src = .arr e len) (hv : RawW.ValRepOk cert rep (.arr e len) v) :
    RawW.ValRepOk cert rep (fs0.var dst) v := by
  have h1 := rhsOk_argVar_leRep hrhs rfl
  rw [hfs] at h1
  rw [hfs0] at hfl
  exact flowOkRep_sound_rep htbl (h1.trans (ShapeLeRep.of_le (href.var_le dst))) hfl hv

/-! ## The result -/

section RcUniq
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- **`dst := ensureUnique src; k`** at `Heap true` (the analogue of `arr_ensureUnique_result`).
The marker is the call of the `ensureUnique` wrapper at `src`'s array kind
(`cells_ensureUniq_arrK_step`); the model's step is `Own.Plain.ensureUnique_step`. -/
theorem cells_ensureUnique_result (facts : CellsFunFacts F bodies P pairs slow) :
    EnsureUniqueResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro dst src adm prog sourceJoins k next
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.ensureUnique dst src k) =
    .bind dst (.arg (.var src)) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_arg]
  have htypedEU := before.typed
  simp only [Own.Plain.checkCode] at htypedEU
  have hstrictF : (!Own.Plain.mapHasEnsureUnique bodies) = false := by
    cases hs : (!Own.Plain.mapHasEnsureUnique bodies) with
    | false => rfl
    | true =>
      simp only [hs, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw,
        bind, Except.bind] at htypedEU
      cases htypedEU
  simp only [hstrictF, Bool.false_eq_true, ↓reduceIte] at htypedEU
  obtain ⟨Γ', hEU, typed⟩ :
      ∃ Γ', Γ.ensureUnique dst src = .ok Γ' ∧
        checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs false true
          (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns = .ok () := by
    cases h1 : Γ.ensureUnique dst src with
    | error e => simp [h1, bind, Except.bind] at htypedEU
    | ok Γ' => simp only [h1, bind, Except.bind] at htypedEU; exact ⟨Γ', rfl, htypedEU⟩
  have scope : dst ∉ live ∧ Own.Plain.argIn live (.var src) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [dst])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Own.Plain.rhsIn, Bool.and_eq_true,
      and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  have hownedF := before.owned
  rw [hstrictF] at hownedF
  obtain ⟨logical, res, H', owned', hfirOk, hevalEU, st'F, hreach, hpriv⟩ :=
    Own.Plain.ensureUnique_step hownedF fresh hEU rfl
  have st' : Own.Plain.OwnedState (Own.Plain.signatures F) H' external (live ++ [dst]) Γ'
      (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex Δ sourceJoins
      ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns := by
    rw [hstrictF]; exact st'F
  rw [hfirOk, Sem.Result.bind_ok]
  obtain ⟨hsrcAvail, havailSub⟩ := rcCtx_ensureUnique_avail_sub before.owned.pre.epochs hEU
  obtain ⟨aVal, wSrc, haOwn, hwSrc, -⟩ := before.owned.den src hsrcAvail
  have hlogEq : wSrc = logical := by
    simp only [Fir.evalRhs, Fir.Arg.eval, hwSrc, Sem.Result.ofOption,
      Sem.Result.ok.injEq] at hfirOk
    exact hfirOk
  subst wSrc
  obtain ⟨tail, head, continuation⟩ := cells_ensureUnique_continuation before.layout
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have frameLookup : source.env.get? src = some aVal := sub src aVal haOwn
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have hreal : dst < funcFirst bodies source.fn sourceFunction :=
    checked_ensureUniq_realN adm.scopedProgram before.layout sourceLookup
  have hlt : source.fn < P.base.size := by
    rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]
    exact checkScopedProgramN_dense adm.scopedProgram sourceLookup
  obtain ⟨rest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  have hout' := hout
  obtain ⟨hisArr, -, rfl⟩ := cellsConsume_ensureUnique hout'
  -- the operand's shape and representation
  have hcert : (cellsL F P).cert = (cellsArrL F).cert := by
    simp only [cellsL, NatCells.cellsLayout]
  obtain ⟨e, len, hvarSrc⟩ : ∃ e len, ((cellsL F P).cert.fn source.fn).var src = .arr e len := by
    cases hs : ((cellsL F P).cert.fn source.fn).var src with
    | arr e len => exact ⟨e, len, rfl⟩
    | _ => simp [ArrayUniq.isArrVar, ArrayUniq.isArrShape, hs] at hisArr
  have hkKind : (cellsL F P).arrKind source.fn src =
      Cfg.Rc.Raw.shapeElemKindToRt e.elemKind := by
    simp [Raw.ArrLayout.arrKind, Raw.ArrLayout.shapeArrKind, hvarSrc]
  have hrepSrc := before.shape.envRepOk src aVal hsrcAvail haOwn
  rw [hvarSrc] at hrepSrc
  obtain ⟨⟨fsA, hasA⟩, hc0A⟩ := arrRep_facts hrepSrc
  have hkA : ∀ l, aVal = .loc l →
      LiveArrKind addresses memory l ((cellsL F P).arrKind source.fn src) := by
    rw [hkKind]; exact ValRepOk_liveArrKind heap.arr.ready heap.arr.ordered hrepSrc
  have tagged : (cellsTablesOf F P pairs slow).varWidth source.fn src = none :=
    cells_aboveArr_tagged facts (by rw [← hcert, hvarSrc]; exact .inr ⟨e, len, rfl⟩)
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk : Fir.Shape.CodeOk F (cellsL F P).cert fs
      (.bind dst (.arg (.var src)) (Own.Plain.eraseCode k)) :=
    cellsCodeOk_of_nonCase hco0 (fun _ _ _ h => by cases h)
  obtain ⟨hrhsOk, hkOk⟩ := codeOk_bindArg_inv hcodeOk
  have hfsSrc : fs.var src = .arr e len := (href.var_arr_iff src e len).mpr hvarSrc
  have dstTagged : (cellsTablesOf F P pairs slow).varWidth source.fn dst = none := by
    refine cells_aboveArr_tagged facts ?_
    rw [← hcert]
    exact (rhsOk_argVar_aboveArr (by rw [hfsSrc]; exact .inr ⟨e, len, rfl⟩) hrhsOk rfl).le
      (href.var_le dst)
  obtain ⟨blk, hblk, hinstr⟩ := CellsCursor.instr_mem (R := cellsTablesOf F P pairs slow)
    (source := { source with rest := .bind dst (.fir (.call (ArrayUniq.ensureUniqId (layoutOf P)
      ((cellsL F P).arrKind source.fn src)) [.var src])) :: rest' })
    before.frame.lookup cursor rfl
  have notWord := cells_ensureUniq_notWord adm facts hlt before.frame.lookup hblk hinstr
  obtain ⟨_, -, -, hok⟩ := prog.wrappers
  have hconsA := ensureUnique_operand_refs before.owned hEU haOwn
  have hready : UnifiedAllocatorReady H addresses memory
      (fun l => (Own.Rc.holdRoots external (roots ++ slotVals) l - refsIn l [aVal]) +
        refsIn l [aVal]) context base bump limit slots lists :=
    heap.arr.ready.congr_external (funext fun l => by have := hconsA l; omega)
  have heval0 : Own.Plain.evalEnsureUnique (Src.NatMap.insert .leaf 0 aVal) H 0 =
      .ok (res, H') := by
    simpa [Own.Plain.evalEnsureUnique, haOwn, Src.NatMap.get?_insert_self] using hevalEU
  have hnoElide : Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) source.fn
      (ArrayUniq.ensureUniqId (layoutOf P) ((cellsL F P).arrKind source.fn src))
      [.var src] = false :=
    isElidedRcCall_cellsTablesOf_ensureUniq
  rcases cells_ensureUniq_arrK_step (R := cellsTablesOf F P pairs slow)
      (source := { source with rest := .bind dst (.fir (.call (ArrayUniq.ensureUniqId
        (layoutOf P) ((cellsL F P).arrKind source.fn src)) [.var src])) :: rest' })
      before.frame.lookup cursor rfl hnoElide
      (cellsTablesOf_ensureUniq_abi F P pairs slow _).1
      (cellsTablesOf_ensureUniq_abi F P pairs slow _).2 tagged dstTagged hok
      (prog.runtime.wrapEnsureUniq _) (facts.defs source.fn function hlt before.frame.lookup)
      notWord
      (fun h => by
        simp only [cellsTablesOf_eq, NatCells.cellTables, ArrayNative.arrOpWrapperId,
          ArrayNative.arrBase, Option.some.injEq] at h
        cases (cellsL F P).arrKind source.fn src with
        | boxed =>
          simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase,
            ArrayUniq.elemKindIndex] at h
          omega
        | packed pw =>
          cases pw <;> simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase,
            ArrayUniq.elemKindIndex] at h <;> omega)
      frameLookup hasA hc0A hkA heval0 before.frame.bounded hready heap.arr.ordered
      (before.frame.env.withRest _) hreal before.running callers with
    ⟨addresses', mem', bump', slots', lists', cost, after, hd, ready', hkeep,
      kinds, hresK, star, cur, rel⟩ | failed
  · have hlb : LiveBack H H' := liveBack_evalEnsureUnique hevalEU
    obtain ⟨hHok', hgrow, hresBnd⟩ :=
      Own.Plain.evalEnsureUnique_shape heap.arr.ordered hbnd hevalEU
    have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals)) [] := by
      intro l'; have := st'.counts l'
      simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
    have hextEq : (fun l => (Own.Rc.holdRoots external (roots ++ slotVals) l - refsIn l [aVal]) +
        refsIn l [res]) = holdRoots external (owned' ++ slotVals) :=
      arr_balance_ext_eq (by simpa [unifiedCursorTokens] using ready'.idle.balance) hbalOwned
    obtain ⟨hctor', hresCtor⟩ :=
      ensureUnique_ctorOk heap.arr.compatible (arrValueCtorOk_of_asArr hasA hc0A) heval0
    have heap' : CellsHeapState P pairs H' addresses' mem' external (owned' ++ slotVals) context
        base bump' limit regionBytes slots' lists' :=
      ⟨⟨ready'.congr_external hextEq, hHok', hctor', heap.arr.extent⟩,
        PackedLitsAt.of_ensureUnique heap.packed heap.arr.ready kinds hlb heval0 hkA hresK⟩
    have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert dst res) := by
      intro y v hy
      by_cases hyd : y = dst
      · subst hyd; rw [Src.NatMap.get?_insert_self] at hy; cases hy; exact hresBnd
      · rw [Src.NatMap.get?_insert_ne _ _ hyd] at hy
        exact (before.frame.bounded y v hy).mono hgrow
    have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
        fusable (cellsTablesOf F P pairs slow).base (useCounts function) block = none := by
      intro ht
      exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    -- the shape state
    have hparts := arrLayoutOk_parts adm.arrLayoutOk
    have hwf : (cellsL F P).cert.WF :=
      (congrArg (fun c : Fir.Shape.ShapeCert => c.WF) hcert).mpr hparts.checked.wf
    have hbox : Fir.ShapeInfer.allBoxedTableOk (cellsL F P).cert
        (Fir.ShapeInfer.allBoxedTable (cellsL F P).cert) = true :=
      (congrArg (fun c : Fir.Shape.ShapeCert =>
        Fir.ShapeInfer.allBoxedTableOk c (Fir.ShapeInfer.allBoxedTable c) = true) hcert).mpr
        hparts.allBoxedOk
    have hvalOkFs : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (fs.var dst) logical :=
      Fir.Proof.Shape.rhsSound hwf henvFs hrhsOk hfirOk
    have hvalOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
        (((cellsL F P).cert.fn source.fn).var dst) logical :=
      Fir.Proof.Shape.leSound Fir.Shape.arrEnc (cellsL F P).cert _ _ _ (href.var_le dst)
        hvalOkFs
    have hdenRes : Own.Proof.Den H' res logical := by
      obtain ⟨v', w', hv', hw', hd⟩ := st'.den dst (rcCtx_ensureUnique_avail_self hEU)
      rw [Src.NatMap.get?_insert_self] at hv' hw'
      cases hv'; cases hw'; exact hd
    have frame' : CellsFrameState F P pairs slow lp addresses' H'
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail, env := source.env.insert dst res } after
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨rest', hrest', cur⟩
        env := rel.withRest tail
        below63 := before.frame.below63.insert (cells_below63_immVal hdenRes hvalOk)
        bounded := hbound'
        compatible := before.frame.compatible.bind dst hresCtor
        fused := fun block hb init c a a' hf hr => by
          rw [nf hr block hb] at hf; cases hf
        tested := fun block hb init c a a' hf _ _ hr => by
          rw [nf hr block hb] at hf; cases hf }
    have hresArrRep : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (.arr e len) res :=
      ensureUnique_resRep heap.arr.ready heap.arr.ordered kinds hlb hrepSrc
        (hbnd src aVal haOwn) heval0 ⟨logical, hdenRes⟩ (by rw [← hkKind]; exact hresK)
    have hresRep : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (((cellsL F P).cert.fn source.fn).var dst) res :=
      copy_resRep hbox href hrhsOk hfsSrc
        (codeFlows_bindVar (F := F) (cert := (cellsL F P).cert) before.shape.codeFlows) hvarSrc
        hresArrRep
    have hshapeAsBind : CellsShapeState F (cellsL F P) H addresses memory source.fn Γ sourceEnv
        ownedEnv sourceJoins ownedJoins (.bind dst (.arg (.var src)) k) :=
      ⟨before.shape.codeOk, before.shape.codeFlows, before.shape.arrCode,
        before.shape.noSwitchRaw, before.shape.envOk, before.shape.envRepOk,
        before.shape.immEnvRepOk, before.shape.joinsOk, before.shape.joinsImmRepOk⟩
    have shape' : CellsShapeState F (cellsL F P) H' addresses' mem' source.fn Γ'
        (sourceEnv.insert dst logical) (ownedEnv.insert dst res) sourceJoins ownedJoins k :=
      CellsShapeState.bind_update hshapeAsBind heap.arr.ready heap.arr.ordered kinds hlb hbnd
        ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩ hvalOk hresRep
        havailSub (fun z v hne ha hz => by
          obtain ⟨v', w', hv', _, hdw⟩ := st'.den z ha
          rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
          have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
          exact ⟨w', hdw⟩)
    have activation : CellsActivation F P pairs slow lp H' addresses' mem' external
        (live ++ [dst]) Γ' Δ (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex
        sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail, env := source.env.insert dst res } after
        borrows uniqs retUniq priv rslots slotVals jUniqs
        (arrUniqSetsOf F bodies borrows uniqs true)
        (Src.NatSet.insert (uniqVars.erase src) dst) (!Own.Plain.mapHasEnsureUnique bodies)
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
      { owned := st'
        typed := by rw [hstrictF]; exact typed
        layout := continuation res
        frame := frame'
        shape := shape'
        scope := bodyScope
        running := hd
        noToList := fun hno => (code_hasToList_bind (before.noToList hno)).2
        joinsNoToList := before.joinsNoToList
        uok := before.uok.ensureUnique hEU
        uniqSetsOk := before.uniqSetsOk
        joinsUniqOk := before.joinsUniqOk
        uniqDecsOk := before.uniqDecsOk
        joinsDecsOk := before.joinsDecsOk
        projNotIn := before.projNotIn.of_ensureUnique (projOf_none_of_fresh before.owned fresh).1
          hEU
        slotsNonArr := before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
          rw [rset_ensureUnique hEU] at hs; exact hs)
        user := before.user }
    exact CellsResultAt.prefix star hreach hpriv ⟨hgrow, hkeep⟩ hlb kinds
      (Nat.le_add_right _ _)
      (next H' addresses' external retUniq priv rslots slotVals jUniqs retDun jDuns
        (Src.NatSet.insert (uniqVars.erase src) dst) (live ++ [dst]) Γ' Δ
        (sourceEnv.insert dst logical) (ownedEnv.insert dst res) owned' lex ownedJoins
        sourceFunction function { source with rest := tail, env := source.env.insert dst res }
        after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
        activation heap')
  · exact CellsResultAt.of_failsHeap failed

end RcUniq

end IxCC.Cfg.Rc.Proof.Array.Cells
