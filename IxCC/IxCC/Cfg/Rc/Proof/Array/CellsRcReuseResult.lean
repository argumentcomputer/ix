import IxCC.Cfg.Rc.Proof.Array.CellsRcResetResult
import IxCC.Cfg.Rc.Proof.Array.CellsAllocResult

/-! # `reuse` in the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

In the consumed program a `reuse x s ctor args uniq` is the call
`.bind x (.fir (.call g (.var slotReg :: args)))` of the reuse wrapper `g` of `ctor`
(`ArrayNative.consume`), whose destination and slot registers are tagged. The call step is
`cells_reuse_step` (via the generic-table wrapper `cells_reuse_call_step`); the model's step is
`Own.Plain.reuse_step`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## The marker and its consumed form -/

/-- The consumed form of a `reuse` marker, in either mode: the call of the reuse wrapper of the
`ci`-th constructor on tagged destination and slot registers. -/
theorem cellsConsume_reuse {P : Program} {l : Layout} {L : Raw.ArrLayout}
    {f dst slotReg ci : Nat} {uniq : Bool} {args : List Fir.Arg} {natCells : Bool}
    {out : Cfg.Instr} {uniqSets : ArrayUniq.ProgramUniqSets}
    (hc : ArrayNative.consume P l L f (reuseMarker P.base.size dst slotReg ci uniq args)
      uniqSets true natCells = .ok out) :
    ∃ c, l.ctors[ci]? = some c ∧ c.key ≠ .arr ∧ args.length = c.arity ∧
      c.tag ≤ Rt.maxTag ∧ c.arity ≤ Rt.maxFields ∧
      L.varWidth f dst = none ∧ L.varWidth f slotReg = none ∧
      out = .bind dst (.fir (.call (if uniq then ArrayNative.arrReuseUWrapper l ci
        else ArrayNative.arrReuseWrapper l ci) (.var slotReg :: args))) := by
  have hnotRes : reserved P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) = false :=
    by simp [reuseMarker, reserved]
  have hru : isReuseOp P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) = true := by
    simp [reuseMarker, isReuseOp]
  have hdecR : decodeReset P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) =
      none := by
    simp [reuseMarker, decodeReset]
  have hdecU : decodeReuse P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) =
      some (dst, slotReg, ci, uniq, args) := by
    cases uniq <;> simp [reuseMarker, decodeReuse]
  simp only [ArrayNative.consume, hnotRes, hru, hdecR, hdecU, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure] at hc
  cases hci : l.ctors[ci]? with
  | none => simp [hci, throw, throwThe, MonadExceptOf.throw] at hc
  | some c =>
    simp only [hci] at hc
    by_cases harr : (c.key == .arr) = true
    · simp [harr, throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [harr, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases halen : (args.length != c.arity) = true
      · simp [halen, throw, throwThe, MonadExceptOf.throw] at hc
      · simp only [halen, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases htag : c.tag > Rt.maxTag
        · simp [htag, throw, throwThe, MonadExceptOf.throw] at hc
        · simp only [htag, ↓reduceIte] at hc
          by_cases har : c.arity > Rt.maxFields
          · simp [har, throw, throwThe, MonadExceptOf.throw] at hc
          · simp only [har, ↓reduceIte] at hc
            split at hc
            · simp [throw, throwThe, MonadExceptOf.throw] at hc
            · split at hc
              · simp [throw, throwThe, MonadExceptOf.throw] at hc
              · rename_i _ hraw
                simp only [Bool.or_eq_true, not_or] at hraw
                simp only [Except.ok.injEq] at hc
                have hw1 : L.varWidth f dst = none := by
                  cases hw : L.varWidth f dst with
                  | none => rfl
                  | some _ => exact absurd (by simp [hw]) hraw.1
                have hw2 : L.varWidth f slotReg = none := by
                  cases hw : L.varWidth f slotReg with
                  | none => rfl
                  | some _ => exact absurd (by simp [hw]) hraw.2
                exact ⟨c, rfl, by simpa using harr, by simpa using halen,
                  by omega, by omega, hw1, hw2, hc.symm⟩

/-- A constructor-reuse runtime wrapper has an empty parameter width list and tagged return. -/
theorem cellsTablesOf_reuse_abi_nil (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) {g : Nat}
    (hge : ArrayNative.arrReuseBase (layoutOf P) ≤ g) :
    (cellsTablesOf F P pairs slow).paramWidths g 0 = [] ∧
    (cellsTablesOf F P pairs slow).retWidth g = none := by
  have hgeSrc : P.base.size ≤ g := by
    simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase, Layout.init, Layout.incProc,
      layoutOf] at hge
    omega
  rw [cellsTablesOf_paramWidths_ge F P pairs slow hgeSrc,
    cellsTablesOf_retWidth_ge F P pairs slow hgeSrc]
  exact arrRawTablesOf_reuse_abi F P pairs hge

/-! ## Model and shape helpers -/

/-- `evalReuseVal` reads the environment only through `evalArgs`. -/
theorem evalReuseVal_congr {nc : Bool} {ρ₁ ρ₂ : Own.Env} {H : Own.Heap nc} {sv : Own.RVal}
    {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool}
    (h : Own.evalArgs ρ₁ args = Own.evalArgs ρ₂ args) :
    Own.Plain.evalReuseVal ρ₁ H sv ctor args uniq =
      Own.Plain.evalReuseVal ρ₂ H sv ctor args uniq := by
  simp only [Own.Plain.evalReuseVal, h]

/-- `evalReuseVal` produces `.loc H.size` in a heap of size `H.size + 1` holding the new body. -/
theorem evalReuseVal_cell {nc : Bool} {ρ : Own.Env} {H H' : Own.Heap nc} {sv v : Own.RVal}
    {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool} {vs : List Own.RVal}
    (hvs : Own.evalArgs ρ args = some vs)
    (h : Own.Plain.evalReuseVal ρ H sv ctor args uniq = .ok (v, H')) :
    v = .loc H.size ∧ H'.size = H.size + 1 ∧
      H'.cell? H.size = some (.live 1 .dyn { ctor, fields := vs }) := by
  rcases evalReuseVal_slot h with ⟨l, rfl⟩ | rfl
  · have hrc := (evalReuseVal_loc hvs h).2
    have hrc' := hrc
    unfold Own.Rc.reuseCell at hrc'
    split at hrc'
    · next hc =>
      have h1 := Own.Rc.reuseCell_some hc (b' := { ctor, fields := vs })
      rw [hrc, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨rfl, Own.Rc.reusedHeap_size H l _, Own.Rc.reusedHeap_new H l _⟩
    · cases hrc'
  · have halloc := (evalReuseVal_erased hvs h).2.2
    obtain ⟨rfl, rfl⟩ : v = (H.alloc .rc { ctor, fields := vs }).1 ∧
        H' = (H.alloc .rc { ctor, fields := vs }).2 :=
      ⟨(congrArg Prod.fst halloc).symm, (congrArg Prod.snd halloc).symm⟩
    exact ⟨Own.Proof.alloc_fst .rc H _, Own.Proof.alloc_size .rc H _, by
      simpa [Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H _⟩

/-- `CellsShapeState` depends on the code only through `Own.Plain.eraseCode`. -/
theorem CellsShapeState.withCode {F : Fir.Program} {L : Raw.ArrLayout} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {f : Nat} {Γ : Ctx} {sourceEnv : Fir.Env}
    {ownedEnv : Own.Env} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code code' : Own.Plain.Code}
    (h : CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins code)
    (heq : Own.Plain.eraseCode code' = Own.Plain.eraseCode code) :
    CellsShapeState F L H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins code' :=
  ⟨heq ▸ h.codeOk, heq ▸ h.codeFlows, heq ▸ h.arrCode, heq ▸ h.noSwitchRaw,
    h.envOk, h.envRepOk, h.immEnvRepOk, h.joinsOk, h.joinsImmRepOk⟩

/-! ## The frame at a `reuse` -/

/-- The frame at a `reuse`: its rest starts with the reuse marker, the destination `x` lies below
`funcFirst`, the slot value sits in `slotBase + s`, and binding `x` lays the frame out for the
continuation with `s` erased from the slot map. -/
theorem cells_reuse_continuation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {nc : Bool}
    (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {fr : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry} {x : Fir.Var} {s : Nat}
    {ctor : Fir.CtorInfo} {args : List Fir.Arg} {uniq : Bool} {k : Own.Plain.Code}
    {rslots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.reuse x s ctor args uniq k) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? fr.fn = some sourceFunction) :
    ∃ slotBase rest, fr.rest = reuseMarker P.base.size x (slotBase + s)
        (heapCtorIndex F.ctors ctor.key) uniq args :: rest ∧
      x < funcFirst bodies fr.fn sourceFunction ∧
      (∀ sv, rslots.get? s = some sv → fr.env.get? (slotBase + s) = some sv) ∧
      ∀ v, At F P { fr with rest, env := fr.env.insert x v } (ρ.insert x v) saved k
        (rslots.erase s) := by
  obtain ⟨fd, scope, params, acc, nextB, first, lo, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [names, Bool.and_eq_true, decide_eq_true_eq] at scopedNames
  simp only [varsBelow, Bool.and_eq_true, decide_eq_true_eq] at vb
  simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at rc
  refine ⟨slotBase, _, cursor, ?_, fun sv hsv => slotSub s sv hsv, fun v => ?_⟩
  · obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
    have hfb := checked_source_boundsN checked range sourceLookup lookup
    have heach := (functionBounds_block hfb blockLookup).2.1
    have hmem : reuseMarker P.base.size x (slotBase + s) (heapCtorIndex F.ctors ctor.key) uniq
        args ∈ acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.reuse x s ctor args uniq k) F.ctors slotBase) := by
      simp [reuseMarker, skeleton, Cfg.Proof.spine]
    have hbd := List.all_eq_true.mp heach _ hmem
    have hnr : reserved P.base.size (reuseMarker P.base.size x (slotBase + s)
        (heapCtorIndex F.ctors ctor.key) uniq args) = false := by
      simp [reuseMarker, reserved]
    have hir : isReuseOp P.base.size (reuseMarker P.base.size x (slotBase + s)
        (heapCtorIndex F.ctors ctor.key) uniq args) = true := by
      simp [reuseMarker, isReuseOp]
    have hdr : decodeReset P.base.size (reuseMarker P.base.size x (slotBase + s)
        (heapCtorIndex F.ctors ctor.key) uniq args) = none := by
      simp [reuseMarker, decodeReset]
    have hdu : decodeReuse P.base.size (reuseMarker P.base.size x (slotBase + s)
        (heapCtorIndex F.ctors ctor.key) uniq args) =
        some (x, slotBase + s, heapCtorIndex F.ctors ctor.key, uniq, args) := by
      cases uniq <;> simp [reuseMarker, decodeReuse]
    simp only [instrBound, hnr, hir, hdr, hdu, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hbd
    exact hbd.1.1
  · refine ⟨fd, scope, params, _ :: acc, nextB, first, x + 1, slotBase,
      lookup, range, layout, rfl, Cfg.Proof.Sub.insert sub x _, ?_, ⟨vb.1, loSlot.2⟩,
      (slotSub.erase s).insert_var vb.1 _, scopedNames.2, vb.2, rc.2, ?_⟩
    · intro y u hy
      by_cases eq : y = x
      · subst y; exact Nat.lt_succ_self x
      · rw [Src.NatMap.get?_insert_ne _ _ eq] at hy
        exact Nat.lt_of_lt_of_le (below y u hy) (by omega)
    · apply (joins.agree ?_).mono (show lo ≤ x + 1 by omega)
      intro y hy; exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ x)

/-! ## Generic-table step wrapper -/

/-- **`cells_reuse_step` at the frame `source` whose rest is `dst := g (.var slotReg :: args)`**,
over plain tables `R`, for a reuse wrapper `g` with an empty width list: builds `ArgsFit` inside
from `slotTagged` and `argsFit_nil_of_keeps` so callers never form `ArgsFit` at concrete tables. -/
theorem cells_reuse_call_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {ok : Own.Body → Prop} {source : Cfg.Frame} {target : Lir.Frame}
    {fd : Cfg.Fun} {dst slotReg g : Nat} {args : List Fir.Arg} {rest' : List Cfg.Instr}
    (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp
      { source with rest := .bind dst (.fir (.call g (.var slotReg :: args))) :: rest' } target)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn g (.var slotReg :: args) = false)
    (hnil : R.paramWidths g 0 = []) (hret : R.retWidth g = none)
    (slotTagged : R.varWidth source.fn slotReg = none)
    (dstTagged : R.varWidth source.fn dst = none)
    {allocProc : Nat} {uniq : Bool} {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : lp.funcs[g]? = some (if uniq
      then mkReuseUWrapper (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkReuseWrapper allocProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls))
    (halloc : lp.funcs[allocProc]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)))
    (hneArr : ctor.key ≠ .arr) (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    (notWord : W.mem source.fn dst = false)
    (hnotSize : R.wrapSizeId ≠ some g)
    {H : Own.Heap true} {sv : Own.RVal} (slotLookup : source.env.get? slotReg = some sv)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env args = some vs)
    {cert certL : Fir.Shape.ShapeCert} {sourceEnv : Fir.Env}
    (hcert : certL = cert)
    (keeps : ∀ y w, R.varWidth source.fn y = some w →
      NatCells.keepsRaw w ((cert.fn source.fn).var y) (W.mem source.fn y) = true)
    (envOk : Fir.Shape.EnvOk certL Fir.Shape.arrEnc (certL.fn source.fn) sourceEnv)
    (wordFree : ∀ a ∈ args, ¬ NatCells.WordOperand W source.fn a)
    (hden : ∀ y v, Fir.Arg.var y ∈ args → source.env.get? y = some v →
      ∃ w, sourceEnv.get? y = some w ∧ Own.Proof.Den H v w)
    (okNew : ok { ctor, fields := vs })
    (hslot : ∀ l, sv = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ b.ctor.key ≠ .arr ∧
      (∀ k, Own.Rc.refsIn k b.fields = 0) ∧ Rt.Rc.Gen.classOf b.ctor = cls)
    {r : Own.RVal} {H' : Own.Heap true}
    (heval : Own.Plain.evalReuseVal source.env H sv ctor args uniq = .ok (r, H'))
    (bounded : Own.Plain.EnvBounded H.size source.env)
    {addresses : AddressMap} {mem : X86.Memory} {ext : Nat → Nat} {ctx base bump limit : Lir.Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Lir.Word}
    (inv : SlowHeap ok H addresses mem (fun k => ext k + Own.Rc.refsIn k (sv :: vs))
      ctx base bump limit regionBytes slots lists)
    {bound : Nat} (supply : bound ≤ supOf fd)
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (hdst : dst < bound) (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ (addresses' : AddressMap) (mem' : X86.Memory) (bump' : Lir.Word) (slots' : List Slot)
        (lists' : Nat → List Lir.Word) (cost : Nat) (after : Lir.Frame),
      after.dsts = [] ∧ LiveBack H H' ∧
      SlowStep ok H addresses mem H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [r])
        ctx base bump' limit regionBytes slots' lists' ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := rest', env := source.env.insert dst r } after ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := rest', env := source.env.insert dst r } after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  have fits : ArgsFit R source.fn (R.paramWidths g 0) (.var slotReg :: args) (sv :: vs) := by
    rw [hnil]
    refine .cons ?_ (argsFit_nil_of_keeps hcert keeps envOk args vs wordFree hden hvs)
    intro y hy hwy _ _
    cases hy
    rw [slotTagged] at hwy; cases hwy
  have hparams : ∀ w ∈ R.paramWidths g 0, w = none := by
    rw [hnil]; intro w hw; cases hw
  exact cells_reuse_step
    (source := { source with rest := .bind dst (.fir (.call g (.var slotReg :: args))) :: rest' })
    lookup cursor rfl hnoElide hparams hret dstTagged hfn halloc hneArr hvc hdefs himmT notWord
    hnotSize slotLookup hvs fits okNew hslot heval bounded inv supply (env.withRest _) hdst running callers

/-! ## The result -/

section RcReuse
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- **`x := reuse s ctor args uniq; k`** at `Heap true` (the analogue of `arr_physical_reuse`).
The marker is the call of the reuse wrapper (`cells_reuse_call_step`); the model's step is
`Own.Plain.reuse_step`. -/
theorem cells_reuse_result (facts : CellsFunFacts F bodies P pairs slow) :
    ReuseResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro x s ctor args uniq adm prog sourceJoins k next
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  rw [show Own.Plain.eraseCode (.reuse x s ctor args uniq k) =
      .bind x (.ctor ctor args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_ctor]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.ctor ctor args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', hreuse, typed⟩ := Own.Plain.checkCode_reuse before.typed
  obtain ⟨_, hct, hnz, hns, cls, slotUniq, hvc, halen, hrs, huq, Γ₂, ht, hΓ'eq⟩ :=
    arr_reuse_inv hreuse
  obtain ⟨hpos, _, _, htag, hnsc, hnobj, hfk, _, _, hclsLay, _, _⟩ := validReuseCtor_full hvc
  let Γ₁ : Ctx := { Γ with rset := Γ.rset.erase s }
  have htinv₁ : Own.Plain.TakeInv H Γ₁ sourceEnv ownedEnv roots := by
    obtain ⟨toks0, htok0, hroots0⟩ := before.owned.roots
    exact ⟨before.owned.den, ⟨toks0, htok0.same rfl rfl, hroots0⟩, before.owned.immOk⟩
  obtain ⟨vs, logical, owned₁, ownArgs, sourceArgs, den, _, hrefsOwned, hweaker₂⟩ :=
    Own.Plain.takeArgs_sem htinv₁ ht
  have hvlen : vs.length = ctor.arity := (Own.evalArgs_length ownedEnv ownArgs).trans halen
  have hllen : logical.length = ctor.arity := den.length.symm.trans hvlen
  have evaluation : Fir.evalRhs F sourceEnv (.ctor ctor args) = .ok (.ctor ctor logical) := by
    rw [Fir.evalRhs_ctor, sourceArgs]; simp [Sem.Result.ofOption, hllen]
  rw [evaluation, Sem.Result.bind_ok]
  obtain ⟨sv, v, H', owned', slotVals', hsv, hev, state, hreach, hpriv⟩ :=
    Own.Plain.reuse_step before.owned fresh hreuse evaluation
  obtain ⟨slotBase, tail, head, xReal, slotSub, continuation⟩ :=
    cells_reuse_continuation adm.scopedProgram before.layout sourceLookup
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have slotLookup : source.env.get? (slotBase + s) = some sv := slotSub sv hsv
  have frameArgs : Own.evalArgs source.env args = some vs := Cfg.Proof.evalArgs_sub sub ownArgs
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hdefs := facts.defs source.fn function hrange before.frame.lookup
  have himmT := facts.immT source.fn function before.frame.lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup before.frame.lookup
  have hneArr : ctor.key ≠ .arr := arr_ctor_ne_arrN adm.scopedProgram
    (by simpa using adm.noArrCtor) hct
  obtain ⟨row, hrow, htagRow, harityRow⟩ := layout_ctor_at_indexN adm.scopedProgram hct hpos
  -- the consumed marker
  obtain ⟨rest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  obtain ⟨c, hci, -, -, -, -, hwDst, hwSlot, rfl⟩ := cellsConsume_reuse hout
  rw [hrow] at hci
  cases hci
  let ci := heapCtorIndex F.ctors ctor.key
  let callee := if uniq then ArrayNative.arrReuseUWrapper (layoutOf P) ci
    else ArrayNative.arrReuseWrapper (layoutOf P) ci
  have dstTagged : (cellsTablesOf F P pairs slow).varWidth source.fn x = none := by
    rw [cellsTablesOf_varWidth]; exact hwDst
  have slotTagged : (cellsTablesOf F P pairs slow).varWidth source.fn (slotBase + s) = none := by
    rw [cellsTablesOf_varWidth]; exact hwSlot
  have hge : ArrayNative.arrReuseBase (layoutOf P) ≤ callee := by
    cases uniq <;> simp only [callee, ↓reduceIte, Bool.false_eq_true,
      ArrayNative.arrReuseUWrapper, ArrayNative.arrReuseWrapper, Lir.FunId] <;> omega
  have habi := cellsTablesOf_reuse_abi_nil F P pairs slow hge
  have hfn : lp.funcs[callee]? = some (if uniq
      then mkReuseUWrapper (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls
      else mkReuseWrapper ((layoutOf P).allocProc ci)
        (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    have hcls' : (Rt.Rc.CellLayout.ofFields row.arity row.tag).cls? = some cls := by
      rw [harityRow, htagRow]; exact hclsLay
    have h1 := prog.reuse.reuseWrap ci row cls hrow hcls'
    have h2 := prog.reuse.reuseUWrap ci row cls hrow hcls'
    rw [harityRow, htagRow] at h1 h2
    cases uniq
    · exact h1
    · exact h2
  have halloc : lp.funcs[(layoutOf P).allocProc ci]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)) := by
    have h1 := prog.runtime.allocProc ci row hrow
    rw [harityRow, htagRow] at h1
    exact h1
  obtain ⟨block, pre, blockLookup, hbody⟩ :=
    CellsCursor.body_at (R := cellsTablesOf F P pairs slow)
      (source := { source with
        rest := .bind x (.fir (.call callee (.var (slotBase + s) :: args))) :: rest' })
      before.frame.lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.call callee (.var (slotBase + s) :: args))) ∈ block.body := by
    rw [← hbody]; simp
  have notWord := cells_reuseCall_notWord adm facts hrange before.frame.lookup hb hge hi
  have hkeeps : ∀ y w, (cellsTablesOf F P pairs slow).varWidth source.fn y = some w →
      NatCells.keepsRaw w (((cellsArrL F).cert.fn source.fn).var y)
        ((cellsW F P).mem source.fn y) = true := fun y w h =>
    facts.keepsVar source.fn y w ((cellsTablesOf_varWidth F P pairs slow source.fn y).symm.trans h)
  have hden : ∀ y v', Fir.Arg.var y ∈ args → source.env.get? y = some v' →
      ∃ w, sourceEnv.get? y = some w ∧ Own.Proof.Den H v' w := by
    intro y v' hy hv'
    obtain ⟨v0, w0, hv0, hw0, hd0⟩ := before.owned.den y (arr_takeArgs_avail ht y hy)
    rw [sub y v0 hv0] at hv'
    cases hv'
    exact ⟨w0, hw0, hd0⟩
  have hwfArgs : ∀ a ∈ args, ¬ NatCells.WordOperand (cellsW F P) source.fn a := fun a ha =>
    (facts.boxOk source.fn function sourceFunction hrange before.frame.lookup sourceLookup
      block hb _ hi).1.wordFree_of_nil habi.1 a (List.mem_cons_of_mem _ ha)
  -- the slot and external counts
  obtain ⟨sv0, hsv0, hsvCase⟩ := before.owned.rsetOk s cls slotUniq hrs
  have hEqSv : sv0 = sv := Option.some.inj (hsv0.symm.trans hsv)
  subst hEqSv
  have hscont : Γ.rset.contains s = true := by simp [Src.NatMap.contains, hrs]
  have hslot : ∀ l, sv0 = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ b.ctor.key ≠ .arr ∧
      (∀ k', Own.Rc.refsIn k' b.fields = 0) ∧ Rt.Rc.Gen.classOf b.ctor = cls := by
    intro l hl
    rcases hsvCase with ⟨rfl, _⟩ | ⟨l', b, hlv, hcl, hvcb, hbfErased, _, _, _⟩
    · cases hl
    · rw [hlv] at hl; cases hl
      refine ⟨b, hcl, before.slotsNonArr s l 1 .dyn b hscont (hlv ▸ hsv) hcl, ?_,
        (validReuseCtor_full hvcb).2.2.2.2.2.2.2.2.2.2.1⟩
      intro j; rw [hbfErased]
      induction b.ctor.arity with
      | zero => rfl
      | succ m ih => simp [List.replicate, refsIn, ih]
  have hsrSlots := reuse_slotVals_erase_sameRefs before.owned.slotRoots state.slotRoots hsv hscont
    (by rw [hΓ'eq]; simpa [Γ₁, Ctx.markDun, Ctx.addUniqOwn] using hweaker₂.rset)
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hext : (fun j => Own.Rc.holdRoots external (owned₁ ++ slotVals') j +
      Own.Rc.refsIn j (sv0 :: vs)) = Own.Rc.holdRoots external (roots ++ slotVals) := by
    funext j
    have h1 := hrefsOwned j
    have h2 := hsrSlots j
    simp only [Own.Rc.holdRoots, Own.Rc.refsIn_append, Own.Rc.refsIn] at h1 h2 ⊢
    omega
  rw [← hext] at inv
  have hliveOnlyArgs : ∀ a ∈ args,
      LiveArg (Fused (cellsTablesOf F P pairs slow).base function) a := fun a ha =>
    liveArgs_of (Rt.Proof.instr_live blockLookup hbody) a (List.mem_cons_of_mem _ ha)
  have hnotfl : ctor.fieldless = false := by simp [Fir.CtorInfo.fieldless]; omega
  have hbodyOk : ArrBodyCtorOk (arrTablesOf P pairs) { ctor, fields := vs } :=
    ⟨.inl ⟨arr_ctorOk_of_validReuseN (pairs := pairs) adm.scopedProgram hct hnz hns hvc, hnotfl⟩,
      before.frame.compatible.args hliveOnlyArgs frameArgs⟩
  have hev' : Own.Plain.evalReuseVal source.env H sv0 ctor args uniq = .ok (v, H') := by
    rw [evalReuseVal_congr (frameArgs.trans ownArgs.symm)]; exact hev
  have hnoElide : Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) source.fn callee
      (.var (slotBase + s) :: args) = false :=
    isElidedRcCall_cellsTablesOf_ge_reuse hge
  rcases cells_reuse_call_step (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
      (source := source) (dst := x) (slotReg := slotBase + s) (g := callee) (args := args)
      (rest' := rest') (cert := (cellsArrL F).cert) (certL := (cellsL F P).cert)
      (sourceEnv := sourceEnv) (H := H)
      before.frame.lookup cursor hnoElide habi.1 habi.2 slotTagged dstTagged hfn halloc hneArr hvc
      hdefs himmT notWord
      (fun h => by
        simp only [cellsTablesOf_eq, NatCells.cellTables, ArrayNative.arrOpWrapperId,
          Option.some.injEq] at h
        have : ArrayNative.arrReuseBase (layoutOf P) ≤ ArrayNative.arrBase (layoutOf P) + 15 + 2 :=
          h ▸ hge
        simp only [ArrayNative.arrReuseBase] at this; omega)
      slotLookup frameArgs (cellsL_cert F P) hkeeps before.shape.envOk hwfArgs
      hden hbodyOk hslot hev' before.frame.bounded inv supply before.frame.env xReal before.running
      callers with
    ⟨addresses', mem', bump', slots', lists', cost, after, hd, hlb, hstep, star, cur, rel⟩ |
      failed
  rotate_left
  · exact CellsResultAt.of_failsHeap failed
  obtain ⟨hvEq, hsize, hcellNew⟩ := evalReuseVal_cell ownArgs hev
  subst hvEq
  -- the frame, heap, shape and activation after the reuse
  have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert x (.loc H.size)) :=
    arr_envBounded_insert (before.frame.bounded.mono hlb.1) (by show H.size < H'.size; omega)
  have nf : tail = [] → ∀ blk, function.blocks[source.blk]? = some blk →
      fusable (cellsTablesOf F P pairs slow).base (useCounts function) blk = none := by
    intro htail
    exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
      (by rw [head, htail]) hout (fun _ _ h => by cases h)
  have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals')) [] := by
    intro l'; have := state.counts l'
    simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
  have hextEq : (fun j => holdRoots external (owned₁ ++ slotVals') j +
      refsIn j [.loc H.size]) = holdRoots external (owned' ++ slotVals') :=
    arr_balance_ext_eq (balance_of_ready hstep.inv.ready) hbalOwned
  have inv' := hstep.inv
  rw [hextEq] at inv'
  have heap' := (CellsHeapState.of_slowHeap inv').1
  -- shapes after the reuse
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  have hdenNew : Own.Proof.Den H' (.loc H.size) (.ctor ctor logical) := by
    have hxAv : Γ'.avail x = true := by
      rw [hΓ'eq]; simp [Ctx.avail_eq, Ctx.markDun, Ctx.addUniqOwn, Ctx.addOwn, Ctx.tokens,
        Src.NatMap.getD, Src.NatMap.get?_insert_self]
    obtain ⟨v', w', hv', hw', hd'⟩ := state.den x hxAv
    rw [Src.NatMap.get?_insert_self] at hv' hw'
    cases hv'; cases hw'; exact hd'
  have hdenFields : Sem.Forall2 (Own.Proof.Den H') vs logical := by
    obtain ⟨_, _, b', hc', hcase⟩ := Own.Proof.den_locN hdenNew
    rw [hcellNew] at hc'; cases hc'
    rcases hcase with ⟨_, _, hEq⟩ | ⟨_, ws', hctorEq, hfl'⟩
    · cases hEq
    · cases hctorEq
      exact toFirList_to_dens
        (Own.Proof.toFirList_ext (Own.Proof.Ext.refl H') (Nat.le_succ H'.size) hfl')
  have hargRep : ∀ a u, a ∈ args → Own.evalArg ownedEnv a = some u →
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (Fir.Shape.argShape ((cellsL F P).cert.fn source.fn) a) u := fun a u ha hu => by
    have h0 := cellsShape_arg_valRepOk before.shape hu (fun y hy => by
      subst hy; exact arr_takeArgs_avail ht y ha)
    have hbu : Own.Plain.Bounded H.size u := by
      cases a with
      | var y => exact before.frame.bounded y u (sub y u hu)
      | lit _ | erased => cases hu; trivial
    exact ValRepOk_preserve heap.arr.ready heap.arr.ordered hstep.kinds hlb.2 h0
      (arr_evalArgs_mem_den ownArgs hdenFields a u ha hu) hbu
  have hne : ctor ≠ Fir.arrInfo vs.length := fun heq => hneArr (by rw [heq]; rfl)
  have hnoArrNew : (arrRepModel H' addresses' mem').asArr (.loc H.size) = none := by
    simp [arrRepModel, hcellNew, hne]
  have hctorNew : (arrRepModel H' addresses' mem').asCtor (.loc H.size) =
      some (ctor.key, vs) := by
    simp [arrRepModel, hcellNew, hne]
  have hshapeAsBind := before.shape.withCode (code' := .bind x (.ctor ctor args) k) rfl
  obtain ⟨hnextCode, hvalOk, hresRep⟩ := cellsShape_ctor_bind hshapeAsBind hwf
    (by rw [cellsL_cert]; exact hparts.allBoxedOk) evaluation halen hpos ownArgs
    hnoArrNew hctorNew hargRep
  have frame' : CellsFrameState F P pairs slow lp addresses' H'
      (funcFirst bodies source.fn sourceFunction) function
      { source with rest := tail, env := source.env.insert x (.loc H.size) } after
      (arrUniqSetsOf F bodies borrows uniqs true) :=
    { lookup := before.frame.lookup
      cursor := ⟨rest', hrest', cur⟩
      env := rel.withRest tail
      below63 := before.frame.below63.insert (cells_below63_immVal hdenNew hvalOk)
      bounded := hbound'
      compatible := before.frame.compatible.bind x trivial
      fused := fun blk hb0 init c a a' hf hr => by rw [nf hr blk hb0] at hf; cases hf
      tested := fun blk hb0 init c a a' hf _ _ hr => by rw [nf hr blk hb0] at hf; cases hf }
  have havailSub : ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true := fun z hneZ hz => by
    rw [hΓ'eq] at hz
    exact hweaker₂.avail (arr_ctx_addUniqOwn_avail_ne hneZ hz)
  have hshape' := CellsShapeState.bind_update hshapeAsBind heap.arr.ready heap.arr.ordered
    hstep.kinds hlb (fun z u hz => before.frame.bounded z u (sub z u hz)) hnextCode hvalOk
    hresRep havailSub (fun z u hneZ ha hz => by
      obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
      rw [Src.NatMap.get?_insert_ne _ _ hneZ] at hv'
      have : v' = u := Option.some.inj (hv'.symm.trans hz)
      subst this
      exact ⟨w', hdw⟩)
  -- the context and activation after the reuse
  have huok' : ArrayUniq.UOk Γ' ((ArrayUniq.eraseArgs uniqVars args).insert x) := by
    rw [hΓ'eq]
    exact (before.uok.takeArgs ht).addUniqOwn x
  have hpnu' : ProjNotIn Γ' ((ArrayUniq.eraseArgs uniqVars args).insert x) := by
    rw [hΓ'eq]
    have hpnu1 : ProjNotIn Γ₁ uniqVars := before.projNotIn
    exact hpnu1.of_insert hweaker₂.projOf (projOf_none_of_fresh before.owned fresh).1
      (fun _ hz => (ProjNotIn.insert_sub hz).imp_left ProjNotIn.eraseArgs_sub)
  have activation : CellsActivation F P pairs slow lp H' addresses' mem' external (live ++ [x])
      Γ' Δ (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x (.loc H.size)) owned' lex
      sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
      { source with rest := tail, env := source.env.insert x (.loc H.size) } after
      borrows uniqs retUniq priv (rslots.erase s) slotVals' jUniqs
      (arrUniqSetsOf F bodies borrows uniqs true) ((ArrayUniq.eraseArgs uniqVars args).insert x)
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns :=
    { owned := state
      typed := typed
      layout := continuation (.loc H.size)
      frame := frame'
      shape := hshape'
      scope := bodyScope
      running := hd
      noToList := fun hno => (code_hasToList_bind (before.noToList hno)).2
      joinsNoToList := before.joinsNoToList
      uok := huok'
      uniqSetsOk := before.uniqSetsOk
      joinsUniqOk := before.joinsUniqOk
      uniqDecsOk := before.uniqDecsOk
      joinsDecsOk := before.joinsDecsOk
      projNotIn := hpnu'
      slotsNonArr := before.slotsNonArr.of_erase before.owned hlb (fun s' hneS hs' => by
        rw [hΓ'eq] at hs'
        simp only [Ctx.markDun, Ctx.addUniqOwn, Ctx.addOwn, hweaker₂.rset, Γ₁,
          Src.NatMap.contains, Src.NatMap.get?_erase, ite_eq_right hneS] at hs'
        exact hs')
      user := before.user }
  exact CellsResultAt.prefix star hreach hpriv ⟨hlb.1, hstep.retained⟩ hlb hstep.kinds
    (Nat.le_add_right _ _)
    (next H' addresses' external retUniq priv (rslots.erase s) slotVals' jUniqs retDun jDuns
      ((ArrayUniq.eraseArgs uniqVars args).insert x) (live ++ [x]) Γ' Δ
      (sourceEnv.insert x (.ctor ctor logical)) (ownedEnv.insert x (.loc H.size)) owned' lex
      ownedJoins sourceFunction function
      { source with rest := tail, env := source.env.insert x (.loc H.size) } after mem' context
      base bump' limit regionBytes slots' lists' callers sourceLookup activation heap')

end RcReuse

end IxCC.Cfg.Rc.Proof.Array.Cells
