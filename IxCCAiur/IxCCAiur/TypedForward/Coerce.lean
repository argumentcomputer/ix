import IxCCAiur.TypedForward.World

set_option autoImplicit false

namespace IxCC.AiurBackend.TypedForward

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env
  evalArgs lookupJ projVal boolVal evalRhs evalCall bindAll primResult natArgs)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape DataDecl)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk ArgOk ArgsOk ParamsOk
  PrimOk RhsOk CodeOk AltsOk OptOk Checked)
open IxCC.AiurBackend.Lower
  (Ty Expr Pat Fn natLimit natDigits moduleName qualified objName bytesName objQName bytesQName
   objTy bytesTy funName entryName jpFunName localName entryParamName ctorNameOf
   allDistinct objCtorNames mk natE erasedE bytesE strE pN pC callE vE litE letE seqE
   matchE addE subE assertion trapE wordE qualifyName qualifyTy qualifyExpr qualifyPat
   qualifyExprF qualifyPatF isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   AllLocalLt qualifyName_obj ctorEntry?_sound ctorEntry?_complete ctorNameOf_inj_of_nodup
   localName_inj entryParamName_inj qualifyName_funName qualifyName_jpFunName qualifyName_entryName
   qualifyName_u64_from_field qualifyName_u64_to_field qualifyName_u64_and qualifyName_u64_or
   qualifyName_u64_xor)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.World
open IxCC.AiurBackend.Backward
  (BytesRep VR VRs EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN EvalCapArgs)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.InlineFuseProof
  (isEnumFreeCoreTy isEnumFreeCoreTyList isEnumFreeCoreTyList_iff wellFormed_of_enumFreeCoreTy
   WorldProvidesFnTyped worldProvidesFnTyped_of_findFunction)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (u32CoreTy checkFnTyped worldProvidesFnTyped_of_checkFnTyped
   source_typed_array4 source_typed_array8 source_typed_tuple2
   prepare_u8_range_pair_source evalFnN_u8_range_pair_source
   prepare_u8_raw_xor_source evalFnN_u8_raw_xor_source)

/-! ## Section 3: Whole-Program Forward Simulation (`IxCC.Fir → Aiur Source`) -/

/-! ### Section 3A: Demand/Tier Facts, Forward Peephole, Data Coercions & `coerceE` -/

section ForwardCore

variable {F : Type} [Field F] [DecidableEq F]

/-! #### Demand & Linking-Tier Extraction Lemmas -/

/-- Whenever `lp.demand` demands ANY range-checked 56-bit arithmetic helper,
`lp.tier ≠ .none` (so `fw.byteCheck` supplies `ByteCheckFwd`). -/
theorem lp_tier_ne_none_of_usesRangeCheck {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lp)
    (hrc : (lp.demand.needCheckU56 || lp.demand.needCheckU16 || lp.demand.needCheckU24 ||
            lp.demand.needSubBorrow56 || lp.demand.needMul56 || lp.demand.needDivMod56) = true) :
    lp.tier ≠ .none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem, _, _, htier, _⟩ := typedLowerProgram_inv hlow
  rw [← hdem] at htier
  rw [htier]
  split
  · decide
  · split
    · decide
    · unfold tableTier
      simp only [hrc, Bool.or_true, ↓reduceIte]
      split
      · decide
      · split
        · decide
        · cases sched.rangeCheck <;> decide

/-- Whenever `lp.demand.needU64Bitwise = true`, `lp.tier = .u64` (so `fw.u8u64` supplies
`U8U64FwdContracts`). -/
theorem lp_tier_eq_u64_of_needU64Bitwise {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lp)
    (h64 : lp.demand.needU64Bitwise = true) :
    lp.tier = .u64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hdem, _, _, htier, _⟩ := typedLowerProgram_inv hlow
  rw [← hdem] at htier
  rw [htier]
  split <;> rfl

theorem tBind_ok_inv {α β : Type} {m : TLowerM α} {f : α → TLowerM β}
    {st st' : TState} {b : β} (h : (m >>= f) st = .ok (b, st')) :
    ∃ a st1, m st = .ok (a, st1) ∧ f a st1 = .ok (b, st') := by
  simp only [bind, StateT.bind, Except.bind] at h
  cases hm : m st with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem forIn_list_step {α : Type} {f : α → TLowerM Unit}
    (hstep : ∀ a s, ∃ s', f a s = .ok ((), s') ∧ DemandLe s.demand s'.demand) :
    ∀ (xs : List α) (s0 : TState),
      ∃ s1, (forIn (m := TLowerM) xs PUnit.unit
          (fun a _ => do f a; pure (ForInStep.yield PUnit.unit))) s0 =
        .ok (PUnit.unit, s1) ∧ DemandLe s0.demand s1.demand
  | [], s0 => ⟨s0, rfl, DemandLe.refl _⟩
  | hd :: tl, s0 => by
    obtain ⟨s1, h1, hle1⟩ := hstep hd s0
    obtain ⟨s2, h2, hle2⟩ := forIn_list_step hstep tl s1
    refine ⟨s2, ?_, hle1.trans hle2⟩
    simp only [forIn, List.forIn'_cons, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
    rw [h1]
    exact h2

private theorem forIn_list_demand_obj {α : Type} {f : α → TLowerM Unit}
    (hstep : ∀ a s, ∃ s', f a s = .ok ((), s') ∧ DemandLe s.demand s'.demand)
    (P : α → Prop)
    (hmark : ∀ a s s', P a → f a s = .ok ((), s') → s'.demand.needObj = true) :
    ∀ (xs : List α) (s s' : TState),
      (forIn (m := TLowerM) xs PUnit.unit
        (fun a _ => do f a; pure (ForInStep.yield PUnit.unit))) s =
        .ok (PUnit.unit, s') →
      DemandLe s.demand s'.demand ∧
      (∀ a ∈ xs, P a → s'.demand.needObj = true) := by
  intro xs
  induction xs with
  | nil =>
    intro s s' h
    simp only [forIn, List.forIn'_nil, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨DemandLe.refl _, fun _ hm => by cases hm⟩
  | cons hd tl ih =>
    intro s s' h
    simp only [forIn, List.forIn'_cons, bind, StateT.bind, Except.bind,
      pure, StateT.pure, Except.pure] at h
    obtain ⟨s1, h1, hle1⟩ := hstep hd s
    rw [h1] at h
    obtain ⟨hle2, hmem2⟩ := ih s1 s' h
    refine ⟨hle1.trans hle2, fun a ha hPa => ?_⟩
    rcases List.mem_cons.mp ha with rfl | htl
    · exact hle2.needObj (hmark a s s1 hPa h1)
    · exact hmem2 a htl hPa

private theorem mapM_tFunE_demandLe {cx : TCx} {wraps : List PtrEqReflect.PtrEqWrapSpec} :
    ∀ (fs : List (FunId × Fun)) (s s' : TState) (gs : List (List Lower.Fn)),
      fs.mapM (m := TLowerM) (fun (f, fd) => tFunE cx f fd (wraps.find? (·.fid == f))) s = .ok (gs, s') →
      DemandLe s.demand s'.demand
  | [], s, s', _, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact DemandLe.refl _
  | (f, fd) :: tl, s, s', gs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨g1, s1, h1, h⟩ := tBind_ok_inv h
    obtain ⟨g2, s2, h2, h⟩ := tBind_ok_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact (tFunE_spec h1).1.demand.trans (mapM_tFunE_demandLe tl s1 s2 g2 h2)

private theorem mapM_tEntryE_demandLe {cx : TCx} :
    ∀ (es : List (Nat × FunId)) (s s' : TState) (rs : List (Lower.Fn × Rep)),
      es.mapM (m := TLowerM) (fun (i, f) => tEntryE cx i f) s = .ok (rs, s') →
      DemandLe s.demand s'.demand
  | [], s, s', _, h => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact DemandLe.refl _
  | (i, f) :: tl, s, s', rs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨r1, s1, h1, h⟩ := tBind_ok_inv h
    obtain ⟨r2, s2, h2, h⟩ := tBind_ok_inv h
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact (tEntryE_spec h1).1.demand.trans (mapM_tEntryE_demandLe tl s1 s2 r2 h2)

/-- Every `.obj` field occurring inside any valid `DataDecl` sets `lp.demand.needObj = true`
during `TypedLower.lowerProgram`. -/
theorem dataFieldsNeedObj_of_lowerProgram {P : Program} {cert : ShapeCert}
    {sched : CircuitSchedule} {lp : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lp) :
    ∀ did D, validData P cert did = true → cert.data? did = some D →
      ∀ c fl, (c, fl) ∈ D.ctors → ∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .obj →
      lp.demand.needObj = true := by
  have hPoly :
      ∀ (fMark : Rep → TLowerM Unit),
        (∀ r s, ∃ s', fMark r s = .ok ((), s') ∧ DemandLe s.demand s'.demand ∧
          (r = .obj → s'.demand.needObj = true)) →
        (do
          unless allDistinct (P.ctors.map fun c : Lam.CtorInfo => c.key) do
            throw "duplicate constructor key in constructor table"
          unless allDistinct (objCtorNames P) do
            throw "duplicate constructor name in constructor table"
          let feat := scanFeatures P
          let ptrEqPlan := PtrEqReflect.discoverPtrEqPlan P cert feat sched
          let cx : TCx := { P, cert, feat, sched }
          let ((fns, entriesWithReps), st) ← (do
            for entry in cx.cert.datas.zipIdx do
              let D : IxCC.Shape.DataDecl CtorKey := entry.1
              let d : Nat := entry.2
              if validData cx.P cx.cert d then
                for (_, fl) in D.ctors do
                  for sh in fl do
                    fMark (cx.rep sh)
            let fnGroups ← P.funList.mapM fun (f, fd) =>
              tFunE cx f fd (ptrEqPlan.wraps.find? (·.fid == f))
            let entries ← ((List.range P.exports.length).zip P.exports).mapM fun (i, f) => tEntryE cx i f
            pure (fnGroups.flatten, entries) : TLowerM _).run {}
          let d := st.demand
          let usesRangeCheck :=
            d.needCheckU56 || d.needCheckU16 || d.needCheckU24 || d.needSubBorrow56 ||
            d.needMul56 || d.needDivMod56
          let tier : TableTier :=
            if !sched.demandLink then TableTier.u64
            else if d.needU64Bitwise then TableTier.u64
            else tableTier feat sched usesRangeCheck
          let usePair := tier == TableTier.u32 || tier == TableTier.u64
          let helpers := demandedHelpers d usePair ++ demandedDataCoerceFns cx d
          let enums :=
            enumDecls cx ++
            dataDecls cx ++
            (if d.needBytes || d.needObj then [Lower.bytesEnumDecl] else []) ++
            (if d.needObj then [Lower.objEnumDecl P] else [])
          let fns := fns.map IxCC.AiurBackend.Peephole.rewriteFn
          return ({
            program := { functions := entriesWithReps.map Prod.fst ++ fns ++ helpers, enums }
            tier
            exportReps := entriesWithReps.map Prod.snd
            demand := d
            cert
          } : LoweredProgram)) = .ok lp →
        ∀ did D, validData P cert did = true → cert.data? did = some D →
          ∀ c fl, (c, fl) ∈ D.ctors → ∀ sh ∈ fl, repOf P cert (scanFeatures P) sh = .obj →
          lp.demand.needObj = true := by
    intro fMark hfMark h
    have hThrowE : ∀ {α : Type} (msg : String), (throw msg : Except String α) = .error msg := fun _ => rfl
    simp only [bind, Except.bind, pure, Except.pure, StateT.run, hThrowE] at h
    cases hk1 : allDistinct (P.ctors.map fun c : Lam.CtorInfo => c.key) with
    | false => simp [hk1] at h
    | true =>
      simp only [hk1, ↓reduceIte] at h
      cases hk2 : allDistinct (objCtorNames P) with
      | false => simp [hk2] at h
      | true =>
        simp only [hk2, ↓reduceIte] at h
        let feat := scanFeatures P
        let ptrEqPlan := PtrEqReflect.discoverPtrEqPlan P cert feat sched
        let cx : TCx := { P, cert, feat, sched }
        let stepShape : Shape → TLowerM Unit := fun sh => fMark (cx.rep sh)
        let stepCtor : CtorKey × List Shape → TLowerM Unit := fun p =>
          forIn (m := TLowerM) p.2 PUnit.unit fun sh _ => do stepShape sh; pure (.yield PUnit.unit)
        let stepEntry : DataDecl CtorKey × Nat → TLowerM Unit := fun entry =>
          if validData cx.P cx.cert entry.2 then
            forIn (m := TLowerM) entry.1.ctors PUnit.unit fun p _ => do stepCtor p; pure (.yield PUnit.unit)
          else pure PUnit.unit
        have hshStep : ∀ sh s0, ∃ s1, stepShape sh s0 = .ok ((), s1) ∧ DemandLe s0.demand s1.demand :=
          fun sh s0 => let ⟨s1, ha, hb, _⟩ := hfMark (cx.rep sh) s0; ⟨s1, ha, hb⟩
        have hctStep : ∀ p s0, ∃ s1, stepCtor p s0 = .ok ((), s1) ∧ DemandLe s0.demand s1.demand :=
          fun p s0 => forIn_list_step hshStep p.2 s0
        have hEntryStep : ∀ entry s0, ∃ s1, stepEntry entry s0 = .ok ((), s1) ∧ DemandLe s0.demand s1.demand := by
          intro entry s0
          simp only [stepEntry]
          by_cases hv : validData cx.P cx.cert entry.2 = true
          · simp only [hv, ↓reduceIte]; exact forIn_list_step hctStep entry.1.ctors s0
          · simp only [hv, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure]
            exact ⟨s0, rfl, DemandLe.refl _⟩
        obtain ⟨st0, h0, _⟩ := forIn_list_step hEntryStep cx.cert.datas.zipIdx {}
        have h0match : (forIn (m := TLowerM) cx.cert.datas.zipIdx PUnit.unit
            (fun entry _ =>
              if validData cx.P cx.cert entry.2 = true then
                StateT.bind
                  (forIn (m := TLowerM) entry.1.ctors PUnit.unit fun p _ =>
                    StateT.bind
                      (forIn (m := TLowerM) p.2 PUnit.unit fun sh _ =>
                        StateT.bind (fMark (cx.rep sh)) fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                      fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                  fun _ => StateT.pure (ForInStep.yield PUnit.unit)
              else StateT.pure (ForInStep.yield PUnit.unit))) {} = .ok (PUnit.unit, st0) := by
          have hfunEq :
              (fun (entry : DataDecl CtorKey × Nat) (_ : PUnit) =>
                if validData cx.P cx.cert entry.2 = true then
                  StateT.bind
                    (forIn (m := TLowerM) entry.1.ctors PUnit.unit fun p _ =>
                      StateT.bind
                        (forIn (m := TLowerM) p.2 PUnit.unit fun sh _ =>
                          StateT.bind (fMark (cx.rep sh)) fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                        fun _ => StateT.pure (ForInStep.yield PUnit.unit))
                    fun _ => StateT.pure (ForInStep.yield PUnit.unit)
                else StateT.pure (ForInStep.yield PUnit.unit)) =
              (fun (entry : DataDecl CtorKey × Nat) (_ : PUnit) => do
                stepEntry entry; pure (ForInStep.yield PUnit.unit)) := by
            funext entry _
            simp only [stepEntry]
            split <;> rfl
          rw [hfunEq]
          exact h0
        simp only [StateT.bind, bind, Except.bind] at h
        rw [h0match] at h
        dsimp only at h
        cases h1 : P.funList.mapM (m := TLowerM) (fun x => tFunE { P := P, cert := cert, feat := scanFeatures P, sched := sched } x.1 x.2 (List.find? (fun x_1 => x_1.fid == x.1) (PtrEqReflect.discoverPtrEqPlan P cert (scanFeatures P) sched).wraps)) st0 with
        | error _ => rw [h1] at h; cases h
        | ok p1 =>
          rcases p1 with ⟨fnGroups, st1⟩
          rw [h1] at h
          dsimp only at h
          cases h2 : ((List.range P.exports.length).zip P.exports).mapM (m := TLowerM) (fun x => tEntryE { P := P, cert := cert, feat := scanFeatures P, sched := sched } x.1 x.2) st1 with
          | error _ => rw [h2] at h; cases h
          | ok p2 =>
            rcases p2 with ⟨entries, st2⟩
            rw [h2] at h
            simp only [StateT.pure, pure, Except.pure, Except.ok.injEq] at h
            subst h
            have hle12 : DemandLe st0.demand st2.demand :=
              (mapM_tFunE_demandLe P.funList st0 st1 fnGroups h1).trans
                (mapM_tEntryE_demandLe _ st1 st2 entries h2)
            have hmarkEntry : ∀ (entry : DataDecl CtorKey × Nat) (s s' : TState),
                (validData cx.P cx.cert entry.2 = true ∧
                  ∃ c fl, (c, fl) ∈ entry.1.ctors ∧ ∃ sh ∈ fl, cx.rep sh = .obj) →
                stepEntry entry s = .ok (PUnit.unit, s') →
                s'.demand.needObj = true := by
              intro entry s s' ⟨hv, c, fl, hflMem, sh, hshMem, hobj⟩ hm
              simp only [stepEntry, hv, ↓reduceIte] at hm
              have hflMark : ∀ (p : CtorKey × List Shape) (sa sb : TState),
                  (∃ sh0 ∈ p.2, cx.rep sh0 = .obj) →
                  stepCtor p sa = .ok (PUnit.unit, sb) →
                  sb.demand.needObj = true := by
                intro p sa sb ⟨sh0, hsh0, hobj0⟩ hrun
                exact (forIn_list_demand_obj hshStep (fun sh1 => cx.rep sh1 = .obj)
                  (fun sh1 s0 s1 hEq hrun1 => by
                    obtain ⟨s1', h1', _, hmo⟩ := hfMark (cx.rep sh1) s0
                    dsimp only [stepShape] at hrun1
                    rw [hrun1] at h1'; cases h1'; exact hmo hEq)
                  p.2 sa sb hrun).2 sh0 hsh0 hobj0
              exact (forIn_list_demand_obj hctStep (fun p => ∃ sh0 ∈ p.2, cx.rep sh0 = .obj)
                hflMark entry.1.ctors s s' hm).2 (c, fl) hflMem ⟨sh, hshMem, hobj⟩
            have hres := (forIn_list_demand_obj hEntryStep
              (fun entry => validData cx.P cx.cert entry.2 = true ∧
                ∃ c fl, (c, fl) ∈ entry.1.ctors ∧ ∃ sh ∈ fl, cx.rep sh = .obj)
              hmarkEntry cx.cert.datas.zipIdx {} st0 h0).2
            intro did D hv hD c fl hflMem sh hshMem hobj
            have hmemZip : (D, did) ∈ cx.cert.datas.zipIdx := by
              have hget : cx.cert.datas.zipIdx[did]? = some (D, did) := by
                rw [List.getElem?_zipIdx]
                change (cert.data? did).map (fun x => (x, 0 + did)) = some (D, did)
                rw [hD]; simp
              exact List.mem_of_getElem? hget
            exact hle12.needObj (hres (D, did) hmemZip ⟨hv, c, fl, hflMem, sh, hshMem, hobj⟩)
  refine hPoly _ ?_ hlow
  intro r s
  cases r with
  | obj =>
    refine ⟨{ s with demand := { s.demand with needObj := true } }, rfl, ?_, fun _ => rfl⟩
    constructor <;> first | exact id | (intro _; rfl)
  | w64 =>
    refine ⟨{ s with demand := { s.demand with needU64Bitwise := true } }, rfl, ?_, fun h => by cases h⟩
    constructor <;> first | exact id | (intro _; rfl)
  | _ => exact ⟨s, rfl, DemandLe.refl _, fun h => by cases h⟩

theorem repOf_eq_data_valid_fwd {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {d : Nat} (h : repOf P cert feat s = .data d) :
    validData P cert d = true := by
  cases s with
  | data d' =>
    simp only [repOf] at h
    by_cases hv : validData P cert d' = true
    · simp only [hv, ↓reduceIte, Rep.data.injEq] at h; exact h ▸ hv
    · simp [hv] at h
  | natLt _ =>
    simp only [repOf] at h
    split at h <;> first | cases h | (split at h <;> first | cases h | (split at h <;> cases h))
  | «enum» _ => simp only [repOf] at h; split at h <;> cases h
  | word w => cases w <;> simp [repOf] at h
  | _ => simp [repOf] at h

/-- `tFunE` marks `needObj = true` whenever any parameter representation of `fid` is `.obj`. -/
theorem tFunE_paramNeedObj {cx : TCx} {fid : FunId} {fd : Fun}
    {ptrEqWrap? : Option PtrEqReflect.PtrEqWrapSpec} {st st' : TState} {fns : List Lower.Fn}
    (h : tFunE cx fid fd ptrEqWrap? st = .ok (fns, st'))
    {p : Var} (hp : p ∈ fd.params.map Prod.fst)
    (hobj : cx.rep ((cx.funShapes fid).var p) = .obj) :
    st'.demand.needObj = true := by
  have hPoly :
      ∀ (fMark : Rep → TLowerM Unit) (fFresh : Nat → TLowerM (List String))
        (fBV : TVarMap → List Var → List (String × Rep) → TVarMap),
        (∀ r s, ∃ s', fMark r s = .ok ((), s') ∧ DemandLe s.demand s'.demand ∧
          (r = .obj → s'.demand.needObj = true)) →
        (∀ n s, ∃ pns s', fFresh n s = .ok (pns, s') ∧ s'.demand = s.demand) →
        (do
          let fsh := cx.funShapes fid
          let paramReps := (fd.params.map Prod.fst).map fun p => cx.rep (fsh.var p)
          let retR := cx.rep fsh.ret
          for pr in paramReps do fMark pr
          fMark retR
          let paramNames ← fFresh fd.params.length
          let vm := fBV [] (fd.params.map Prod.fst) (paramNames.zip paramReps)
          let initOffs : OffMap :=
            ((fd.params.map Prod.fst).zip (paramNames.zip paramReps)).filterMap fun (p, nm, r) =>
              match r with | Rep.nat _ => some (p, (nm, 0)) | _ => none
          let prevLifted := (← get).lifted
          modify fun (st0 : TState) => { st0 with lifted := [] }
          let body ← tCodeE cx fid fsh retR vm [] [] initOffs [] fd.body
          let liftedHere := (← get).lifted
          modify fun (st0 : TState) => { st0 with lifted := prevLifted }
          return tFunBuildFns cx fid fd ptrEqWrap? paramNames paramReps retR body liftedHere) st = .ok (fns, st') →
        st'.demand.needObj = true := by
    intro fMark fFresh fBV hfMark hfFresh hrun
    let paramReps := (fd.params.map (·.1)).map fun p => cx.rep ((cx.funShapes fid).var p)
    obtain ⟨_, s1, h0, hrun⟩ := tBind_ok_inv hrun
    have hobj1 : s1.demand.needObj = true := by
      have hm := (forIn_list_demand_obj
        (f := fMark)
        (fun r s => let ⟨s', ha, hb, _⟩ := hfMark r s; ⟨s', ha, hb⟩)
        (fun r => r = .obj)
        (fun r s s' hEq hr => by
          obtain ⟨s'', h1', _, h2'⟩ := hfMark r s; rw [hr] at h1'; cases h1'; exact h2' hEq)
        paramReps st s1 h0).2
      exact hm .obj (List.mem_map.mpr ⟨p, hp, hobj⟩) rfl
    obtain ⟨_, s2, h1, hrun⟩ := tBind_ok_inv hrun
    obtain ⟨s2', h1', hle2, _⟩ := hfMark _ s1
    rw [h1] at h1'; cases h1'
    obtain ⟨pns, s3, h2, hrun⟩ := tBind_ok_inv hrun
    obtain ⟨pns', s3', h2', hs3Dem⟩ := hfFresh fd.params.length s2
    rw [h2] at h2'; cases h2'
    obtain ⟨_, s3a, hget1, hrun⟩ := tBind_ok_inv hrun
    simp only [get, getThe, MonadStateOf.get, StateT.get] at hget1
    obtain ⟨rfl, rfl⟩ := hget1
    obtain ⟨_, s3b, hmod1, hrun⟩ := tBind_ok_inv hrun
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at hmod1
    obtain ⟨_, rfl⟩ := hmod1
    obtain ⟨body, s4, h3, hrun⟩ := tBind_ok_inv hrun
    obtain ⟨_, s4a, hget2, hrun⟩ := tBind_ok_inv hrun
    simp only [get, getThe, MonadStateOf.get, StateT.get] at hget2
    obtain ⟨rfl, rfl⟩ := hget2
    obtain ⟨_, s4b, hmod2, hrun⟩ := tBind_ok_inv hrun
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at hmod2
    obtain ⟨_, rfl⟩ := hmod2
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨_, rfl⟩ := hrun
    have hleCode := (tCodeE_spec h3).1.demand
    apply hleCode.needObj
    change s3.demand.needObj = true
    rw [hs3Dem]
    exact hle2.needObj hobj1
  have hFreshStep : ∀ (fFL : Nat → TLowerM (List String)),
      (∀ s, fFL 0 s = .ok ([], s)) →
      (∀ n s, fFL (n + 1) s = (fFL n { s with nextLocal := s.nextLocal + 1 }).bind
        fun (t, s') => .ok (localName s.nextLocal :: t, s')) →
      ∀ n s, ∃ pns s', fFL n s = .ok (pns, s') ∧ s'.demand = s.demand := by
    intro fFL h0 hS n
    induction n with
    | zero => intro s; exact ⟨[], s, h0 s, rfl⟩
    | succ n ih =>
      intro s
      obtain ⟨t, s', ht, hdem⟩ := ih { s with nextLocal := s.nextLocal + 1 }
      exact ⟨localName s.nextLocal :: t, s', by rw [hS, ht]; rfl, hdem⟩
  refine hPoly _ _ _ ?_ ?_ h
  · intro r s
    cases r with
    | obj =>
      refine ⟨{ s with demand := { s.demand with needObj := true } }, rfl, ?_, fun _ => rfl⟩
      constructor <;> first | exact id | (intro _; rfl)
    | w64 =>
      refine ⟨{ s with demand := { s.demand with needU64Bitwise := true } }, rfl, ?_, fun h => by cases h⟩
      constructor <;> first | exact id | (intro _; rfl)
    | _ => exact ⟨s, rfl, DemandLe.refl _, fun h => by cases h⟩
  · exact hFreshStep _ (fun _ => rfl) (fun _ _ => rfl)

/-! #### Forward Peephole Simulation (`isCleanNoU32`) -/

private theorem fwd_extractU32Const?_of_clean {env : Peephole.ConstEnv} {e : Lower.Expr} {k : Nat}
    (hc : isCleanNoU32 e = true) (h : Peephole.extractU32Const? env e = some k) :
    (∃ c, e = .literal c) ∨ (∃ nm, e = .var nm ∧ env.lookup nm = some k) := by
  unfold Peephole.extractU32Const? at h
  split at h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl, h⟩
  · next nm c =>
    simp only [isCleanNoU32, Bool.and_eq_true, Bool.not_eq_true'] at hc
    split at h
    · next hnm =>
      simp only [Peephole.isU32OfFieldName, Bool.or_eq_true, beq_iff_eq] at hnm
      rcases hnm with (rfl | rfl) | rfl <;> simp [isPeepholeU32Name] at hc
    · cases h
  · simp [isCleanNoU32, isPeepholeU32Name] at hc
  · simp [isCleanNoU32, isPeepholeU32Name] at hc
  · cases h

private theorem fwd_tryFuseCall_eq_none_of_clean {env : Peephole.ConstEnv} {nm : String}
    {ts : Option (List Lower.Ty)} {xs : List Lower.Expr}
    (hnm : isPeepholeU32Name nm = false) :
    Peephole.tryFuseCall env nm ts xs = none := by
  unfold Peephole.tryFuseCall
  split
  · have hadd : (nm == "UInt32::add") = false := by
      cases h : nm == "UInt32::add"
      · rfl
      · exfalso; rw [beq_iff_eq] at h; subst h; simp [isPeepholeU32Name] at hnm
    have hor : (nm == "UInt32::or") = false := by
      cases h : nm == "UInt32::or"
      · rfl
      · exfalso; rw [beq_iff_eq] at h; subst h; simp [isPeepholeU32Name] at hnm
    have hsh : (Peephole.isShrName nm || Peephole.isShlName nm) = false := by
      cases h : Peephole.isShrName nm || Peephole.isShlName nm
      · rfl
      · exfalso
        simp only [Bool.or_eq_true, Peephole.isShrName, Peephole.isShlName, beq_iff_eq] at h
        rcases h with (rfl | rfl) | (rfl | rfl) <;> simp [isPeepholeU32Name] at hnm
    simp [hadd, hor, hsh]
  · rfl

private theorem fwd_matchAdd_eq_none_of_clean {e : Lower.Expr} (hc : isCleanNoU32 e = true) :
    Peephole.matchAdd e = none := by
  unfold Peephole.matchAdd; split
  · simp [isCleanNoU32, isPeepholeU32Name] at hc
  · rfl

private theorem fwd_matchXor_eq_none_of_clean {e : Lower.Expr} (hc : isCleanNoU32 e = true) :
    Peephole.matchXor e = none := by
  unfold Peephole.matchXor; split
  · simp [isCleanNoU32, isPeepholeU32Name] at hc
  · rfl

private theorem fwd_matchShiftConst_eq_none_of_clean {env : Peephole.ConstEnv} {e : Lower.Expr}
    (hc : isCleanNoU32 e = true) : Peephole.matchShiftConst env e = none := by
  unfold Peephole.matchShiftConst; split
  · next fnm _ _ =>
    simp only [isCleanNoU32, Bool.and_eq_true, Bool.not_eq_true'] at hc
    by_cases h1 : Peephole.isShrName fnm = true
    · simp only [Peephole.isShrName, Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with rfl | rfl <;> simp [isPeepholeU32Name] at hc
    · by_cases h2 : Peephole.isShlName fnm = true
      · simp only [Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at h2
        rcases h2 with rfl | rfl <;> simp [isPeepholeU32Name] at hc
      · simp [h1, h2]
  · rfl

private theorem fwd_tryFuseLet_of_clean {env : Peephole.ConstEnv} {nm : String} {v b : Lower.Expr}
    (hv : isCleanNoU32 v = true) :
    Peephole.tryFuseLet env nm v b = Peephole.tryDropDeadConst env nm v b := by
  unfold Peephole.tryFuseLet
  cases hd : Peephole.tryDropDeadConst env nm v b with
  | some e => rfl
  | none =>
    have hadd : Peephole.tryFuseLetAdd3 nm v b = none := by
      unfold Peephole.tryFuseLetAdd3; rw [fwd_matchAdd_eq_none_of_clean hv]
    have hrot : Peephole.tryFuseLetRotr env nm v b = none := by
      unfold Peephole.tryFuseLetRotr; rw [fwd_matchShiftConst_eq_none_of_clean hv]
    have hxr4 : Peephole.tryFuseLetXorRotr4 env nm v b = none := by
      unfold Peephole.tryFuseLetXorRotr4; rw [fwd_matchXor_eq_none_of_clean hv]
    have hxrh : Peephole.tryFuseLetXorRotrHalf env nm v b = none := by
      unfold Peephole.tryFuseLetXorRotrHalf; rw [fwd_matchXor_eq_none_of_clean hv]
    simp [hadd, hrot, hxr4, hxrh]

omit [DecidableEq F] in
theorem map_qualifyExprF_fwd (xs : List Lower.Expr) :
    List.map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) (List.map qualifyExpr xs) =
      xs.map (qualifyExprF F) := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, ih]; rfl

omit [DecidableEq F] in
theorem map_qualifyArmsF_fwd (arms : List (Lower.Pat × Lower.Expr)) :
    List.map (fun arm => (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) arm.1,
        Aiur.Generic.Expr.map (Nat.cast : Nat → F) arm.2))
      (List.map (fun arm => (qualifyPat arm.1, qualifyExpr arm.2)) arms) =
      arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
  induction arms with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, ih]; rfl

mutual

/-- **Forward Peephole Simulation (`fuseExpr` on `isCleanNoU32`)**:
any `EvalExprN` derivation of a clean non-`UInt32` expression `e` pushes forward to an
`EvalExprN` derivation of `Peephole.fuseExpr env e` at identical depth `d`, value `r`, and heap `h'`. -/
theorem evalExprN_to_fuseExpr_clean {world : World F} {d : Nat} :
    ∀ {env : Peephole.ConstEnv} {e : Lower.Expr} {locals : Environment F Nat}
      {h h' : Heap F} {r : SourceValue F},
      isCleanNoU32 e = true →
      EvalExprN world d [] locals (qualifyExprF F e) h r h' →
      EvalExprN world d [] locals (qualifyExprF F (Peephole.fuseExpr env e)) h r h'
  | _, .control .., _, _, _, _, hc, _ | _, .global .., _, _, _, _, hc, _ => by
    simp [isCleanNoU32] at hc
  | _, .literal _, _, _, _, _, _, ev => ev
  | _, .var _, _, _, _, _, _, ev => ev
  | _, .tuple xs, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF_fwd] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_to_fuseList_clean hc items)
  | _, .array xs, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF_fwd] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_to_fuseList_clean hc items)
  | _, .repeat x n, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_to_fuseExpr_clean hc item)
  | _, .index x i, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_to_fuseExpr_clean hc item) hp
  | _, .slice x s t, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_to_fuseExpr_clean hc item) hs
  | _, .builtin op xs, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF_fwd] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_to_fuseList_clean hc items) ha
  | _, .update ps xs, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF_fwd] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_to_fuseList_clean hc items) ha
  | _, .record hd xs, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF_fwd] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_to_fuseList_clean hc items)
  | _, .member x f, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_to_fuseExpr_clean hc item) hp
  | _, .construct n ts c xs, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF_fwd] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_to_fuseList_clean hc items)
  | _, .constructAs ps t c xs, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF_fwd] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_to_fuseList_clean hc items)
  | _, .project x i, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_to_fuseExpr_clean hc item) hp
  | _, .store x, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_to_fuseExpr_clean hc item)
  | _, .load x, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_to_fuseExpr_clean hc item) hl
  | _, .hint t x ch, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_to_fuseExpr_clean hc item) ht
  | _, .neg x, _, _, _, _, hc, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_to_fuseExpr_clean hc item) hop
  | _, .binary op l r, _, _, _, _, hc, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary (evalExprN_to_fuseExpr_clean hc.1 el)
        (evalExprN_to_fuseExpr_clean hc.2 er) hop
  | _, .call nm ts xs, _, _, _, _, hc, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Peephole.fuseExpr, fwd_tryFuseCall_eq_none_of_clean hc.1, Option.getD_none,
      qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF_fwd] at ev ⊢
    cases ev with | call hlt items hcal => exact .call hlt (evalArgsN_to_fuseList_clean hc.2 items) hcal
  | env, .letValue p v b, locals, h, h', r, hc, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hv⟩, hcb⟩ := hc
    have hv' : isCleanNoU32 (Peephole.fuseExpr env v) = true := isCleanNoU32_fuseExpr env hv
    cases p with
    | bind nm =>
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
        qualifyPat, Aiur.Generic.Pattern.map] at ev
      cases ev with
      | letValue evV hmP evB =>
        rename_i vVal hm bindings
        simp only [World.matchPattern, matchPatternWith, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq] at hmP
        subst hmP
        have evV' := evalExprN_to_fuseExpr_clean (env := env) hv evV
        simp only [Peephole.fuseExpr]
        rw [fwd_tryFuseLet_of_clean hv']
        unfold Peephole.tryDropDeadConst
        cases hce : Peephole.extractU32Const? env (Peephole.fuseExpr env v) with
        | none =>
          simp only [Option.getD_none, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            qualifyPat, Aiur.Generic.Pattern.map]
          exact .letValue (bindings := [(nm, _)]) evV'
            (by simp [World.matchPattern, matchPatternWith])
            (evalExprN_to_fuseExpr_clean hcb evB)
        | some k0 =>
          have hcb' : isCleanNoU32 (Peephole.fuseExpr ((nm, k0) :: Peephole.envRemove [nm] env) b) = true :=
            isCleanNoU32_fuseExpr _ hcb
          have evB' := evalExprN_to_fuseExpr_clean (env := (nm, k0) :: Peephole.envRemove [nm] env) hcb evB
          by_cases hfree : Peephole.occursFree nm (Peephole.fuseExpr ((nm, k0) :: Peephole.envRemove [nm] env) b) = false
          · simp only [hfree, Bool.not_false, ↓reduceIte, Option.getD_some]
            have hheapEq : hm = h := by
              rcases fwd_extractU32Const?_of_clean hv' hce with ⟨c, hveq⟩ | ⟨y, hveq, _⟩
              · rw [hveq] at evV'; simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV'
                cases evV'; rfl
              · rw [hveq] at evV'; simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evV'
                cases evV'; rfl
            rw [hheapEq] at evB'
            apply evalExprN_localsAgree hcb' _ evB'
            intro x hx
            have hne : nm ≠ x := fun heq => by subst heq; rw [hx] at hfree; cases hfree
            simp [beq_false_of_ne hne]
          · have hft : Peephole.occursFree nm (Peephole.fuseExpr ((nm, k0) :: Peephole.envRemove [nm] env) b) = true :=
              Bool.eq_true_of_not_eq_false hfree
            simp only [hft, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
              qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyPat, Aiur.Generic.Pattern.map]
            exact .letValue (bindings := [(nm, _)]) evV'
              (by simp [World.matchPattern, matchPatternWith]) evB'
    | literal _ | wildcard | tuple _ | array _ | construct _ _ _ =>
      simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with
      | letValue evV hm evB =>
        exact .letValue (evalExprN_to_fuseExpr_clean hv evV) hm (evalExprN_to_fuseExpr_clean hcb evB)
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isSimplePat] at hp
  | env, .matchValue s arms, locals, h, h', r, hc, ev => by
    simp only [isCleanNoU32, Bool.and_eq_true] at hc
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      have evS' := evalExprN_to_fuseExpr_clean (env := env) hc.1 evS
      have hselMap :
          ∀ (as : List (Lower.Pat × Lower.Expr)) (v : SourceValue F) (hm : Heap F)
            (bs : Environment F Nat) (bodyF : Aiur.Generic.Expr F),
            isCleanNoU32Arms as = true →
            SourceSemantics.selectArm world [] hm v
              (as.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
              .ok (some (bs, bodyF)) →
            ∃ p b, (p, b) ∈ as ∧
              bodyF = qualifyExprF F b ∧
              SourceSemantics.selectArm world [] hm v
                ((Peephole.fuseArms env as).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
                .ok (some (bs, qualifyExprF F (Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames p) env) b))) := by
        intro as v hm bs bodyF hca hsel0
        induction as with
        | nil => simp [SourceSemantics.selectArm, pure, Except.pure] at hsel0
        | cons hd tl ih =>
          rcases hd with ⟨p, b⟩
          simp only [isCleanNoU32Arms, Bool.and_eq_true] at hca
          simp only [Peephole.fuseArms, List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel0 ⊢
          cases hmp : world.matchPattern [] hm (qualifyPatF F p) v with
          | error _ => simp [hmp] at hsel0
          | ok o =>
            cases o with
            | some bs' =>
              simp only [hmp, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel0 ⊢
              obtain ⟨rfl, rfl⟩ := hsel0
              exact ⟨p, b, List.mem_cons_self, rfl, rfl, rfl⟩
            | none =>
              simp only [hmp] at hsel0 ⊢
              obtain ⟨p', b', hm', hbf, hs'⟩ := ih hca.2 hsel0
              exact ⟨p', b', List.mem_cons_of_mem _ hm', hbf, hs'⟩
      have hsel0 := hsel
      rw [map_qualifyArmsF_fwd] at hsel0
      obtain ⟨p, b, hmem, rfl, hselFused⟩ := hselMap arms _ _ _ _ hc.2 hsel0
      have hpa := (isCleanNoU32Arms_iff.mp hc.2) (p, b) hmem
      have evB' := evalExprN_to_fuseExpr_clean
        (env := Peephole.envRemove (Peephole.patBoundNames p) env) hpa.2 evB
      refine .matchValue evS' ?_ evB'
      rw [map_qualifyArmsF_fwd]
      exact hselFused
termination_by _ e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsN_to_fuseList_clean {world : World F} {d : Nat} :
    ∀ {env : Peephole.ConstEnv} {xs : List Lower.Expr} {locals : Environment F Nat}
      {h h' : Heap F} {ws : List (SourceValue F)},
      isCleanNoU32List xs = true →
      EvalArgsN world d [] locals (xs.map (qualifyExprF F)) h ws h' →
      EvalArgsN world d [] locals ((Peephole.fuseList env xs).map (qualifyExprF F)) h ws h'
  | _, [], _, _, _, _, _, ev => by cases ev; exact .nil
  | env, a :: tl, _, _, _, _, hc, ev => by
    simp only [isCleanNoU32List, Bool.and_eq_true] at hc
    simp only [Peephole.fuseList, List.map_cons] at ev ⊢
    cases ev with
    | cons hd rest =>
      exact .cons (evalExprN_to_fuseExpr_clean hc.1 hd)
        (evalArgsN_to_fuseList_clean hc.2 rest)
termination_by _ xs => sizeOf xs

end

/-- **Main Forward Peephole Simulation (`isCleanNoU32`)**:
for any clean non-`UInt32` expression `e`, an `EvalExprN` derivation of `e` pushes forward
to an `EvalExprN` derivation of `Peephole.rewriteExpr e` at identical depth `d` and heap `h'`. -/
theorem evalExprN_to_rewriteExpr_clean {world : World F} {d : Nat} {e : Lower.Expr}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (hc : isCleanNoU32 e = true)
    (ev : EvalExprN world d [] locals (qualifyExprF F e) h r h') :
    EvalExprN world d [] locals (qualifyExprF F (Peephole.rewriteExpr e)) h r h' := by
  unfold Peephole.rewriteExpr
  rw [lowerByteShifts_eq_self_of_clean [] (isCleanNoU32_fuseExpr [] hc)]
  exact evalExprN_to_fuseExpr_clean hc ev

/-! #### 56-Bit Value Bounds, `ValDepth`, and Constructive `BytesRep` / `strE` Forward Builders -/

/-- Semantic 56-bit range predicate on `Fir.Val`: every `Nat` literal anywhere inside the
value is strictly below `natLimit = 2^56`. -/
inductive ValWithinLimit : Fir.Val → Prop
  | nat {n : Nat} : n < natLimit → ValWithinLimit (.lit (.nat n))
  | str (s : String) : ValWithinLimit (.lit (.str s))
  | erased : ValWithinLimit .erased
  | ctor (c : CtorInfo) {fs : List Fir.Val} :
      (∀ v ∈ fs, ValWithinLimit v) → ValWithinLimit (.ctor c fs)

/-- Structural nesting height of a `Fir.Val` (bounds recursive `coerce_d<d>_to_obj` /
`coerce_obj_to_d<d>` call depth). -/
def valDepth : Fir.Val → Nat
  | .lit _ | .erased => 1
  | .ctor _ fs => 1 + valDepthList fs
where
  valDepthList : List Fir.Val → Nat
    | [] => 0
    | v :: tl => max (valDepth v) (valDepthList tl)

theorem valDepth_lt_ctor {c : CtorInfo} {fs : List Fir.Val} {v : Fir.Val} (hv : v ∈ fs) :
    valDepth v < valDepth (.ctor c fs) := by
  have hle : ∀ {xs : List Fir.Val}, v ∈ xs → valDepth v ≤ valDepth.valDepthList xs := by
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons a tl ih =>
      simp only [valDepth.valDepthList]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)
  have := hle hv
  simp only [valDepth]
  omega

private theorem qualifyName_bytes_fwd : qualifyName bytesName = bytesQName := by
  simp [qualifyName, bytesName, bytesQName, Lower.hasDoubleColon, qualified, moduleName]

omit [Field F] [DecidableEq F] in
private theorem heapExtends_getElem? {h h' : Heap F} {a : Nat} {v : SourceValue F}
    (ext : Heap.Extends h h') (hat : h[a]? = some v) : h'[a]? = some v := by
  obtain ⟨t, rfl⟩ := ext
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hat).1]
  exact hat

private theorem eq_of_mem_of_fst_eq_nodup {α β : Type*} {xs : List (α × β)}
    (hnd : (xs.map Prod.fst).Nodup) {k : α} {v1 v2 : β}
    (h1 : (k, v1) ∈ xs) (h2 : (k, v2) ∈ xs) : v1 = v2 := by
  induction xs with
  | nil => cases h1
  | cons p tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h1hd | h1tl <;>
    rcases List.mem_cons.mp h2 with h2hd | h2tl
    · rw [← h1hd] at h2hd; exact (Prod.mk.inj h2hd).2.symm
    · exfalso; rw [← h1hd] at hnd; exact hnd.1 (List.mem_map.mpr ⟨(k, v2), h2tl, rfl⟩)
    · exfalso; rw [← h2hd] at hnd; exact hnd.1 (List.mem_map.mpr ⟨(k, v1), h1tl, rfl⟩)
    · exact ih hnd.2 h1tl h2tl

/-- Constructive forward builder for `Lower.bytesE bs` allocating a `BytesRep` list on the heap. -/
theorem evalExprN_bytesE_fwd {world : World F} {d : Nat} {locals : Environment F Nat} :
    ∀ (bs : List UInt8) (h : Heap F),
      ∃ w h', Heap.Extends h h' ∧
        EvalExprN world d [] locals (qualifyExprF F (Lower.bytesE bs)) h w h' ∧
        BytesRep bytesQName h' bs w
  | [], h => by
    refine ⟨.construct bytesQName "Nil" [], h, Heap.Extends.refl h, ?_, .nil⟩
    simpa [Lower.bytesE, Lower.bytesNilE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      qualifyName_bytes_fwd, instanceName, Instance.symbol] using
      (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
        (name := bytesQName) (typeArgs := some []) (ctor := "Nil") (before := h) .nil)
  | b :: bs, h => by
    obtain ⟨wt, h1, ext1, evT, hrepT⟩ := evalExprN_bytesE_fwd bs h
    let addr := h1.length
    let h2 := h1 ++ [wt]
    have ext12 : Heap.Extends h1 h2 := ⟨[wt], rfl⟩
    have hat : h2[addr]? = some wt := by simp [h2, addr]
    have hrepT2 : BytesRep bytesQName h2 bs wt := hrepT.extend ext12
    have htyT : wt.type = .enum bytesQName := BytesRep_type_eq hrepT
    have evCons : EvalExprN world d [] locals
        (.construct bytesQName (some []) "Cons" [.literal (b.toNat : F), .store (qualifyExprF F (Lower.bytesE bs))])
        h (.construct bytesQName "Cons" [.field (b.toNat : F), .ptr (.enum bytesQName) addr]) h2 := by
      have evStore : EvalExprN world d [] locals (.store (qualifyExprF F (Lower.bytesE bs))) h
          (.ptr (.enum bytesQName) addr) h2 := by
        simpa [htyT, addr, h2] using EvalExprN.store evT
      simpa [instanceName, Instance.symbol] using
        (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
          (name := bytesQName) (typeArgs := some []) (ctor := "Cons") (before := h)
          (.cons .literal (.cons evStore .nil)))
    refine ⟨_, h2, ext1.trans ext12, ?_, .cons hat hrepT2⟩
    simpa [Lower.bytesE, Lower.bytesConsE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      qualifyName_bytes_fwd] using evCons

/-- Constructive forward builder for `Lower.strE s` producing `VR ... (.lit (.str s)) w`. -/
theorem evalExprN_strE_fwd {P : Program} {world : World F} {d : Nat} {locals : Environment F Nat}
    (s : String) (h : Heap F) :
    ∃ w h', Heap.Extends h h' ∧
      EvalExprN world d [] locals (qualifyExprF F (strE s)) h w h' ∧
      VR P objQName bytesQName h' (.lit (.str s)) w := by
  obtain ⟨wb, h1, ext1, evB, hrepB⟩ := evalExprN_bytesE_fwd (world := world) (d := d) (locals := locals) s.toUTF8.toList h
  refine ⟨.construct objQName "S" [wb], h1, ext1, ?_, .str hrepB⟩
  simpa [strE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj,
    instanceName, Instance.symbol] using
    (EvalExprN.construct (world := world) (d := d) (types := []) (locals := locals)
      (name := objQName) (typeArgs := some []) (ctor := "S") (before := h) (.cons evB .nil))

/-! #### Recursive Data Coercion Forward Simulation (`coerce_d<d>_to_obj` / `coerce_obj_to_d<d>`) -/

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map_fwd {α β : Type}
    {f : α → β} {matchOne : β → SourceValue F → Except EvalError (Option (Environment F Nat))} :
    ∀ (xs : List α) (vals : List (SourceValue F)),
      matchListWith matchOne (xs.map f) vals =
      matchListWith (fun a v => matchOne (f a) v) xs vals
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, v :: vs => by
    simp only [List.map_cons, matchListWith, bind, Except.bind]
    cases matchOne (f x) v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some _ => simp only [matchListWith_map_fwd xs vs]

omit [Field F] in
private theorem matchListWith_attach_eq_fwd {world : World F} {h : Heap F} :
    ∀ (pats : List (Aiur.Generic.Pattern F)) (vals : List (SourceValue F)),
      matchListWith (fun pat val => matchPatternWith world.constant world.constDepth [] h pat.val val)
        pats.attach vals =
      matchListWith (World.matchPattern world [] h) pats vals
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: vs => by
    simp only [List.attach_cons, matchListWith, World.matchPattern, bind, Except.bind]
    cases matchPatternWith world.constant world.constDepth [] h p v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some _ =>
        rw [matchListWith_map_fwd]
        simp only [matchListWith_attach_eq_fwd ps vs, World.matchPattern]

omit [Field F] in
private theorem matchPattern_construct_binds_fwd {world : World F} {h : Heap F}
    {enumNm ctorNm : String} {vars : List String} {ws : List (SourceValue F)}
    (hlen : vars.length = ws.length) :
    world.matchPattern [] h (.construct (.named enumNm []) ctorNm (vars.map .bind))
      (.construct enumNm ctorNm ws) = .ok (some (vars.zip ws)) := by
  have hlist : ∀ (xs : List String) (ys : List (SourceValue F)),
      xs.length = ys.length →
      matchListWith (World.matchPattern world [] h)
        (xs.map Generic.Pattern.bind) ys = .ok (some (xs.zip ys)) := by
    intro xs; induction xs with
    | nil =>
      intro ys hl
      cases ys with
      | nil => simp [matchListWith, pure, Except.pure]
      | cons _ _ => simp at hl
    | cons a tl ih =>
      intro ys hl
      cases ys with
      | nil => simp at hl
      | cons y ytl =>
        simp only [List.map_cons, matchListWith, bind, Except.bind, pure, Except.pure]
        have h1 : World.matchPattern world [] h (.bind a) y = .ok (some [(a, y)]) := by
          simp [World.matchPattern, matchPatternWith, pure, Except.pure]
        rw [h1, ih ytl (by simpa using hl)]
        rfl
  simp only [World.matchPattern]
  rw [matchPatternWith]
  have hcn : constructorName [] (Ty.named enumNm []) = enumNm := by
    simp [constructorName, Ty.toCore, Instance.symbol]
  simp only [hcn, List.length_map, hlen, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [matchListWith_attach_eq_fwd]
  exact hlist vars ws hlen

omit [Field F] in
private theorem matchPattern_construct_ne_ctor_fwd {world : World F} {h : Heap F}
    {enumNm c1 c2 : String} {ps : List (Aiur.Generic.Pattern F)} {ws : List (SourceValue F)}
    (hne : c1 ≠ c2) :
    world.matchPattern [] h (.construct (.named enumNm []) c1 ps) (.construct enumNm c2 ws) =
      .ok none := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  have hcn : constructorName [] (Ty.named enumNm []) = enumNm := by
    simp [constructorName, Ty.toCore, Instance.symbol]
  simp [hcn, hne.symm, pure, Except.pure]

omit [Field F] in
private theorem eval_selectArm_enum_fwd {world : World F} {h : Heap F}
    {enumNm cTarget : String} {bodyT : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    (hmem : (.construct (.named enumNm []) cTarget [], bodyT) ∈ arms)
    (hbefore : ∀ p b, (p, b) ∈ arms →
      ∃ c, p = .construct (.named enumNm []) c [] ∧ (c = cTarget → b = bodyT)) :
    SourceSemantics.selectArm world [] h (.construct enumNm cTarget []) arms =
      .ok (some ([], bodyT)) := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    obtain ⟨c, rfl, hEq⟩ := hbefore p b List.mem_cons_self
    simp only [SourceSemantics.selectArm, bind, Except.bind]
    by_cases hc : c = cTarget
    · subst hc
      have hb : b = bodyT := hEq rfl
      subst hb
      have hmp := matchPattern_construct_binds_fwd (world := world) (h := h)
        (enumNm := enumNm) (ctorNm := c) (vars := []) (ws := []) rfl
      rw [show (List.map Generic.Pattern.bind ([] : List String)) = [] from rfl] at hmp
      rw [hmp]; rfl
    · have hmp := matchPattern_construct_ne_ctor_fwd (world := world) (h := h)
        (enumNm := enumNm) (c1 := c) (c2 := cTarget) (ps := []) (ws := []) hc
      rw [hmp]
      rcases List.mem_cons.mp hmem with hhd | htl
      · obtain ⟨h1, _⟩ := Prod.mk.inj hhd
        injection h1 with _ h2 _
        exact absurd h2.symm hc
      · exact ih htl (fun p' b' hm' => hbefore p' b' (List.mem_cons_of_mem _ hm'))

omit [Field F] in
private theorem eval_selectArm_ctor_nodup_fwd {world : World F} {h : Heap F}
    {enumNm cTarget : String} {vars : List String} {ws : List (SourceValue F)}
    {bodyT : Aiur.Generic.Expr F}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    (hlen : vars.length = ws.length)
    (hmem : (.construct (.named enumNm []) cTarget (vars.map .bind), bodyT) ∈ arms)
    (hbefore : ∀ p b, (p, b) ∈ arms →
      ∃ c vs, p = .construct (.named enumNm []) c (vs.map .bind) ∧
        (c = cTarget → vs = vars ∧ b = bodyT)) :
    SourceSemantics.selectArm world [] h (.construct enumNm cTarget ws) arms =
      .ok (some (vars.zip ws, bodyT)) := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    obtain ⟨c, vs, rfl, hEq⟩ := hbefore p b List.mem_cons_self
    simp only [SourceSemantics.selectArm, bind, Except.bind]
    by_cases hc : c = cTarget
    · subst hc
      obtain ⟨rfl, rfl⟩ := hEq rfl
      have hmp := matchPattern_construct_binds_fwd (world := world) (h := h)
        (enumNm := enumNm) (ctorNm := c) (vars := vs) (ws := ws) hlen
      rw [hmp]; rfl
    · have hmp := matchPattern_construct_ne_ctor_fwd (world := world) (h := h)
        (enumNm := enumNm) (c1 := c) (c2 := cTarget) (ps := vs.map .bind) (ws := ws) hc
      rw [hmp]
      rcases List.mem_cons.mp hmem with hhd | htl
      · obtain ⟨h1, _⟩ := Prod.mk.inj hhd
        injection h1 with _ h2 _
        exact absurd h2.symm hc
      · exact ih htl (fun p' b' hm' => hbefore p' b' (List.mem_cons_of_mem _ hm'))

theorem ctorNameOf_inj_of_keys {P : Program}
    (hnd : (objCtorNames P).Nodup) {i1 i2 : Nat} {e1 e2 : Lam.CtorInfo}
    (h1 : P.ctors[i1]? = some e1) (h2 : P.ctors[i2]? = some e2)
    (hnm : ctorNameOf i1 e1.key = ctorNameOf i2 e2.key) :
    i1 = i2 ∧ e1 = e2 := by
  have h1' : (objCtorNames P)[i1]? = some (ctorNameOf i1 e1.key) := by
    unfold objCtorNames; rw [List.getElem?_map, List.getElem?_zipIdx, h1]; simp
  have h2' : (objCtorNames P)[i2]? = some (ctorNameOf i2 e2.key) := by
    unfold objCtorNames; rw [List.getElem?_map, List.getElem?_zipIdx, h2]; simp
  have hi : i1 = i2 := by
    rw [hnm] at h1'
    obtain ⟨hlen1, hv1⟩ := List.getElem?_eq_some_iff.mp h1'
    obtain ⟨hlen2, hv2⟩ := List.getElem?_eq_some_iff.mp h2'
    have hinj := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i1, hlen1⟩) (a₂ := ⟨i2, hlen2⟩) (hv1.trans hv2.symm)
    exact congrArg Fin.val hinj
  subst hi
  rw [h1, Option.some.injEq] at h2
  exact ⟨rfl, h2⟩

omit [Field F] [DecidableEq F] in
theorem find?_zip_localName_range {ws : List (SourceValue F)} {rest : Environment F Nat}
    {i : Nat} {w : SourceValue F} (hget : ws[i]? = some w) :
    ((((List.range ws.length).map localName).zip ws) ++ rest).find? (·.1 == localName i) =
      some (localName i, w) := by
  have hgo : ∀ (base : Nat) (xs : List (SourceValue F)) (j : Nat),
      xs[j]? = some w →
      (((List.range xs.length).map fun t => localName (base + t)).zip xs).find?
        (·.1 == localName (base + j)) = some (localName (base + j), w) := by
    intro base xs
    induction xs generalizing base with
    | nil => intro j hj; cases hj
    | cons y ytl ih =>
      intro j hj
      have hr : (List.range (ytl.length + 1)).map (fun t => localName (base + t)) =
          localName base :: (List.range ytl.length).map (fun t => localName (base + 1 + t)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1; apply List.map_congr_left; intro t _; simp [Nat.add_assoc, Nat.add_comm 1 t]
      simp only [List.length_cons, hr, List.zip_cons_cons, List.find?_cons]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj; simp
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        have hne : localName base ≠ localName (base + (j' + 1)) := fun h => by
          have := localName_inj h; omega
        simp only [beq_false_of_ne hne]
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using ih (base + 1) j' hj
  have h1 : (((List.range ws.length).map localName).zip ws).find? (·.1 == localName i) =
      some (localName i, w) := by
    simpa using hgo 0 ws i hget
  rw [List.find?_append, h1]; rfl

/-- Constructive forward simulation for `Prog::coerce_d<d>_to_obj` on arbitrary recursive and
mutually recursive `DataDecl`s (no depth cap!), bounded cleanly by `valDepth v`. -/
theorem evalFnN_dataToObj_fwd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    (hdc : lp.demand.needDataCoerce = true) :
    ∀ (m : Nat) (d : Nat) (v : Fir.Val) (w : SourceValue F) (h : Heap F),
      valDepth v ≤ m →
      validData P cert d = true →
      ValWithinLimit v →
      TVR P cert (scanFeatures P) h (.data d) v w →
      ∃ w' h', Heap.Extends h h' ∧
        EvalFnN world m (qualified (dataToObjFnName d)) [w] h w' h' ∧
        VR P objQName bytesQName h' v w' := by
  intro m
  induction m with
  | zero =>
    intro d v _ _ hm
    cases v <;> simp [valDepth] at hm
  | succ m ih =>
    intro d v w h hm hval hlim htvr
    obtain ⟨hkeys, hnd, _⟩ := typedLowerProgram_inv fw.lowered
    have hdataObj := dataFieldsNeedObj_of_lowerProgram fw.lowered
    let feat := scanFeatures P
    let cx : TCx := { P, cert, feat, sched }
    have hNode :
        ∃ D c fl idx entry fs ws wnode,
          cert.data? d = some D ∧
          (c.key, fl) ∈ D.ctors ∧
          P.ctors[idx]? = some entry ∧
          entry.key = c.key ∧
          fs.length = entry.arity ∧
          fl.length = entry.arity ∧
          v = .ctor c fs ∧
          wnode = .construct (dataQName d) (ctorNameOf idx c.key) ws ∧
          TVRDataFields P cert feat h d fl fs ws ∧
          EvalExprN world (m + 1) [] [("x", w)]
            (qualifyExprF F (if dataIsPtr P cert feat d then .load (vE "x") else vE "x"))
            h wnode h := by
      cases htvr with
      | dataVal hnp hD hct atIdx keyEq arEq flLen flds =>
        have hnp' : dataIsPtr P cert feat d = false := hnp
        refine ⟨_, _, _, _, _, _, _, _, hD, hct, atIdx, keyEq, arEq, flLen, rfl, rfl, flds, ?_⟩
        rw [hnp']; simp only [Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr, vE,
          Aiur.Generic.Expr.map]
        exact .var (by simp)
      | dataPtrVal hp hat hD hct atIdx keyEq arEq flLen flds =>
        rename_i addr
        have hp' : dataIsPtr P cert feat d = true := hp
        refine ⟨_, _, _, _, _, _, _, _, hD, hct, atIdx, keyEq, arEq, flLen, rfl, rfl, flds, ?_⟩
        rw [hp']; simp only [↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
        exact EvalExprN.load (value := .ptr (.enum (dataQName d)) addr) (.var (by simp))
          (by simp [loadValue, hat, Value.type])
    obtain ⟨D, c, fl, idx, entry, fs, ws, wnode, hD, hct, atIdx, keyEq, arEq, flLen, rfl, rfl, flds, evScrut⟩ := hNode
    have hprov := fw.providesDataToObj hdc hD hval
    have htyW : [w].map Value.type = [repCoreTy P cert feat (.data d)] := by
      simp [TVR_type_eq htvr, feat]
    have hwfW : ([w].map (Generic.wellFormed enums)).all id = true := by
      simp [TVR_wellFormed fw.enumsOk hdataObj (fun h => by cases h) (fun _ heq => by cases heq; exact hval) htvr]
    have hprep := hprov [w] htyW hwfW
    have hflCore : ∀ sh ∈ fl, isNatCoreRep (cx.rep sh) = true := by
      unfold datasNatCoreReps at hdatas
      have h1 := List.all_eq_true.mp hdatas D (List.mem_of_getElem? hD)
      have h2 := List.all_eq_true.mp h1 (c.key, fl) hct
      exact List.all_eq_true.mp h2
    have hlimFs : ∀ u ∈ fs, ValWithinLimit u := by
      cases hlim with | ctor _ hf => exact hf
    let fvars := (List.range fl.length).map localName
    have hwsLen : ws.length = fl.length := by
      have := TVRDataFields_types_eq flds
      have hl := congrArg List.length this
      simpa using hl
    let bodyLoc : Environment F Nat := fvars.zip ws ++ [("x", w)]
    have hEvalFields :
        ∀ (k : Nat) (fl' : List Shape) (fs' : List Fir.Val) (ws' : List (SourceValue F)) (h0 : Heap F),
          Heap.Extends h h0 →
          k + fl'.length = fl.length →
          (∀ j < fl'.length, ws[k + j]? = ws'[j]?) →
          (∀ sh ∈ fl', isNatCoreRep (cx.rep sh) = true) →
          (∀ u ∈ fs', ValWithinLimit u ∧ valDepth u ≤ m) →
          TVRDataFields P cert feat h0 d fl' fs' ws' →
          ∃ ps h', Heap.Extends h0 h' ∧
            EvalArgsN world (m + 1) [] bodyLoc
              (((fl'.zip ((List.range fl'.length).map fun j => localName (k + j))).map fun (sh, fv) =>
                let fr := cx.rep sh
                let raw := if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then .load (vE fv) else vE fv
                Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)).map (qualifyExprF F))
              h0 ps h' ∧
            VRs P objQName bytesQName h' fs' ps := by
      intro k fl'
      induction fl' generalizing k with
      | nil =>
        intro fs' ws' h0 _ _ _ _ _ hf0
        cases hf0
        exact ⟨[], h0, Heap.Extends.refl h0, .nil, .nil⟩
      | cons sh fltl ihFl =>
        intro fs' ws' h0 ext0 hkl hwsMatch hcore' hlim' hf0
        have hRangeEq : (List.range (fltl.length + 1)).map (fun j => localName (k + j)) =
            localName k :: (List.range fltl.length).map (fun j => localName (k + 1 + j)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1; apply List.map_congr_left; intro j _; simp [Nat.add_assoc, Nat.add_comm 1 j]
        have hfindK : ∀ w0, ws[k]? = some w0 → bodyLoc.find? (·.1 == localName k) = some (localName k, w0) := by
          intro w0 hg
          have hfv : fvars = (List.range ws.length).map localName := by rw [hwsLen]
          simpa [bodyLoc, hfv] using find?_zip_localName_range (rest := [("x", w)]) hg
        have hHeadRaw : ∀ {u : Fir.Val} {w0 : SourceValue F} {fl' : List Shape} {fs' : List Fir.Val} {ws' : List (SourceValue F)},
            TVRDataFields P cert feat h0 d (sh :: fl') (u :: fs') (w0 :: ws') →
            ws[k]? = some w0 →
            ∃ wraw, TVR P cert feat h0 (cx.rep sh) u wraw ∧
              EvalExprN world (m + 1) [] bodyLoc
                (qualifyExprF F (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh)
                  then .load (vE (localName k)) else vE (localName k)))
                h0 wraw h0 ∧
              TVRDataFields P cert feat h0 d fl' fs' ws' := by
          intro u w0 _ _ _ hcons hwk
          cases hcons with
          | consInline hnp hd tl =>
            have hnp' : dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh) = false := hnp
            refine ⟨w0, hd, ?_, tl⟩
            rw [hnp']; simp only [Bool.false_eq_true, ↓reduceIte, qualifyExprF, qualifyExpr, vE,
              Aiur.Generic.Expr.map]
            exact .var (hfindK w0 hwk)
          | consPtr hp hat hd tl =>
            have hp' : dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh) = true := hp
            refine ⟨_, hd, ?_, tl⟩
            rw [hp']; simp only [↓reduceIte, qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
            exact .load (.var (hfindK _ hwk)) (by simp [loadValue, hat])
        cases fs' with
        | nil => cases hf0
        | cons u fstl =>
          cases ws' with
          | nil => cases hf0
          | cons w0 wstl =>
            have hwk : ws[k]? = some w0 := by simpa using hwsMatch 0 (by simp)
            obtain ⟨wraw, htvrU, evRaw, htl0⟩ := hHeadRaw hf0 hwk
            have hcoreU : isNatCoreRep (cx.rep sh) = true := hcore' sh List.mem_cons_self
            obtain ⟨hlimU, hdepU⟩ := hlim' u List.mem_cons_self
            have hHeadObj :
                ∃ wobj h1, Heap.Extends h0 h1 ∧
                  EvalExprN world (m + 1) [] bodyLoc
                    (qualifyExprF F (dataToObjFieldExpr cx (cx.rep sh)
                      (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh)
                        then .load (vE (localName k)) else vE (localName k))))
                    h0 wobj h1 ∧
                  VR P objQName bytesQName h1 u wobj := by
              cases hr : cx.rep sh with
              | irr =>
                rw [hr] at htvrU
                cases htvrU
                refine ⟨.construct objQName "E" [], h0, Heap.Extends.refl h0, ?_, .erased⟩
                simp only [dataToObjFieldExpr, seqE, erasedE, mk, qualifyExprF, qualifyExpr,
                  qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, qualifyName_obj]
                refine mkF_let_wild (by rw [← hr]; exact evRaw) ?_
                simpa [instanceName, Instance.symbol] using
                  (EvalExprN.construct (world := world) (d := m + 1) (types := []) (locals := bodyLoc)
                    (name := objQName) (typeArgs := some []) (ctor := "E") (before := h0) .nil)
              | nat b =>
                rw [hr] at htvrU
                obtain ⟨n, _, hnLim, huEq, hwEq⟩ := TVR_nat_inv htvrU
                subst huEq; subst hwEq
                refine ⟨.construct objQName "N" [.field (n : F)], h0, Heap.Extends.refl h0, ?_, .nat hnLim⟩
                simp only [dataToObjFieldExpr, natE, mk, qualifyExprF, qualifyExpr,
                  Aiur.Generic.Expr.map, qualifyName_obj]
                simpa [instanceName, Instance.symbol] using
                  (EvalExprN.construct (world := world) (d := m + 1) (types := []) (locals := bodyLoc)
                    (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0)
                    (.cons (by rw [← hr]; exact evRaw) .nil))
              | w8 =>
                rw [hr] at htvrU
                obtain ⟨n, hn8, huEq, hwEq⟩ := TVR_w8_inv htvrU
                subst huEq; subst hwEq
                refine ⟨.construct objQName "N" [.field (n : F)], h0, Heap.Extends.refl h0, ?_,
                  .nat (lt_trans hn8 (by unfold natLimit; omega))⟩
                simp only [dataToObjFieldExpr, natE, mk, qualifyExprF, qualifyExpr,
                  Aiur.Generic.Expr.map, qualifyName_obj]
                simpa [instanceName, Instance.symbol] using
                  (EvalExprN.construct (world := world) (d := m + 1) (types := []) (locals := bodyLoc)
                    (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0)
                    (.cons (by rw [← hr]; exact evRaw) .nil))
              | w16 =>
                rw [hr] at htvrU
                obtain ⟨n, hn16, huEq, hwEq⟩ := TVR_w16_inv htvrU
                subst huEq; subst hwEq
                refine ⟨.construct objQName "N" [.field (n : F)], h0, Heap.Extends.refl h0, ?_,
                  .nat (lt_trans hn16 (by unfold natLimit; omega))⟩
                simp only [dataToObjFieldExpr, natE, mk, qualifyExprF, qualifyExpr,
                  Aiur.Generic.Expr.map, qualifyName_obj]
                simpa [instanceName, Instance.symbol] using
                  (EvalExprN.construct (world := world) (d := m + 1) (types := []) (locals := bodyLoc)
                    (name := objQName) (typeArgs := some []) (ctor := "N") (before := h0)
                    (.cons (by rw [← hr]; exact evRaw) .nil))
              | w32 => rw [hr] at hcoreU; simp [isNatCoreRep] at hcoreU
              | w64 => rw [hr] at hcoreU; simp [isNatCoreRep] at hcoreU
              | «enum» ind =>
                rw [hr] at htvrU
                obtain ⟨ks, cu, idxU, entryU, henum, hmemU, atIdxU, keyEqU, harU, huEq, hwEq⟩ :=
                  TVR_enum_inv htvrU
                subst huEq; subst hwEq
                have hceU : cx.ctorEntry? cu.key = some (idxU, entryU) := by
                  simp only [TCx.ctorEntry?, cx]
                  rw [← keyEqU]; exact ctorEntry?_complete hkeys atIdxU
                let nmU := ctorNameOf idxU cu.key
                have hnmEq : ctorNameOf idxU entryU.key = nmU := by rw [keyEqU]
                let armsRaw : List (Lower.Pat × Lower.Expr) := ((cx.cert.enum? ind).getD []).filterMap fun k0 =>
                  (cx.ctorEntry? k0).map fun (idx0, entry0) =>
                    let nm0 := ctorNameOf idx0 entry0.key
                    (Aiur.Generic.Pattern.construct (.named (enumName ind) []) nm0 [], mk nm0 [])
                have hmemArm : (.construct (.named (enumQName ind) []) nmU [],
                    .construct objQName (some []) nmU []) ∈
                    armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
                  rw [List.mem_map]
                  refine ⟨(.construct (.named (enumName ind) []) nmU [], mk nmU []), ?_, ?_⟩
                  · rw [List.mem_filterMap]
                    refine ⟨cu.key, by simp [cx, henum, hmemU], ?_⟩
                    simp [hceU, hnmEq]
                  · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName,
                      qualifyExprF, qualifyExpr, mk, qualifyName_obj, Aiur.Generic.Pattern.map,
                      Aiur.Generic.Expr.map]
                have hbeforeArm : ∀ p b,
                    (p, b) ∈ armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
                    ∃ c0, p = .construct (.named (enumQName ind) []) c0 [] ∧
                      (c0 = nmU → b = .construct objQName (some []) nmU []) := by
                  intro p b hm'
                  obtain ⟨arm, harm, heqArm⟩ := List.mem_map.mp hm'
                  obtain ⟨k0, _, hfm⟩ := List.mem_filterMap.mp harm
                  cases hce0 : cx.ctorEntry? k0 with
                  | none => simp [hce0] at hfm
                  | some pr0 =>
                    rcases pr0 with ⟨idx0, entry0⟩
                    simp only [hce0, Option.map_some, Option.some.injEq] at hfm
                    subst hfm
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqArm
                    refine ⟨ctorNameOf idx0 entry0.key, ?_, ?_⟩
                    · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName,
                        Aiur.Generic.Pattern.map]
                    · intro hceq
                      simp [qualifyExprF, qualifyExpr, mk, qualifyName_obj, Aiur.Generic.Expr.map, hceq]
                have hsel := eval_selectArm_enum_fwd (world := world) (h := h0) hmemArm hbeforeArm
                refine ⟨.construct objQName nmU [], h0, Heap.Extends.refl h0, ?_,
                  .ctor atIdxU keyEqU harU.symm .nil⟩
                simp only [dataToObjFieldExpr, matchE, qualifyExprF, qualifyExpr,
                  Aiur.Generic.Expr.map]
                refine .matchValue (by rw [← hr]; exact evRaw) (by rw [map_qualifyArmsF_fwd]; exact hsel) ?_
                simpa [instanceName, Instance.symbol] using
                  (EvalExprN.construct (world := world) (d := m + 1) (types := []) (locals := bodyLoc)
                    (name := objQName) (typeArgs := some []) (ctor := nmU) (before := h0) .nil)
              | data d' =>
                rw [hr] at htvrU
                have hval' : validData P cert d' = true := repOf_eq_data_valid_fwd hr
                obtain ⟨wobj, h1, ext1, evFn', hvr'⟩ := ih d' u wraw h0 hdepU hval' hlimU htvrU
                refine ⟨wobj, h1, ext1, ?_, hvr'⟩
                simp only [dataToObjFieldExpr, callE, qualifyExprF, qualifyExpr,
                  qualifyName_dataToObjFnName, Aiur.Generic.Expr.map, Option.map_some,
                  List.map_cons, List.map_nil]
                exact mkF_call evFn' (.cons (by rw [← hr]; exact evRaw) .nil) (by omega)
              | obj =>
                rw [hr] at htvrU
                refine ⟨wraw, h0, Heap.Extends.refl h0, ?_, TVR_obj_inv htvrU⟩
                simp only [dataToObjFieldExpr]; rw [← hr]; exact evRaw
            obtain ⟨wobj, h1, ext01, evObj, hvrObj⟩ := hHeadObj
            let addr := h1.length
            let h2 := h1 ++ [wobj]
            have ext12 : Heap.Extends h1 h2 := ⟨[wobj], rfl⟩
            have hat : h2[addr]? = some wobj := by simp [h2, addr]
            have htyObj : wobj.type = .enum objQName := by cases hvrObj <;> simp [Value.type]
            have evStore : EvalExprN world (m + 1) [] bodyLoc
                (qualifyExprF F (.store (dataToObjFieldExpr cx (cx.rep sh)
                  (if dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh)
                    then .load (vE (localName k)) else vE (localName k)))))
                h0 (.ptr (.enum objQName) addr) h2 := by
              simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, htyObj, addr, h2] using
                EvalExprN.store evObj
            have htl2 := htl0.extend (ext01.trans ext12)
            obtain ⟨pstl, h3, ext23, evRest, hvrsRest⟩ :=
              ihFl (k + 1) fstl wstl h2 (ext0.trans (ext01.trans ext12)) (by simp at hkl; omega)
                (fun j hj => by
                  have := hwsMatch (j + 1) (by simp; omega)
                  simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
                (fun sh' hm' => hcore' sh' (List.mem_cons_of_mem _ hm'))
                (fun u' hm' => hlim' u' (List.mem_cons_of_mem _ hm'))
                htl2
            refine ⟨.ptr (.enum objQName) addr :: pstl, h3, (ext01.trans ext12).trans ext23, ?_,
              .cons (heapExtends_getElem? ext23 hat) (hvrObj.extend (ext12.trans ext23)) hvrsRest⟩
            simp only [List.length_cons, hRangeEq, List.zip_cons_cons, List.map_cons]
            exact .cons evStore evRest
    obtain ⟨ps, h', ext', evArgs, hvrs⟩ :=
      hEvalFields 0 fl fs ws h (Heap.Extends.refl h) (by omega)
        (fun j hj => by simp)
        hflCore
        (fun u hu => ⟨hlimFs u hu, by
          have := valDepth_lt_ctor (c := c) hu; omega⟩)
        flds
    have hce : cx.ctorEntry? c.key = some (idx, entry) := by
      simp only [TCx.ctorEntry?, cx]; rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
    let nm := ctorNameOf idx c.key
    have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
    let fieldExprs : List Lower.Expr := (fl.zip fvars).map fun (sh, fv) =>
      let fr := cx.rep sh
      let raw : Lower.Expr := if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then .load (vE fv) else vE fv
      Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)
    let armsRaw : List (Lower.Pat × Lower.Expr) := D.ctors.filterMap fun (k0, fl0) =>
      (cx.ctorEntry? k0).map fun (idx0, entry0) =>
        let nm0 := ctorNameOf idx0 entry0.key
        let fvars0 := (List.range fl0.length).map localName
        let fEs0 : List Lower.Expr := (fl0.zip fvars0).map fun (sh, fv) =>
          let fr := cx.rep sh
          let raw : Lower.Expr := if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then .load (vE fv) else vE fv
          Aiur.Generic.Expr.store (dataToObjFieldExpr cx fr raw)
        (Aiur.Generic.Pattern.construct (.named (dataName d) []) nm0 (fvars0.map .bind), mk nm0 fEs0)
    have hmemArm : (.construct (.named (dataQName d) []) nm (fvars.map .bind),
        qualifyExprF F (mk nm fieldExprs)) ∈
        armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
      rw [List.mem_map]
      refine ⟨(.construct (.named (dataName d) []) nm (fvars.map .bind), mk nm fieldExprs), ?_, ?_⟩
      · rw [List.mem_filterMap]
        refine ⟨(c.key, fl), hct, ?_⟩
        simp [hce, hnmEq, fvars, fieldExprs]
      · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_dataName,
          Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]
    have hbeforeArm : ∀ p b,
        (p, b) ∈ armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
        ∃ c0 vs0, p = .construct (.named (dataQName d) []) c0 (vs0.map .bind) ∧
          (c0 = nm → vs0 = fvars ∧ b = qualifyExprF F (mk nm fieldExprs)) := by
      intro p b hm'
      obtain ⟨arm, harm, heqArm⟩ := List.mem_map.mp hm'
      obtain ⟨⟨k0, fl0⟩, hct0, hfm⟩ := List.mem_filterMap.mp harm
      cases hce0 : cx.ctorEntry? k0 with
      | none => simp [hce0] at hfm
      | some pr0 =>
        rcases pr0 with ⟨idx0, entry0⟩
        simp only [hce0, Option.map_some, Option.some.injEq] at hfm
        subst hfm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqArm
        refine ⟨ctorNameOf idx0 entry0.key, (List.range fl0.length).map localName, ?_, ?_⟩
        · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_dataName,
            Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]
        · intro hceq
          have ⟨atIdx0, keyEq0⟩ := ctorEntry?_sound hce0
          have ⟨hidxEq, hentEq⟩ := ctorNameOf_inj_of_keys hnd atIdx0 atIdx (hceq.trans hnmEq.symm)
          subst hidxEq; subst hentEq
          have hk0Eq : k0 = c.key := keyEq0.symm.trans keyEq
          subst hk0Eq
          have hflEq : fl0 = fl := hwfCert d D hD c.key fl0 fl hct0 hct
          subst hflEq
          exact ⟨rfl, by simp [hnmEq, fvars, fieldExprs]⟩
    have hsel := eval_selectArm_ctor_nodup_fwd (world := world) (h := h) (ws := ws)
      (by simp [fvars, hwsLen]) hmemArm hbeforeArm
    have evBody : EvalExprN world (m + 1) [] bodyLoc (qualifyExprF F (mk nm fieldExprs)) h
        (.construct objQName nm ps) h' := by
      simp only [mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj]
      rw [map_qualifyExprF_fwd]
      simpa [instanceName, Instance.symbol, fieldExprs, fvars] using
        (EvalExprN.construct (world := world) (d := m + 1) (types := []) (locals := bodyLoc)
          (name := objQName) (typeArgs := some []) (ctor := nm) (before := h) evArgs)
    refine ⟨.construct objQName nm ps, h', ext', .intro hprep ?_, .ctor atIdx keyEq arEq hvrs⟩
    simp only [dataToObjFn, matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    refine .matchValue evScrut ?_ evBody
    rw [map_qualifyArmsF_fwd]
    exact hsel

theorem valsOk_length_eq {cert : ShapeCert} :
    ∀ {ss : List Shape} {vs : List Fir.Val},
      Fir.Shape.ValsOk cert dummyEnc ss vs → ss.length = vs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ tl => congrArg Nat.succ (valsOk_length_eq tl)

/-- Constructive forward simulation for `Prog::coerce_obj_to_d<d>` on arbitrary recursive and
mutually recursive `DataDecl`s (no depth cap!), bounded cleanly by `valDepth v`. -/
theorem evalFnN_objToData_fwd {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    (hdc : lp.demand.needDataCoerce = true)
    (hobj : lp.demand.needObj = true) :
    ∀ (m : Nat) (d : Nat) (v : Fir.Val) (w : SourceValue F) (h : Heap F),
      valDepth v ≤ m →
      validData P cert d = true →
      ValWithinLimit v →
      CoerceTargetOk P cert (scanFeatures P) (.data d) v →
      VR P objQName bytesQName h v w →
      ∃ w' h', Heap.Extends h h' ∧
        EvalFnN world m (qualified (objToDataFnName d)) [w] h w' h' ∧
        TVR P cert (scanFeatures P) h' (.data d) v w' := by
  intro m
  induction m with
  | zero =>
    intro d v _ _ hm
    cases v <;> simp [valDepth] at hm
  | succ m ih =>
    intro d v w h hm hval hlim hco hvr
    obtain ⟨hkeys, hnd, _⟩ := typedLowerProgram_inv fw.lowered
    let feat := scanFeatures P
    let cx : TCx := { P, cert, feat, sched }
    obtain ⟨D, c, fl, fs, hD, hct, hfsOk, rfl⟩ := hco.data_inv
    cases hvr with
    | ctor atIdx keyEq arEq hvrs =>
      rename_i idx entry ps
      have hflLen : fl.length = entry.arity := by
        have := valsOk_length_eq hfsOk
        omega
      have hprov := fw.providesObjToData hdc hD hval
      have htyW : [Value.construct objQName (ctorNameOf idx c.key) ps].map Value.type = [.enum objQName] := by
        simp [Value.type]
      have hwfW : ([Value.construct objQName (ctorNameOf idx c.key) ps].map (Generic.wellFormed enums)).all id = true := by
        simp [VR.wellFormed fw.enumsOk hobj (.ctor atIdx keyEq arEq hvrs)]
      have hprep := hprov _ htyW hwfW
      have hflCore : ∀ sh ∈ fl, isNatCoreRep (cx.rep sh) = true := by
        unfold datasNatCoreReps at hdatas
        have h1 := List.all_eq_true.mp hdatas D (List.mem_of_getElem? hD)
        have h2 := List.all_eq_true.mp h1 (c.key, fl) hct
        exact List.all_eq_true.mp h2
      have hlimFs : ∀ u ∈ fs, ValWithinLimit u := by
        cases hlim with | ctor _ hf => exact hf
      let fvars := (List.range fl.length).map localName
      have hpsLen : ps.length = fl.length := by
        have := VRs_types_eq hvrs
        have hl := congrArg List.length this
        simp only [List.length_map, List.length_replicate] at hl
        omega
      let bodyLoc : Environment F Nat := fvars.zip ps ++ [("x", .construct objQName (ctorNameOf idx c.key) ps)]
      have hEvalFields :
          ∀ (k : Nat) (fl' : List Shape) (fs' : List Fir.Val) (ps' : List (SourceValue F)) (h0 : Heap F),
            Heap.Extends h h0 →
            k + fl'.length = fl.length →
            (∀ j < fl'.length, ps[k + j]? = ps'[j]?) →
            (∀ sh ∈ fl', isNatCoreRep (cx.rep sh) = true) →
            (∀ u ∈ fs', ValWithinLimit u ∧ valDepth u ≤ m) →
            Fir.Shape.ValsOk cert dummyEnc fl' fs' →
            VRs P objQName bytesQName h0 fs' ps' →
            ∃ ws' h', Heap.Extends h0 h' ∧
              EvalArgsN world (m + 1) [] bodyLoc
                (((fl'.zip ((List.range fl'.length).map fun j => localName (k + j))).map fun (sh, fv) =>
                  let fr := cx.rep sh
                  let typed := objToDataFieldExpr cx fr (.load (vE fv))
                  if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then .store typed else typed).map (qualifyExprF F))
                h0 ws' h' ∧
              TVRDataFields P cert feat h' d fl' fs' ws' := by
        intro k fl'
        induction fl' generalizing k with
        | nil =>
          intro fs' ps' h0 _ _ _ _ _ hok0 hv0
          cases hok0; cases hv0
          exact ⟨[], h0, Heap.Extends.refl h0, .nil, .nil⟩
        | cons sh fltl ihFl =>
          intro fs' ps' h0 ext0 hkl hpsMatch hcore' hlim' hok0 hv0
          cases hok0 with
          | cons hokU hokTl =>
            cases hv0 with
            | cons hatU hvrU hvrsTl =>
              rename_i uVal fstl' addrU wVal pstl'
              have hRangeEq : (List.range (fltl.length + 1)).map (fun j => localName (k + j)) =
                  localName k :: (List.range fltl.length).map (fun j => localName (k + 1 + j)) := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map]
                congr 1; apply List.map_congr_left; intro j _; simp [Nat.add_assoc, Nat.add_comm 1 j]
              have hpk : ps[k]? = some (.ptr (.enum objQName) addrU) := by simpa using hpsMatch 0 (by simp)
              have hfindK : bodyLoc.find? (·.1 == localName k) = some (localName k, .ptr (.enum objQName) addrU) := by
                have hfv : fvars = (List.range ps.length).map localName := by rw [hpsLen]
                rw [show bodyLoc = ((List.range ps.length).map localName).zip ps ++
                    [("x", .construct objQName (ctorNameOf idx c.key) ps)] from by simp [bodyLoc, hfv]]
                exact find?_zip_localName_range hpk
              have evLoad : EvalExprN world (m + 1) [] bodyLoc
                  (qualifyExprF F (.load (vE (localName k)))) h0 wVal h0 := by
                simp only [qualifyExprF, qualifyExpr, vE, Aiur.Generic.Expr.map]
                have htyW : wVal.type = .enum objQName := by cases hvrU <;> simp [Value.type]
                exact EvalExprN.load (value := .ptr (.enum objQName) addrU) (.var hfindK)
                  (by simp [loadValue, hatU, htyW])
              have hcoreU : isNatCoreRep (cx.rep sh) = true := hcore' sh List.mem_cons_self
              obtain ⟨hlimU, hdepU⟩ := hlim' uVal List.mem_cons_self
              have hTyped :
                  ∃ wt h1, Heap.Extends h0 h1 ∧
                    EvalExprN world (m + 1) [] bodyLoc
                      (qualifyExprF F (objToDataFieldExpr cx (cx.rep sh) (.load (vE (localName k)))))
                      h0 wt h1 ∧
                    TVR P cert feat h1 (cx.rep sh) uVal wt := by
                cases hr : cx.rep sh with
                | irr =>
                  have huE : uVal = Fir.Val.erased := valOk_irr_inv hr hokU
                  subst huE
                  cases hvrU
                  refine ⟨.tuple [], h0, Heap.Extends.refl h0, ?_, .irr⟩
                  have hsel : SourceSemantics.selectArm world [] h0 (.construct objQName "E" [])
                      [(qualifyPatF F (pC "E" []), .tuple [])] = .ok (some ([], .tuple [])) := by
                    have hmp := matchPattern_construct_binds_fwd (world := world) (h := h0)
                      (enumNm := objQName) (ctorNm := "E") (vars := []) (ws := []) rfl
                    simp only [List.map_nil] at hmp
                    simp only [SourceSemantics.selectArm, pC, objTy, qualifyPatF, qualifyPat,
                      qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map, bind, Except.bind,
                      pure, Except.pure, List.map_nil]
                    rw [hmp]; rfl
                  simpa [objToDataFieldExpr, matchE, qualifyExprF, qualifyExpr,
                    Aiur.Generic.Expr.map, qualifyPatF] using
                    EvalExprN.matchValue evLoad hsel (.tuple .nil)
                | nat b =>
                  have hlimN : ∃ n, uVal = Fir.Val.lit (.nat n) ∧ n < natLimit := by
                    cases hvrU with
                    | nat hn => exact ⟨_, rfl, hn⟩
                    | erased =>
                      cases hokU <;> (simp only [TCx.rep, repOf] at hr; cases hr)
                    | str _ =>
                      cases hokU <;> (simp only [TCx.rep, repOf] at hr; cases hr)
                    | ctor _ _ _ _ =>
                      cases hokU <;> (simp only [TCx.rep, repOf] at hr; first | cases hr | (split at hr <;> cases hr))
                  obtain ⟨n, rfl, hnLim⟩ := hlimN
                  have hnb : n < min b natLimit := valOk_nat_bound hr hokU hnLim
                  cases hvrU
                  refine ⟨.field (n : F), h0, Heap.Extends.refl h0, ?_, .nat hnb⟩
                  have hsel : SourceSemantics.selectArm world [] h0 (.construct objQName "N" [.field (n : F)])
                      [(qualifyPatF F (pN (.bind "v")), .var "v")] =
                      .ok (some ([("v", .field (n : F))], .var "v")) := by
                    have hmp := matchPattern_construct_binds_fwd (world := world) (h := h0)
                      (enumNm := objQName) (ctorNm := "N") (vars := ["v"]) (ws := [.field (n : F)]) rfl
                    simp only [List.map_cons, List.map_nil] at hmp
                    simp only [SourceSemantics.selectArm, pN, objTy, qualifyPatF, qualifyPat,
                      qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map, bind, Except.bind,
                      pure, Except.pure, List.map_cons, List.map_nil]
                    rw [hmp]; rfl
                  simpa [objToDataFieldExpr, matchE, vE, qualifyExprF, qualifyExpr,
                    Aiur.Generic.Expr.map, qualifyPatF] using
                    EvalExprN.matchValue evLoad hsel (.var (by simp))
                | w8 =>
                  obtain ⟨n, hn, rfl⟩ := valOk_w8_bound hr hokU
                  cases hvrU
                  refine ⟨.field (n : F), h0, Heap.Extends.refl h0, ?_, .w8 hn⟩
                  have hsel : SourceSemantics.selectArm world [] h0 (.construct objQName "N" [.field (n : F)])
                      [(qualifyPatF F (pN (.bind "v")), .var "v")] =
                      .ok (some ([("v", .field (n : F))], .var "v")) := by
                    have hmp := matchPattern_construct_binds_fwd (world := world) (h := h0)
                      (enumNm := objQName) (ctorNm := "N") (vars := ["v"]) (ws := [.field (n : F)]) rfl
                    simp only [List.map_cons, List.map_nil] at hmp
                    simp only [SourceSemantics.selectArm, pN, objTy, qualifyPatF, qualifyPat,
                      qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map, bind, Except.bind,
                      pure, Except.pure, List.map_cons, List.map_nil]
                    rw [hmp]; rfl
                  simpa [objToDataFieldExpr, matchE, vE, qualifyExprF, qualifyExpr,
                    Aiur.Generic.Expr.map, qualifyPatF] using
                    EvalExprN.matchValue evLoad hsel (.var (by simp))
                | w16 =>
                  obtain ⟨n, hn, rfl⟩ := valOk_w16_bound hr hokU
                  cases hvrU
                  refine ⟨.field (n : F), h0, Heap.Extends.refl h0, ?_, .w16 hn⟩
                  have hsel : SourceSemantics.selectArm world [] h0 (.construct objQName "N" [.field (n : F)])
                      [(qualifyPatF F (pN (.bind "v")), .var "v")] =
                      .ok (some ([("v", .field (n : F))], .var "v")) := by
                    have hmp := matchPattern_construct_binds_fwd (world := world) (h := h0)
                      (enumNm := objQName) (ctorNm := "N") (vars := ["v"]) (ws := [.field (n : F)]) rfl
                    simp only [List.map_cons, List.map_nil] at hmp
                    simp only [SourceSemantics.selectArm, pN, objTy, qualifyPatF, qualifyPat,
                      qualifyTy, qualifyName_obj, Aiur.Generic.Pattern.map, bind, Except.bind,
                      pure, Except.pure, List.map_cons, List.map_nil]
                    rw [hmp]; rfl
                  simpa [objToDataFieldExpr, matchE, vE, qualifyExprF, qualifyExpr,
                    Aiur.Generic.Expr.map, qualifyPatF] using
                    EvalExprN.matchValue evLoad hsel (.var (by simp))
                | w32 => rw [hr] at hcoreU; simp [isNatCoreRep] at hcoreU
                | w64 => rw [hr] at hcoreU; simp [isNatCoreRep] at hcoreU
                | «enum» ind =>
                  obtain ⟨_, ks, cu, henum, hmemU, rfl⟩ := valOk_enum_inv hr hokU
                  cases hvrU with
                  | ctor atIdxU keyEqU arEqU hvrsU =>
                    rename_i idxU entryU psU
                    cases hvrsU
                    have hceU : cx.ctorEntry? cu.key = some (idxU, entryU) := by
                      simp only [TCx.ctorEntry?, cx]
                      rw [← keyEqU]; exact ctorEntry?_complete hkeys atIdxU
                    let nmU := ctorNameOf idxU cu.key
                    have hnmEq : ctorNameOf idxU entryU.key = nmU := by rw [keyEqU]
                    let armsRaw : List (Lower.Pat × Lower.Expr) := ((cx.cert.enum? ind).getD []).filterMap fun k0 =>
                      (cx.ctorEntry? k0).map fun (idx0, entry0) =>
                        let nm0 := ctorNameOf idx0 entry0.key
                        (pC nm0 [], Aiur.Generic.Expr.construct (enumName ind) (some []) nm0 [])
                    have hmemArm : (.construct (.named objQName []) nmU [],
                        .construct (enumQName ind) (some []) nmU []) ∈
                        armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
                      rw [List.mem_map]
                      refine ⟨(pC nmU [], .construct (enumName ind) (some []) nmU []), ?_, ?_⟩
                      · rw [List.mem_filterMap]
                        refine ⟨cu.key, by simp [cx, henum, hmemU], ?_⟩
                        simp [hceU, hnmEq]
                      · simp [qualifyPatF, qualifyPat, qualifyTy, pC, objTy, qualifyName_obj,
                          qualifyExprF, qualifyExpr, qualifyName_enumName,
                          Aiur.Generic.Pattern.map, Aiur.Generic.Expr.map]
                    have hbeforeArm : ∀ p b,
                        (p, b) ∈ armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
                        ∃ c0, p = .construct (.named objQName []) c0 [] ∧
                          (c0 = nmU → b = .construct (enumQName ind) (some []) nmU []) := by
                      intro p b hm'
                      obtain ⟨arm, harm, heqArm⟩ := List.mem_map.mp hm'
                      obtain ⟨k0, _, hfm⟩ := List.mem_filterMap.mp harm
                      cases hce0 : cx.ctorEntry? k0 with
                      | none => simp [hce0] at hfm
                      | some pr0 =>
                        rcases pr0 with ⟨idx0, entry0⟩
                        simp only [hce0, Option.map_some, Option.some.injEq] at hfm
                        subst hfm
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqArm
                        refine ⟨ctorNameOf idx0 entry0.key, ?_, ?_⟩
                        · simp [qualifyPatF, qualifyPat, qualifyTy, pC, objTy, qualifyName_obj,
                            Aiur.Generic.Pattern.map]
                        · intro hceq
                          simp [qualifyExprF, qualifyExpr, qualifyName_enumName,
                            Aiur.Generic.Expr.map, hceq]
                    have hsel := eval_selectArm_enum_fwd (world := world) (h := h0) hmemArm hbeforeArm
                    refine ⟨.construct (enumQName ind) nmU [], h0, Heap.Extends.refl h0, ?_,
                      .enumVal henum hmemU atIdxU keyEqU (by simpa using arEqU.symm)⟩
                    have evCtor : EvalExprN world (m + 1) [] ([] ++ bodyLoc)
                        (.construct (enumQName ind) (some []) nmU []) h0
                        (.construct (enumQName ind) nmU []) h0 := by
                      simpa [instanceName, Instance.symbol] using
                        (EvalExprN.construct (world := world) (d := m + 1) (types := []) (locals := bodyLoc)
                          (name := enumQName ind) (typeArgs := some []) (ctor := nmU) (before := h0) .nil)
                    simpa [objToDataFieldExpr, matchE, qualifyExprF, qualifyExpr,
                      Aiur.Generic.Expr.map] using
                      EvalExprN.matchValue evLoad (by rw [← List.map_map, map_qualifyArmsF_fwd]; exact hsel) evCtor
                | data d' =>
                  have hval' : validData P cert d' = true := repOf_eq_data_valid_fwd hr
                  have hco' : CoerceTargetOk P cert feat (.data d') uVal := by
                    rw [← hr]; exact CoerceTargetOk.of_valOk hokU
                  obtain ⟨wt, h1, ext1, evFn', htvr'⟩ := ih d' _ _ h0 hdepU hval' hlimU hco' hvrU
                  refine ⟨wt, h1, ext1, ?_, htvr'⟩
                  simp only [objToDataFieldExpr, callE, qualifyExprF, qualifyExpr,
                    qualifyName_objToDataFnName, Aiur.Generic.Expr.map, Option.map_some,
                    List.map_cons, List.map_nil]
                  exact mkF_call evFn' (.cons (by simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using evLoad) .nil) (by omega)
                | obj =>
                  exact ⟨_, h0, Heap.Extends.refl h0, by simpa [objToDataFieldExpr] using evLoad, .obj hvrU⟩
              obtain ⟨wt, h1, ext01, evWt, htvrWt⟩ := hTyped
              by_cases hfp : dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh) = true
              · let addr := h1.length
                let h2 := h1 ++ [wt]
                have ext12 : Heap.Extends h1 h2 := ⟨[wt], rfl⟩
                have hat : h2[addr]? = some wt := by simp [h2, addr]
                have htyWt := TVR_type_eq htvrWt
                have evHead : EvalExprN world (m + 1) [] bodyLoc
                    (qualifyExprF F (.store (objToDataFieldExpr cx (cx.rep sh) (.load (vE (localName k))))))
                    h0 (.ptr (repCoreTy P cert feat (cx.rep sh)) addr) h2 := by
                  simpa [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, htyWt, addr, h2] using
                    EvalExprN.store evWt
                obtain ⟨wstl, h3, ext23, evRest, hfldsRest⟩ :=
                  ihFl (k + 1) _ _ h2 (ext0.trans (ext01.trans ext12)) (by simp at hkl; omega)
                    (fun j hj => by
                      have := hpsMatch (j + 1) (by simp; omega)
                      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
                    (fun sh' hm' => hcore' sh' (List.mem_cons_of_mem _ hm'))
                    (fun u' hm' => hlim' u' (List.mem_cons_of_mem _ hm'))
                    hokTl (hvrsTl.extend (ext01.trans ext12))
                refine ⟨.ptr wt.type addr :: wstl, h3,
                  (ext01.trans ext12).trans ext23, ?_,
                  .consPtr hfp (heapExtends_getElem? ext23 hat) (htvrWt.extend (ext12.trans ext23)) hfldsRest⟩
                simp only [List.length_cons, hRangeEq, List.zip_cons_cons, List.map_cons, hfp, ↓reduceIte]
                rw [htyWt]
                exact .cons evHead evRest
              · have hfpF : dataFieldNeedsPtr cx.P cx.cert cx.feat d (cx.rep sh) = false :=
                  Bool.eq_false_iff.mpr hfp
                obtain ⟨wstl, h3, ext13, evRest, hfldsRest⟩ :=
                  ihFl (k + 1) _ _ h1 (ext0.trans ext01) (by simp at hkl; omega)
                    (fun j hj => by
                      have := hpsMatch (j + 1) (by simp; omega)
                      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
                    (fun sh' hm' => hcore' sh' (List.mem_cons_of_mem _ hm'))
                    (fun u' hm' => hlim' u' (List.mem_cons_of_mem _ hm'))
                    hokTl (hvrsTl.extend ext01)
                refine ⟨wt :: wstl, h3, ext01.trans ext13, ?_,
                  .consInline hfpF (htvrWt.extend ext13) hfldsRest⟩
                simp only [List.length_cons, hRangeEq, List.zip_cons_cons, List.map_cons, hfpF,
                  Bool.false_eq_true, ↓reduceIte]
                exact .cons evWt evRest
      obtain ⟨ws', h1, ext01, evArgs, hflds'⟩ :=
        hEvalFields 0 fl fs ps h (Heap.Extends.refl h) (by omega)
          (fun j hj => by simp) hflCore
          (fun u hu => ⟨hlimFs u hu, by have := valDepth_lt_ctor (c := c) hu; omega⟩)
          hfsOk hvrs
      have hce : cx.ctorEntry? c.key = some (idx, entry) := by
        simp only [TCx.ctorEntry?, cx]; rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
      let nm := ctorNameOf idx c.key
      have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
      let fieldExprs : List Lower.Expr := (fl.zip fvars).map fun (sh, fv) =>
        let fr := cx.rep sh
        let typed := objToDataFieldExpr cx fr (.load (vE fv))
        if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then .store typed else typed
      let nodeExpr : Lower.Expr := .construct (dataName d) (some []) nm fieldExprs
      let bodyArmExpr : Lower.Expr := if dataIsPtr P cert feat d then .store nodeExpr else nodeExpr
      let armsRaw : List (Lower.Pat × Lower.Expr) := D.ctors.filterMap fun (k0, fl0) =>
        (cx.ctorEntry? k0).map fun (idx0, entry0) =>
          let nm0 := ctorNameOf idx0 entry0.key
          let fvars0 := (List.range fl0.length).map localName
          let fEs0 : List Lower.Expr := (fl0.zip fvars0).map fun (sh, fv) =>
            let fr := cx.rep sh
            let typed := objToDataFieldExpr cx fr (.load (vE fv))
            if dataFieldNeedsPtr cx.P cx.cert cx.feat d fr then .store typed else typed
          let n0 : Lower.Expr := Aiur.Generic.Expr.construct (dataName d) (some []) nm0 fEs0
          (pC nm0 (fvars0.map .bind),
            if dataIsPtr P cert feat d then Aiur.Generic.Expr.store n0 else n0)
      have hmemArm : (.construct (.named objQName []) nm (fvars.map .bind),
          qualifyExprF F bodyArmExpr) ∈
          armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
        rw [List.mem_map]
        refine ⟨(pC nm (fvars.map .bind), bodyArmExpr), ?_, ?_⟩
        · rw [List.mem_filterMap]
          refine ⟨(c.key, fl), hct, ?_⟩
          simp [hce, hnmEq, fvars, bodyArmExpr, nodeExpr, fieldExprs]
        · simp [qualifyPatF, qualifyPat, qualifyTy, pC, objTy, qualifyName_obj,
            Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]
      have hbeforeArm : ∀ p b,
          (p, b) ∈ armsRaw.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
          ∃ c0 vs0, p = .construct (.named objQName []) c0 (vs0.map .bind) ∧
            (c0 = nm → vs0 = fvars ∧ b = qualifyExprF F bodyArmExpr) := by
        intro p b hm'
        obtain ⟨arm, harm, heqArm⟩ := List.mem_map.mp hm'
        obtain ⟨⟨k0, fl0⟩, hct0, hfm⟩ := List.mem_filterMap.mp harm
        cases hce0 : cx.ctorEntry? k0 with
        | none => simp [hce0] at hfm
        | some pr0 =>
          rcases pr0 with ⟨idx0, entry0⟩
          simp only [hce0, Option.map_some, Option.some.injEq] at hfm
          subst hfm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqArm
          refine ⟨ctorNameOf idx0 entry0.key, (List.range fl0.length).map localName, ?_, ?_⟩
          · simp [qualifyPatF, qualifyPat, qualifyTy, pC, objTy, qualifyName_obj,
              Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]
          · intro hceq
            have ⟨atIdx0, keyEq0⟩ := ctorEntry?_sound hce0
            have ⟨hidxEq, hentEq⟩ := ctorNameOf_inj_of_keys hnd atIdx0 atIdx (hceq.trans hnmEq.symm)
            subst hidxEq; subst hentEq
            have hk0Eq : k0 = c.key := keyEq0.symm.trans keyEq
            subst hk0Eq
            have hflEq : fl0 = fl := hwfCert d D hD c.key fl0 fl hct0 hct
            subst hflEq
            exact ⟨rfl, by simp [hnmEq, fvars, bodyArmExpr, nodeExpr, fieldExprs]⟩
      have hsel := eval_selectArm_ctor_nodup_fwd (world := world) (h := h) (ws := ps)
        (by simp [fvars, hpsLen]) hmemArm hbeforeArm
      have evNode : EvalExprN world (m + 1) [] bodyLoc (qualifyExprF F nodeExpr) h
          (.construct (dataQName d) nm ws') h1 := by
        simp only [nodeExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_dataName]
        rw [map_qualifyExprF_fwd]
        simpa [instanceName, Instance.symbol, fieldExprs, fvars] using
          (EvalExprN.construct (world := world) (d := m + 1) (types := []) (locals := bodyLoc)
            (name := dataQName d) (typeArgs := some []) (ctor := nm) (before := h) evArgs)
      by_cases hdp : dataIsPtr P cert feat d = true
      · let addr := h1.length
        let h2 := h1 ++ [.construct (dataQName d) nm ws']
        have ext12 : Heap.Extends h1 h2 := ⟨[_], rfl⟩
        have hat : h2[addr]? = some (.construct (dataQName d) nm ws') := by simp [h2, addr]
        have evStore : EvalExprN world (m + 1) [] bodyLoc (qualifyExprF F bodyArmExpr) h
            (.ptr (.enum (dataQName d)) addr) h2 := by
          simpa [bodyArmExpr, hdp, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            Value.type, addr, h2] using EvalExprN.store evNode
        have evX : EvalExprN world (m + 1) [] [("x", .construct objQName (ctorNameOf idx c.key) ps)]
            (.var "x") h (.construct objQName nm ps) h :=
          .var (by simp [nm])
        refine ⟨_, h2, ext01.trans ext12, .intro hprep ?_,
          .dataPtrVal hdp hat hD hct atIdx keyEq arEq hflLen (hflds'.extend ext12)⟩
        simp only [objToDataFn, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
          List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right]
        exact .matchValue evX (by rw [map_qualifyArmsF_fwd]; exact hsel) evStore
      · have hdpF : dataIsPtr P cert feat d = false := Bool.eq_false_iff.mpr hdp
        have evInline : EvalExprN world (m + 1) [] bodyLoc (qualifyExprF F bodyArmExpr) h
            (.construct (dataQName d) nm ws') h1 := by
          simpa [bodyArmExpr, hdpF] using evNode
        have evX : EvalExprN world (m + 1) [] [("x", .construct objQName (ctorNameOf idx c.key) ps)]
            (.var "x") h (.construct objQName nm ps) h :=
          .var (by simp [nm])
        refine ⟨_, h1, ext01, .intro hprep ?_,
          .dataVal hdpF hD hct atIdx keyEq arEq hflLen hflds'⟩
        simp only [objToDataFn, matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
          List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right]
        exact .matchValue evX (by rw [map_qualifyArmsF_fwd]; exact hsel) evInline

/-! #### Forward Simulation of `coerceE` -/

private theorem mapM_arms_spec {α β : Type} {fStep : α → TLowerM β}
    {P_arm : α → β → Prop}
    (hf : ∀ k s0 s1 a, fStep k s0 = .ok (a, s1) → P_arm k a) :
    ∀ (ks0 : List α) (s0 s1 : TState) (as0 : List β),
      ks0.mapM fStep s0 = .ok (as0, s1) →
      (∀ k ∈ ks0, ∃ a ∈ as0, P_arm k a) ∧ (∀ a ∈ as0, ∃ k ∈ ks0, P_arm k a)
  | [], s0, s1, as0, hm0 => by
    simp only [List.mapM, List.mapM.loop, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hm0
    obtain ⟨rfl, _⟩ := hm0
    exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | k0 :: ktl, s0, s1, as0, hm0 => by
    rw [List.mapM_cons] at hm0
    obtain ⟨hd0, sa, hhd, hm0⟩ := tBind_ok_inv hm0
    obtain ⟨atl, sb, htl0, hm0⟩ := tBind_ok_inv hm0
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm0
    obtain ⟨rfl, rfl⟩ := hm0
    have hP0 := hf k0 s0 sa hd0 hhd
    obtain ⟨h1, h2⟩ := mapM_arms_spec hf ktl sa sb atl htl0
    refine ⟨fun k' hk' => ?_, fun a ha => ?_⟩
    · rcases List.mem_cons.mp hk' with rfl | hrest
      · exact ⟨hd0, List.mem_cons_self, hP0⟩
      · obtain ⟨a', hm', hp'⟩ := h1 k' hrest
        exact ⟨a', List.mem_cons_of_mem _ hm', hp'⟩
    · rcases List.mem_cons.mp ha with rfl | hrest
      · exact ⟨k0, List.mem_cons_self, hP0⟩
      · obtain ⟨k', hm', hp'⟩ := h2 a hrest
        exact ⟨k', List.mem_cons_of_mem _ hm', hp'⟩

/-- Forward target validity for `coerceE`: like `CoerceTargetOk`, and additionally ensures
that coercing to `.nat natLimit` receives an actual `.lit (.nat n)` value (always satisfied
on checked FIR flows and `Nat` primitives). -/
def FwdTargetOk (P : Program) (cert : ShapeCert) (feat : Features) (toR : Rep) (v : Fir.Val) :
    Prop :=
  toR = .obj ∨
  (toR = .nat natLimit ∧ ∃ n, v = .lit (.nat n)) ∨
  ∃ s : Shape, repOf P cert feat s = toR ∧ Fir.Shape.ValOk cert dummyEnc s v

theorem FwdTargetOk.of_valOk {P : Program} {cert : ShapeCert} {feat : Features}
    {s : Shape} {v : Fir.Val} (hv : Fir.Shape.ValOk cert dummyEnc s v) :
    FwdTargetOk P cert feat (repOf P cert feat s) v :=
  Or.inr (Or.inr ⟨s, rfl, hv⟩)

theorem FwdTargetOk.obj {P : Program} {cert : ShapeCert} {feat : Features} {v : Fir.Val} :
    FwdTargetOk P cert feat .obj v :=
  Or.inl rfl

theorem FwdTargetOk.natLimit {P : Program} {cert : ShapeCert} {feat : Features} {n : Nat} :
    FwdTargetOk P cert feat (.nat natLimit) (.lit (.nat n)) :=
  Or.inr (Or.inl ⟨rfl, n, rfl⟩)

theorem FwdTargetOk.toCoerceTargetOk {P : Program} {cert : ShapeCert} {feat : Features}
    {toR : Rep} {v : Fir.Val} (h : FwdTargetOk P cert feat toR v) :
    CoerceTargetOk P cert feat toR v := by
  rcases h with h1 | ⟨h2, _⟩ | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- Complete constructive forward simulation for `TypedLower.coerceE` across ALL `isNatCoreRep`
representation pairs! -/
theorem eval_coerceE_complete {P : Program} {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {enums : String → Option Aiur.EnumDecl} {world : World F}
    (fw : TypedForwardWorld P cert sched lp enums world)
    (hwfCert : cert.WF)
    (hdatas : datasNatCoreReps P cert (scanFeatures P) = true)
    {fromR toR : Rep} {e e' : Lower.Expr} {st st' : TState}
    (hco : coerceE { P, cert, feat := scanFeatures P, sched } fromR toR e st = .ok (e', st'))
    (hdem : DemandLe st'.demand lp.demand)
    (hfr : isNatCoreRep fromR = true) (hto : isNatCoreRep toR = true)
    {d0 : Nat} {locals : Environment F Nat} {h h1 : Heap F} {v : Fir.Val} {w : SourceValue F}
    (hlim : ValWithinLimit v)
    (htok : FwdTargetOk P cert (scanFeatures P) toR v)
    (evE : EvalExprN world d0 [] locals (qualifyExprF F e) h w h1)
    (htvr : TVR P cert (scanFeatures P) h1 fromR v w) :
    ∃ d1 w' h', d0 ≤ d1 ∧ Heap.Extends h1 h' ∧
      EvalExprN world d1 [] locals (qualifyExprF F e') h w' h' ∧
      TVR P cert (scanFeatures P) h' toR v w' := by
  have hcoTok : CoerceTargetOk P cert (scanFeatures P) toR v := htok.toCoerceTargetOk
  obtain ⟨hkeys, _, _⟩ := typedLowerProgram_inv fw.lowered
  let feat := scanFeatures P
  let cx : TCx := { P, cert, feat, sched }
  unfold coerceE at hco
  by_cases hsame : (fromR == toR) = true
  · have heq : fromR = toR := beq_iff_eq.mp hsame
    subst heq
    simp only [hsame, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at hco
    obtain ⟨rfl, _⟩ := hco
    exact ⟨d0, w, h1, Nat.le_refl _, Heap.Extends.refl _, evE, htvr⟩
  · have hsameF : (fromR == toR) = false := Bool.eq_false_iff.mpr hsame
    simp only [hsameF, Bool.false_eq_true, ↓reduceIte] at hco
    have go :
        ∀ (fL : ∀ {α : Type}, Except String α → TLowerM α)
          (fF : TLowerM String) (fM : (Demand → Demand) → TLowerM Unit),
          (∀ {α} (r : Except String α) s, fL r s = match r with | .ok a => .ok (a, s) | .error err => .error err) →
          (∀ s, fF s = .ok (localName s.nextLocal, { s with nextLocal := s.nextLocal + 1 })) →
          (∀ u s, fM u s = .ok ((), { s with demand := u s.demand })) →
          (match fromR, toR with
          | .nat a, .nat b => (if a ≤ b then pure e else pure e : TLowerM Lower.Expr)
          | .w8, .nat _ | .w8, .w16 => pure e
          | .w16, .nat _ => pure e
          | .nat a, .w8 =>
            if a ≤ 256 then pure e
            else do fM fun d => { d with needCheckU56 := true }
                    let tmp ← fF
                    return letE tmp e (seqE (callE "check_u8" [vE tmp]) (vE tmp))
          | .nat a, .w16 =>
            if a ≤ 65536 then pure e
            else do fM fun d => { d with needCheckU16 := true }
                    let tmp ← fF
                    return letE tmp e (seqE (callE "check_u16" [vE tmp]) (vE tmp))
          | .nat _, .w32 | .w8, .w32 | .w16, .w32 => do
            fM fun d => { d with needU32OfField := true }
            return callE "u32_of_field" [e]
          | .w32, .nat _ | .w32, .w8 | .w32, .w16 =>
            pure (callE "UInt32::compact_field" [callE "UInt32::compact" [e]])
          | .nat _, .w64 | .w8, .w64 | .w16, .w64 => do
            fM fun d => { d with needU64Bitwise := true }
            return callE "UInt64::from_field" [e]
          | .w64, .nat _ | .w64, .w8 | .w64, .w16 => do
            fM fun d => { d with needU64Bitwise := true }
            return callE "UInt64::to_field" [e]
          | .w32, .w64 => do
            fM fun d => { d with needU64Bitwise := true }
            return callE "UInt64::from_field" [callE "UInt32::compact_field" [callE "UInt32::compact" [e]]]
          | .w64, .w32 => do
            fM fun d => { d with needU64Bitwise := true }
            let tmp ← fF
            return letE tmp e <| callE "UInt32::from_bytes"
              [.array [.index (vE tmp) 0, .index (vE tmp) 1, .index (vE tmp) 2, .index (vE tmp) 3]]
          | .irr, .obj => do fM fun d => { d with needObj := true }; return seqE e erasedE
          | .nat _, .obj | .w8, .obj | .w16, .obj => do
            fM fun d => { d with needObj := true }; return natE e
          | .w32, .obj => do
            fM fun d => { d with needObj := true }
            return natE (callE "UInt32::compact_field" [callE "UInt32::compact" [e]])
          | .w64, .obj => do
            fM fun d => { d with needObj := true, needU64Bitwise := true }
            return natE (callE "UInt64::to_field" [e])
          | .enum ind, .obj => do
            fM fun d => { d with needObj := true }
            let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
            let arms ← ks.mapM fun k => do
              let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce enum: missing ctor")
              let nm := ctorNameOf idx entry.key
              return (Aiur.Generic.Pattern.construct (.named (enumName ind) []) nm [], mk nm [])
            return matchE e arms
          | .data d, .obj =>
            if validData cx.P cx.cert d then do
              fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || datasHasW32 cx }
              return callE (dataToObjFnName d) [e]
            else fL (throw s!"coerce: invalid data {d}")
          | .obj, .irr => do
            fM fun d => { d with needObj := true }; return matchE e [(pC "E" [], .tuple [])]
          | .obj, .nat _ | .obj, .w8 | .obj, .w16 => do
            fM fun d => { d with needObj := true }
            let tmp ← fF; return matchE e [(pN (.bind tmp), vE tmp)]
          | .obj, .w32 => do
            fM fun d => { d with needObj := true, needU32OfField := true }
            let tmp ← fF; return matchE e [(pN (.bind tmp), callE "u32_of_field" [vE tmp])]
          | .obj, .w64 => do
            fM fun d => { d with needObj := true, needU64Bitwise := true }
            let tmp ← fF; return matchE e [(pN (.bind tmp), callE "UInt64::from_field" [vE tmp])]
          | .obj, .enum ind => do
            fM fun d => { d with needObj := true }
            let some ks := cx.cert.enum? ind | fL (throw s!"coerce: unknown enum {ind}")
            let arms ← ks.mapM fun k => do
              let some (idx, entry) := cx.ctorEntry? k | fL (throw "coerce obj→enum: missing ctor")
              let nm := ctorNameOf idx entry.key
              return (pC nm [], Aiur.Generic.Expr.construct (enumName ind) (some []) nm [])
            return matchE e arms
          | .obj, .data d =>
            if validData cx.P cx.cert d then do
              fM fun d0 => { d0 with needObj := true, needDataCoerce := true, needU32OfField := d0.needU32OfField || datasHasW32 cx }
              return callE (objToDataFnName d) [e]
            else fL (throw s!"coerce: invalid data {d}")
          | _, _ => fL (throw s!"unsupported coercion from {reprStr fromR} to {reprStr toR}")) st =
            .ok (e', st') →
          ∃ d1 w' h', d0 ≤ d1 ∧ Heap.Extends h1 h' ∧
            EvalExprN world d1 [] locals (qualifyExprF F e') h w' h' ∧
            TVR P cert (scanFeatures P) h' toR v w' := by
      intro fL fF fM hfL hfF hfM h0
      have hThrow : ∀ {α : Type} (msg : String), (throw msg : Except String α) = .error msg :=
        fun _ => rfl
      cases fromR with
      | w32 => simp [isNatCoreRep] at hfr
      | w64 => simp [isNatCoreRep] at hfr
      | irr =>
        cases toR with
        | obj =>
          simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          cases htvr
          refine ⟨d0, .construct objQName "E" [], h1, Nat.le_refl _, Heap.Extends.refl _, ?_, .obj .erased⟩
          simp only [seqE, erasedE, mk, qualifyExprF, qualifyExpr, qualifyPat,
            Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, qualifyName_obj]
          refine mkF_let_wild evE ?_
          simpa [instanceName, Instance.symbol] using
            (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
              (name := objQName) (typeArgs := some []) (ctor := "E") (before := h1) .nil)
        | _ =>
          simp only [hfL, hThrow] at h0; cases h0
      | nat a =>
        obtain ⟨n, _, hnLim, rfl, rfl⟩ := TVR_nat_inv htvr
        cases toR with
        | nat b =>
          have heEq : e' = e := by
            by_cases hab : a ≤ b <;>
              (simp only [hab, ↓reduceIte, pure, StateT.pure, Except.pure,
                Except.ok.injEq, Prod.mk.injEq] at h0; exact h0.1.symm)
          subst heEq
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE,
            .nat (hcoTok.nat_bound hnLim)⟩
        | w8 =>
          have hn8 : n < 256 := hcoTok.w8_bound
          by_cases ha : a ≤ 256
          · simp only [ha, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h0
            obtain ⟨rfl, _⟩ := h0
            exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE, .w8 hn8⟩
          · simp only [ha, ↓reduceIte, bind, StateT.bind, Except.bind, hfM, hfF,
              pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            have hneed : lp.demand.needCheckU56 = true := hdem.needCheckU56 rfl
            have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneed])
            have hchk8 := evalFnN_check_u8_mk (fw.byteCheck hne)
              (fw.providesCheckU8 (Or.inl hneed)) hn8 h1
            let d1 := max d0 3
            refine ⟨d1, .field (n : F), h1, Nat.le_max_left _ _, Heap.Extends.refl _, ?_, .w8 hn8⟩
            simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map_cons,
              List.map_nil, qualifyName_check_u8]
            refine mkF_let_bind (evE.mono (Nat.le_max_left _ _)) ?_
            refine mkF_let_wild (mkF_call hchk8 (.cons (.var (by simp)) .nil) (by omega)) ?_
            exact .var (by simp)
        | w16 =>
          have hn16 : n < 65536 := hcoTok.w16_bound
          by_cases ha : a ≤ 65536
          · simp only [ha, ↓reduceIte, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h0
            obtain ⟨rfl, _⟩ := h0
            exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE, .w16 hn16⟩
          · simp only [ha, ↓reduceIte, bind, StateT.bind, Except.bind, hfM, hfF,
              pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            have hneed : lp.demand.needCheckU16 = true := hdem.needCheckU16 rfl
            have hne : lp.tier ≠ .none := lp_tier_ne_none_of_usesRangeCheck fw.lowered (by simp [hneed])
            have hchk16 := evalFnN_check_u16_mk fw.hints (fw.byteCheck hne)
              (fw.providesCheckU16 hneed) hn16 h1
            let d1 := max d0 3
            refine ⟨d1, .field (n : F), h1, Nat.le_max_left _ _, Heap.Extends.refl _, ?_, .w16 hn16⟩
            simp only [letE, seqE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
              Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map_cons,
              List.map_nil, qualifyName_check_u16]
            refine mkF_let_bind (evE.mono (Nat.le_max_left _ _)) ?_
            refine mkF_let_wild (mkF_call hchk16 (.cons (.var (by simp)) .nil) (by omega)) ?_
            exact .var (by simp)
        | obj =>
          simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          refine ⟨d0, .construct objQName "N" [.field (n : F)], h1, Nat.le_refl _, Heap.Extends.refl _,
            ?_, .obj (.nat hnLim)⟩
          simpa [natE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj,
            instanceName, Instance.symbol] using
            (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
              (name := objQName) (typeArgs := some []) (ctor := "N") (before := h) (.cons evE .nil))
        | w32 | w64 => simp [isNatCoreRep] at hto
        | _ =>
          simp only [hfL, hThrow] at h0; cases h0
      | w8 =>
        obtain ⟨n, hn8, rfl, rfl⟩ := TVR_w8_inv htvr
        have hnLim : n < natLimit := lt_trans hn8 (by unfold natLimit; omega)
        cases toR with
        | nat b =>
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE,
            .nat (hcoTok.nat_bound hnLim)⟩
        | w16 =>
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE,
            .w16 (by omega)⟩
        | obj =>
          simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          refine ⟨d0, .construct objQName "N" [.field (n : F)], h1, Nat.le_refl _, Heap.Extends.refl _,
            ?_, .obj (.nat hnLim)⟩
          simpa [natE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj,
            instanceName, Instance.symbol] using
            (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
              (name := objQName) (typeArgs := some []) (ctor := "N") (before := h) (.cons evE .nil))
        | w32 | w64 => simp [isNatCoreRep] at hto
        | _ =>
          simp only [hfL, hThrow] at h0; cases h0
      | w16 =>
        obtain ⟨n, hn16, rfl, rfl⟩ := TVR_w16_inv htvr
        have hnLim : n < natLimit := lt_trans hn16 (by unfold natLimit; omega)
        cases toR with
        | nat b =>
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, _⟩ := h0
          exact ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, evE,
            .nat (hcoTok.nat_bound hnLim)⟩
        | obj =>
          simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          refine ⟨d0, .construct objQName "N" [.field (n : F)], h1, Nat.le_refl _, Heap.Extends.refl _,
            ?_, .obj (.nat hnLim)⟩
          simpa [natE, mk, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyName_obj,
            instanceName, Instance.symbol] using
            (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
              (name := objQName) (typeArgs := some []) (ctor := "N") (before := h) (.cons evE .nil))
        | w32 | w64 => simp [isNatCoreRep] at hto
        | _ =>
          simp only [hfL, hThrow] at h0; cases h0
      | «enum» ind =>
        obtain ⟨ks, c, idx, entry, henum, hmem, atIdx, keyEq, har, rfl, rfl⟩ := TVR_enum_inv htvr
        cases toR with
        | obj =>
          obtain ⟨_, st0, hmark, h0⟩ := tBind_ok_inv h0
          rw [hfM] at hmark; cases hmark
          simp only [cx, henum] at h0
          obtain ⟨arms, st1, hmap, h0⟩ := tBind_ok_inv h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          obtain ⟨hIn, hAll⟩ := mapM_arms_spec
            (P_arm := fun k0 arm => ∃ (idx0 : Nat) (entry0 : Lam.CtorInfo),
              cx.ctorEntry? k0 = some (idx0, entry0) ∧
              arm = (Aiur.Generic.Pattern.construct (.named (enumName ind) []) (ctorNameOf idx0 entry0.key) [],
                     mk (ctorNameOf idx0 entry0.key) []))
            (fun k0 s0 s1 a hhd => by
              cases hce0 : ({ P := P, cert := cert, feat := feat, sched := sched } : TCx).ctorEntry? k0 with
              | none => rw [hce0] at hhd; simp [hfL] at hhd
              | some pr0 =>
                rcases pr0 with ⟨idx0, entry0⟩
                rw [hce0] at hhd
                simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hhd
                exact ⟨idx0, entry0, rfl, hhd.1.symm⟩)
            ks _ _ arms hmap
          obtain ⟨armC, hmemRaw, idx', entry', hce', harmEq⟩ := hIn c.key hmem
          have hceC : cx.ctorEntry? c.key = some (idx, entry) := by
            simp only [TCx.ctorEntry?, cx]; rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
          rw [hceC, Option.some.injEq, Prod.mk.injEq] at hce'
          obtain ⟨rfl, rfl⟩ := hce'
          let nm := ctorNameOf idx c.key
          have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
          have hmemArm : (.construct (.named (enumQName ind) []) nm [],
              .construct objQName (some []) nm []) ∈
              arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
            rw [List.mem_map]
            refine ⟨armC, hmemRaw, ?_⟩
            rw [harmEq, hnmEq]
            simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName,
              qualifyExprF, qualifyExpr, mk, qualifyName_obj, Aiur.Generic.Pattern.map,
              Aiur.Generic.Expr.map]
          have hbeforeArm : ∀ p b,
              (p, b) ∈ arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
              ∃ c0, p = .construct (.named (enumQName ind) []) c0 [] ∧
                (c0 = nm → b = .construct objQName (some []) nm []) := by
            intro p b hm'
            obtain ⟨arm0, h0', heq0⟩ := List.mem_map.mp hm'
            obtain ⟨_, _, idx0, entry0, _, harm0⟩ := hAll arm0 h0'
            rw [harm0] at heq0
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq0
            refine ⟨ctorNameOf idx0 entry0.key, ?_, ?_⟩
            · simp [qualifyPatF, qualifyPat, qualifyTy, qualifyName_enumName, Aiur.Generic.Pattern.map]
            · intro hceq
              simp [qualifyExprF, qualifyExpr, mk, qualifyName_obj, Aiur.Generic.Expr.map, hceq]
          have hsel := eval_selectArm_enum_fwd (world := world) (h := h1) hmemArm hbeforeArm
          refine ⟨d0, .construct objQName nm [], h1, Nat.le_refl _, Heap.Extends.refl _, ?_,
            .obj (.ctor atIdx keyEq har.symm .nil)⟩
          simp only [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          refine .matchValue evE (by rw [map_qualifyArmsF_fwd]; exact hsel) ?_
          simpa [instanceName, Instance.symbol] using
            (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
              (name := objQName) (typeArgs := some []) (ctor := nm) (before := h1) .nil)
        | w32 | w64 => simp [isNatCoreRep] at hto
        | _ =>
          simp only [hfL, hThrow] at h0; cases h0
      | data d =>
        cases toR with
        | obj =>
          by_cases hval : validData P cert d = true
          · simp only [cx, hval, ↓reduceIte, bind, StateT.bind, Except.bind, hfM, pure, StateT.pure,
              Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            have hdc : lp.demand.needDataCoerce = true := hdem.needDataCoerce rfl
            obtain ⟨w', h', ext', evFn', hvr'⟩ :=
              evalFnN_dataToObj_fwd fw hwfCert hdatas hdc (valDepth v) d v w h1 (Nat.le_refl _) hval hlim htvr
            let d1 := max d0 (valDepth v + 1)
            refine ⟨d1, w', h', Nat.le_max_left _ _, ext', ?_, .obj hvr'⟩
            simp only [callE, qualifyExprF, qualifyExpr, qualifyName_dataToObjFnName,
              Aiur.Generic.Expr.map, Option.map_some, List.map_cons, List.map_nil]
            exact mkF_call evFn' (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
          · simp only [cx, hval, Bool.false_eq_true, ↓reduceIte, hfL, hThrow] at h0
            cases h0
        | w32 | w64 => simp [isNatCoreRep] at hto
        | _ =>
          simp only [hfL, hThrow] at h0; cases h0
      | obj =>
        have hvr := TVR_obj_inv htvr
        cases toR with
        | irr =>
          simp only [bind, StateT.bind, Except.bind, hfM, pure, StateT.pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hvE : v = .erased := by
            rcases htok with h1 | ⟨h2, _⟩ | ⟨s, hs, hok⟩
            · cases h1
            · cases h2
            · exact valOk_irr_inv hs hok
          subst hvE
          cases hvr
          refine ⟨d0, .tuple [], h1, Nat.le_refl _, Heap.Extends.refl _, ?_, .irr⟩
          have hsel : SourceSemantics.selectArm world [] h1 (.construct objQName "E" [])
              [(qualifyPatF F (pC "E" []), .tuple [])] = .ok (some ([], .tuple [])) := by
            have hmp := matchPattern_construct_binds_fwd (world := world) (h := h1)
              (enumNm := objQName) (ctorNm := "E") (vars := []) (ws := []) rfl
            simp only [List.map_nil] at hmp
            simp only [SourceSemantics.selectArm, pC, objTy, qualifyPatF, qualifyPat, qualifyTy,
              qualifyName_obj, Aiur.Generic.Pattern.map, bind, Except.bind, pure, Except.pure,
              List.map_nil]
            rw [hmp]; rfl
          simpa [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyPatF] using
            EvalExprN.matchValue evE hsel (.tuple .nil)
        | nat b =>
          simp only [bind, StateT.bind, Except.bind, hfM, hfF, pure, StateT.pure,
            Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hvN : ∃ n, v = .lit (.nat n) ∧ n < natLimit := by
            cases hvr with
            | nat hn => exact ⟨_, rfl, hn⟩
            | erased =>
              rcases htok with h1 | ⟨_, _, h2⟩ | ⟨s, hs, hok⟩
              · cases h1
              · cases h2
              · cases hok <;> simp [repOf] at hs
            | str _ =>
              rcases htok with h1 | ⟨_, _, h2⟩ | ⟨s, hs, hok⟩
              · cases h1
              · cases h2
              · cases hok <;> simp [repOf] at hs
            | ctor _ _ _ _ =>
              rcases htok with h1 | ⟨_, _, h2⟩ | ⟨s, hs, hok⟩
              · cases h1
              · cases h2
              · cases hok <;> (simp only [repOf] at hs; first | cases hs | (split at hs <;> cases hs))
          obtain ⟨n, rfl, hnLim⟩ := hvN
          cases hvr
          refine ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, ?_,
            .nat (hcoTok.nat_bound hnLim)⟩
          have hsel : SourceSemantics.selectArm world [] h1 (.construct objQName "N" [.field (n : F)])
              [(qualifyPatF F (pN (.bind (localName st.nextLocal))), .var (localName st.nextLocal))] =
              .ok (some ([(localName st.nextLocal, .field (n : F))], .var (localName st.nextLocal))) := by
            have hmp := matchPattern_construct_binds_fwd (world := world) (h := h1)
              (enumNm := objQName) (ctorNm := "N") (vars := [localName st.nextLocal])
              (ws := [.field (n : F)]) rfl
            simp only [List.map_cons, List.map_nil] at hmp
            simp only [SourceSemantics.selectArm, pN, objTy, qualifyPatF, qualifyPat, qualifyTy,
              qualifyName_obj, Aiur.Generic.Pattern.map, bind, Except.bind, pure, Except.pure,
              List.map_cons, List.map_nil]
            rw [hmp]; rfl
          simpa [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyPatF] using
            EvalExprN.matchValue evE hsel (.var (by simp))
        | w8 =>
          simp only [bind, StateT.bind, Except.bind, hfM, hfF, pure, StateT.pure,
            Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hvN : ∃ n, v = .lit (.nat n) ∧ n < 256 := by
            rcases htok with h1 | ⟨h2, _⟩ | ⟨s, hs, hok⟩
            · cases h1
            · cases h2
            · obtain ⟨n, hn, rfl⟩ := valOk_w8_bound hs hok; exact ⟨n, rfl, hn⟩
          obtain ⟨n, rfl, hn8⟩ := hvN
          cases hvr
          refine ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, ?_, .w8 hn8⟩
          have hsel : SourceSemantics.selectArm world [] h1 (.construct objQName "N" [.field (n : F)])
              [(qualifyPatF F (pN (.bind (localName st.nextLocal))), .var (localName st.nextLocal))] =
              .ok (some ([(localName st.nextLocal, .field (n : F))], .var (localName st.nextLocal))) := by
            have hmp := matchPattern_construct_binds_fwd (world := world) (h := h1)
              (enumNm := objQName) (ctorNm := "N") (vars := [localName st.nextLocal])
              (ws := [.field (n : F)]) rfl
            simp only [List.map_cons, List.map_nil] at hmp
            simp only [SourceSemantics.selectArm, pN, objTy, qualifyPatF, qualifyPat, qualifyTy,
              qualifyName_obj, Aiur.Generic.Pattern.map, bind, Except.bind, pure, Except.pure,
              List.map_cons, List.map_nil]
            rw [hmp]; rfl
          simpa [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyPatF] using
            EvalExprN.matchValue evE hsel (.var (by simp))
        | w16 =>
          simp only [bind, StateT.bind, Except.bind, hfM, hfF, pure, StateT.pure,
            Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          have hvN : ∃ n, v = .lit (.nat n) ∧ n < 65536 := by
            rcases htok with h1 | ⟨h2, _⟩ | ⟨s, hs, hok⟩
            · cases h1
            · cases h2
            · obtain ⟨n, hn, rfl⟩ := valOk_w16_bound hs hok; exact ⟨n, rfl, hn⟩
          obtain ⟨n, rfl, hn16⟩ := hvN
          cases hvr
          refine ⟨d0, .field (n : F), h1, Nat.le_refl _, Heap.Extends.refl _, ?_, .w16 hn16⟩
          have hsel : SourceSemantics.selectArm world [] h1 (.construct objQName "N" [.field (n : F)])
              [(qualifyPatF F (pN (.bind (localName st.nextLocal))), .var (localName st.nextLocal))] =
              .ok (some ([(localName st.nextLocal, .field (n : F))], .var (localName st.nextLocal))) := by
            have hmp := matchPattern_construct_binds_fwd (world := world) (h := h1)
              (enumNm := objQName) (ctorNm := "N") (vars := [localName st.nextLocal])
              (ws := [.field (n : F)]) rfl
            simp only [List.map_cons, List.map_nil] at hmp
            simp only [SourceSemantics.selectArm, pN, objTy, qualifyPatF, qualifyPat, qualifyTy,
              qualifyName_obj, Aiur.Generic.Pattern.map, bind, Except.bind, pure, Except.pure,
              List.map_cons, List.map_nil]
            rw [hmp]; rfl
          simpa [matchE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, qualifyPatF] using
            EvalExprN.matchValue evE hsel (.var (by simp))
        | «enum» ind =>
          obtain ⟨ks, c, henum, hmem, rfl⟩ := hcoTok.enum_inv
          obtain ⟨_, st0, hmark, h0⟩ := tBind_ok_inv h0
          rw [hfM] at hmark; cases hmark
          simp only [cx, henum] at h0
          obtain ⟨arms, st1, hmap, h0⟩ := tBind_ok_inv h0
          simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
          obtain ⟨rfl, rfl⟩ := h0
          cases hvr with
          | ctor atIdx keyEq arEq hvrs =>
            rename_i idx entry ps
            cases hvrs
            obtain ⟨hIn, hAll⟩ := mapM_arms_spec
              (P_arm := fun k0 arm => ∃ (idx0 : Nat) (entry0 : Lam.CtorInfo),
                cx.ctorEntry? k0 = some (idx0, entry0) ∧
                arm = (pC (ctorNameOf idx0 entry0.key) [],
                       Aiur.Generic.Expr.construct (enumName ind) (some []) (ctorNameOf idx0 entry0.key) []))
              (fun k0 s0 s1 a hhd => by
                cases hce0 : ({ P := P, cert := cert, feat := feat, sched := sched } : TCx).ctorEntry? k0 with
                | none => rw [hce0] at hhd; simp [hfL] at hhd
                | some pr0 =>
                  rcases pr0 with ⟨idx0, entry0⟩
                  rw [hce0] at hhd
                  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hhd
                  exact ⟨idx0, entry0, rfl, hhd.1.symm⟩)
              ks _ _ arms hmap
            obtain ⟨armC, hmemRaw, idx', entry', hce', harmEq⟩ := hIn c.key hmem
            have hceC : cx.ctorEntry? c.key = some (idx, entry) := by
              simp only [TCx.ctorEntry?, cx]; rw [← keyEq]; exact ctorEntry?_complete hkeys atIdx
            rw [hceC, Option.some.injEq, Prod.mk.injEq] at hce'
            obtain ⟨rfl, rfl⟩ := hce'
            let nm := ctorNameOf idx c.key
            have hnmEq : ctorNameOf idx entry.key = nm := by rw [keyEq]
            have hmemArm : (.construct (.named objQName []) nm [],
                .construct (enumQName ind) (some []) nm []) ∈
                arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) := by
              rw [List.mem_map]
              refine ⟨armC, hmemRaw, ?_⟩
              rw [harmEq, hnmEq]
              simp [qualifyPatF, qualifyPat, qualifyTy, pC, objTy, qualifyName_obj,
                qualifyExprF, qualifyExpr, qualifyName_enumName, Aiur.Generic.Pattern.map,
                Aiur.Generic.Expr.map]
            have hbeforeArm : ∀ p b,
                (p, b) ∈ arms.map (fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) →
                ∃ c0, p = .construct (.named objQName []) c0 [] ∧
                  (c0 = nm → b = .construct (enumQName ind) (some []) nm []) := by
              intro p b hm'
              obtain ⟨arm0, h0', heq0⟩ := List.mem_map.mp hm'
              obtain ⟨_, _, idx0, entry0, _, harm0⟩ := hAll arm0 h0'
              rw [harm0] at heq0
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq0
              refine ⟨ctorNameOf idx0 entry0.key, ?_, ?_⟩
              · simp [qualifyPatF, qualifyPat, qualifyTy, pC, objTy, qualifyName_obj,
                  Aiur.Generic.Pattern.map]
              · intro hceq
                simp [qualifyExprF, qualifyExpr, qualifyName_enumName, Aiur.Generic.Expr.map, hceq]
            have hsel := eval_selectArm_enum_fwd (world := world) (h := h1) hmemArm hbeforeArm
            refine ⟨d0, .construct (enumQName ind) nm [], h1, Nat.le_refl _, Heap.Extends.refl _, ?_,
              .enumVal henum hmem atIdx keyEq (by simpa using arEq.symm)⟩
            have evCtor : EvalExprN world d0 [] ([] ++ locals)
                (.construct (enumQName ind) (some []) nm []) h1
                (.construct (enumQName ind) nm []) h1 := by
              simpa [instanceName, Instance.symbol] using
                (EvalExprN.construct (world := world) (d := d0) (types := []) (locals := locals)
                  (name := enumQName ind) (typeArgs := some []) (ctor := nm) (before := h1) .nil)
            simpa [matchE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] using
              EvalExprN.matchValue evE (by rw [← List.map_map, map_qualifyArmsF_fwd]; exact hsel) evCtor
        | data d =>
          by_cases hval : validData P cert d = true
          · simp only [cx, hval, ↓reduceIte, bind, StateT.bind, Except.bind, hfM, pure, StateT.pure,
              Except.pure, Except.ok.injEq, Prod.mk.injEq] at h0
            obtain ⟨rfl, rfl⟩ := h0
            have hobj : lp.demand.needObj = true := hdem.needObj rfl
            have hdc : lp.demand.needDataCoerce = true := hdem.needDataCoerce rfl
            obtain ⟨w', h', ext', evFn', htvr'⟩ :=
              evalFnN_objToData_fwd fw hwfCert hdatas hdc hobj (valDepth v) d v w h1 (Nat.le_refl _) hval hlim hcoTok hvr
            let d1 := max d0 (valDepth v + 1)
            refine ⟨d1, w', h', Nat.le_max_left _ _, ext', ?_, htvr'⟩
            simp only [callE, qualifyExprF, qualifyExpr, qualifyName_objToDataFnName,
              Aiur.Generic.Expr.map, Option.map_some, List.map_cons, List.map_nil]
            exact mkF_call evFn' (.cons (evE.mono (Nat.le_max_left _ _)) .nil) (by omega)
          · simp only [cx, hval, Bool.false_eq_true, ↓reduceIte, hfL, hThrow] at h0
            cases h0
        | w32 | w64 => simp [isNatCoreRep] at hto
        | obj => exact absurd (beq_self_eq_true Rep.obj) hsame
    refine go _ _ _ ?_ ?_ ?_ hco
    · intro α r s; cases r <;> rfl
    · intro _; rfl
    · intro _ _; rfl

/-! #### `TVR` 56-Bit Range Extraction & Forward Operand Lowering (`tArgRaw`, `tArgE`) -/

end ForwardCore

section ValWithinLimitFwd

variable {F : Type} [Field F]

mutual

theorem VR_valWithinLimit {P : Program} {h : Heap F} {v : Fir.Val} {w : SourceValue F} :
    VR P objQName bytesQName h v w → ValWithinLimit v
  | .nat hn => .nat hn
  | .str _ => .str _
  | .erased => .erased
  | .ctor (c := c) _ _ _ hvrs => .ctor c (VRs_valWithinLimit hvrs)
termination_by sizeOf v

theorem VRs_valWithinLimit {P : Program} {h : Heap F} {vs : List Fir.Val} {ps : List (SourceValue F)} :
    VRs P objQName bytesQName h vs ps → ∀ v ∈ vs, ValWithinLimit v
  | .nil => fun _ hm => False.elim (List.not_mem_nil hm)
  | .cons _ hvr tl => fun u hu =>
      match List.mem_cons.mp hu with
      | .inl hEq => hEq ▸ VR_valWithinLimit hvr
      | .inr hrest => VRs_valWithinLimit tl u hrest
termination_by sizeOf vs

end

mutual

theorem TVR_valWithinLimit {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    (hdatas : datasNatCoreReps P cert feat = true)
    {r : Rep} (hr : isNatCoreRep r = true) {v : Fir.Val} {w : SourceValue F} :
    TVR P cert feat h r v w → ValWithinLimit v
  | .irr => .erased
  | .nat hlt => .nat (lt_of_lt_of_le hlt (Nat.min_le_right _ _))
  | .w8 hlt => .nat (lt_trans hlt (by unfold natLimit; omega))
  | .w16 hlt => .nat (lt_trans hlt (by unfold natLimit; omega))
  | .w32 _ => by simp [isNatCoreRep] at hr
  | .w64 _ => by simp [isNatCoreRep] at hr
  | .enumVal (c := c) _ _ _ _ _ => .ctor c (fun _ hm => by cases hm)
  | .dataVal (D := D) (c := c) (fl := fl) _ hD hct _ _ _ _ flds =>
    have hflCore : ∀ sh ∈ fl, isNatCoreRep (repOf P cert feat sh) = true := by
      unfold datasNatCoreReps at hdatas
      have h1 := List.all_eq_true.mp hdatas D (List.mem_of_getElem? hD)
      have h2 := List.all_eq_true.mp h1 (c.key, fl) hct
      exact List.all_eq_true.mp h2
    .ctor c (TVRDataFields_valWithinLimit hdatas hflCore flds)
  | .dataPtrVal (D := D) (c := c) (fl := fl) _ _ hD hct _ _ _ _ flds =>
    have hflCore : ∀ sh ∈ fl, isNatCoreRep (repOf P cert feat sh) = true := by
      unfold datasNatCoreReps at hdatas
      have h1 := List.all_eq_true.mp hdatas D (List.mem_of_getElem? hD)
      have h2 := List.all_eq_true.mp h1 (c.key, fl) hct
      exact List.all_eq_true.mp h2
    .ctor c (TVRDataFields_valWithinLimit hdatas hflCore flds)
  | .obj hvr => VR_valWithinLimit hvr
termination_by sizeOf v

theorem TVRDataFields_valWithinLimit {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    (hdatas : datasNatCoreReps P cert feat = true)
    {d : Nat} {fl : List Shape} {fs : List Fir.Val} {ws : List (SourceValue F)}
    (hflCore : ∀ sh ∈ fl, isNatCoreRep (repOf P cert feat sh) = true) :
    TVRDataFields P cert feat h d fl fs ws → ∀ v ∈ fs, ValWithinLimit v
  | .nil => fun _ hm => False.elim (List.not_mem_nil hm)
  | .consInline _ htvr tl => fun u hu =>
      match List.mem_cons.mp hu with
      | .inl hEq => hEq ▸ TVR_valWithinLimit hdatas (hflCore _ List.mem_cons_self) htvr
      | .inr hrest => TVRDataFields_valWithinLimit hdatas
          (fun sh hsh => hflCore sh (List.mem_cons_of_mem _ hsh)) tl u hrest
  | .consPtr _ _ htvr tl => fun u hu =>
      match List.mem_cons.mp hu with
      | .inl hEq => hEq ▸ TVR_valWithinLimit hdatas (hflCore _ List.mem_cons_self) htvr
      | .inr hrest => TVRDataFields_valWithinLimit hdatas
          (fun sh hsh => hflCore sh (List.mem_cons_of_mem _ hsh)) tl u hrest
termination_by sizeOf fs

end

theorem TVRs_valWithinLimit {P : Program} {cert : ShapeCert} {feat : Features} {h : Heap F}
    (hdatas : datasNatCoreReps P cert feat = true)
    {rs : List Rep} {vs : List Fir.Val} {ws : List (SourceValue F)}
    (hrs : ∀ r ∈ rs, isNatCoreRep r = true)
    (htvrs : TVRs P cert feat h rs vs ws) : ∀ v ∈ vs, ValWithinLimit v := by
  induction htvrs with
  | nil => intro _ hm; cases hm
  | @cons r rs v vs w ws htvr _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hrest
    · exact TVR_valWithinLimit hdatas (hrs r List.mem_cons_self) htvr
    · exact ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) u hrest

end ValWithinLimitFwd

end IxCC.AiurBackend.TypedForward
