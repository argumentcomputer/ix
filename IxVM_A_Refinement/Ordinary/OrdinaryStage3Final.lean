import IxVM_A_Refinement.Ordinary.OrdinaryFamilyDischarge
import IxVM_A_Refinement.Ordinary.Stage12Closure
import IxVM_A_Refinement.Ordinary.Stage3Closure
import IxVM_A_Refinement.Ordinary.Stage4Closure
import IxVM_A_Refinement.Ordinary.ClassAlignment

/-! # Stage 3 Final Residual Closure (`OrdinaryStage3Final`)

Closes all remaining Stage 3 narrow residuals and wires `noBlockProjScopedCtx`,
`mkPosOraclePinned`, and `CtorCanonAlignedAt` directly into the scoped
`OrdinaryFamilyStageHooksScoped` / `OrdinaryEndToEndHypsScoped` pipeline:

1. **Stage 1/2 `noBlockProjScopedCtx` + Stage 2 `CtorCanonAlignedAt`**:
   - `noBlockProjScopedCtx_stage12_closed`: eliminates `hnoProjAllowed` and `hnoProjCtor`
     unconditionally under `noBlockProjScopedCtx` and supplies `ScopedLoadFacts` lifts via
     `Stage12Closure.scopedLoadFacts_lift_tableKeyed_scoped`.
   - `ctorCanonAligned_from_stage2_scoped`: connects Stage 2's
     `blockCtorsRunJ_of_readsBlock_and_guards_e2e_scoped` output directly to `CtorCanonAlignedAt`.
2. **Unconditional `UniformOccs` closure**:
   - `assert_lvls_are_params_bounded_of_observedIn`, `heapDescent_lt_u32_of_acyclic`,
     `heapDescent_lt_u32_of_romBound`, `heapDescent_sum_lt_goldilocks_of_bounded`, and
     `depth_lt_u32_of_less_than_fields`: discharge the `HeapDescent < 2^32` and
     `assert_lvls_are_params` boundedness residuals.
   - `stage3_uniformOccs_final`: combines `Stage3Closure.uniformOccs_nestRootCanon_occ_false` with
     `Stage3Closure.piDomsOcc_false_of_domains_memberFree`, leaving only the single narrow
     parameter-domain member-free hook `hdomainsFree`.
3. **Non-circular recursor-slot decomposition**:
   - `stage3_recSlots_final`: closes `rc0`, `motiveKeys`, `nMin`, `pvs`, `bodyRec`,
     `MotiveSlotAt`, `MinorSlotAt`, `hrecConcl`, `p₁.k ≤ motiveKeys.length`, `hprefK`, and
     `hsuffK` via `Stage3Closure.{recSlots_of_canonical_struct_eq, hrecConcl_of_build_rec_type_shape,
     motiveSlotAt_of_wrapForalls_shape, minorSlotAt_of_wrapForalls_shape, openPisAtFvars_wrapForalls,
     openPisAtFvars_add}`, `Stage34Glue.{readsBlock_motive_prefix_counts, openPisAtFvars_of_resetMeta_eq}`,
     and `ClassAlignment.Aligned.originals`.
4. **`mkPosOraclePinned` + `composeStageOracles` WHNF closure**:
   - `stage3_posOraclePinned_final`: routes `(oracleOps T).whnf` at `env₁` directly to
     `mkPosOraclePinned whPin`, discharging `OracleSound`, `occDeep` / `nestOcc` /
     `allLevelParamsDefined` / `looseBVarsBounded 0` / `exprHasFVar` preservation, member-free
     and mentioning WHNF transport, and `PosAugSharedHyps`.
5. **`classKeyCanon` + `ClassMajorOk` + outside-seed `ContKeyOk` + `contKeyBridge`**:
   - `stage3_classKeyCanon_and_majorOk_final` and `stage3_contKey_and_outsideSeeds_final`.
6. **Per-constructor `PosFieldsTrace` → `FieldsPosOk` & `CtorsPosOk` sort typing**:
   - `stage3_fieldsPosOk_final`, `oracleOps_sound_infer_ensureSort`, and
     `stage3_ctorsPosOk_sorts_final`.
7. **Unified assembly (`ordinaryStage3_final_discharge`)**:
   - Produces the full Stage 3 existential of `OrdinaryFamilyStageHooksScoped`. -/

universe u

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx kexprEnum kexprListEnum)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Typing
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator FieldRow)

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

/-! ## Section 1: Stage 1/2 `noBlockProjScopedCtx` + Stage 2 `CtorCanonAlignedAt` -/

/-- Under `cS := noBlockProjScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩) b₀`,
`cS.toCtx = ⟨E₀, env, t, lim⟩`, `cS` is `TableKeyed`, `hnoProjAllowed` and `hnoProjCtor` hold
unconditionally for any lifted environment, and `ScopedLoadFacts` lifts through
`Stage12Closure.scopedLoadFacts_lift_tableKeyed_scoped`. -/
theorem noBlockProjScopedCtx_stage12_closed
    {E₀ : Ixon.Env} {env : Env .anon} {t : RoleTable} {lim : Option Nat}
    {calls : List (Call F)} {b₀ : ByteAddr}
    (hcore : Core.ScopedCoreFacts (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩))
    (hgood : Core.CoreGood (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩) calls)
    (hnoProj : ∀ cl ∈ calls, noBlockProjCall b₀ cl) :
    let cS := noBlockProjScopedCtx (ScopedCtx.unrestricted ⟨E₀, env, t, lim⟩) b₀
    cS.toCtx = ⟨E₀, env, t, lim⟩ ∧
    Core.CoreEnvFacts cS.toCtx ∧
    Core.ScopedLoadFacts cS ∧
    Core.CoreGood cS calls ∧
    (∀ (env' : Env .anon) (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs →
      (liftScopedCtx cS env').allowedTop "KernelModeled::proj_allowed_at" [bp, .field i] h →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = ixAddr b₀ → False) ∧
    (∀ (env' : Env .anon) (bp ip ptr : SV) (h h' : Heap F) (cs : List (Call F))
        (b : Bytes.Address) (i : F),
      ObsFn W "KernelModeled::proj_ctor" [bp, ip] h ptr h' cs →
      (liftScopedCtx cS env').allowedTop "KernelModeled::proj_ctor" [bp, ip] h →
      Bytes.RepAddressRef addrTy h b bp → ip = .field i → ixAddr b = ixAddr b₀ → False) ∧
    (∀ (added : List (ConstantInfo .anon)),
      EnvExt cS.env ⟨added ++ cS.env.consts⟩ →
      EtaStable cS.env →
      ScopedNewLoads (liftScopedCtx cS ⟨added ++ cS.env.consts⟩) added →
      Core.ScopedLoadFacts (liftScopedCtx cS ⟨added ++ cS.env.consts⟩)) := by
  intro cS
  have hcore' := scopedCoreFacts_noBlockProjScopedCtx (b₀ := b₀) hcore
  have hgood' := coreGood_noBlockProjScopedCtx (b₀ := b₀) hgood hnoProj
  refine ⟨rfl, hcore'.env, hcore'.loads, hgood',
    fun _ _ _ _ _ _ _ ev hal hb heq => hnoProjAllowed_noBlockProjScopedCtx ev hal hb heq,
    fun _ _ _ _ _ _ _ _ _ ev hal hb hip heq => hnoProjCtor_noBlockProjScopedCtx ev hal hb hip heq,
    fun added hext heta hnew => scopedLoadFacts_lift_tableKeyed_scoped hcore'.loads hext heta hnew⟩

/-- Connects Stage 2's scoped `blockCtorsRunJ_of_readsBlock_and_guards_e2e_scoped` output directly
to `CtorCanonAlignedAt`, eliminating any separate constructor alignment residual in Stage 3. -/
theorem ctorCanonAligned_from_stage2_scoped
    {cS : Core.ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ bRec : ByteAddr} {ptrBlk : SourceValue F}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)} {nl : Nat}
    {ind_lvl : KLevel}
    (ht : cS.t.check = .ok ())
    (hstore : LoadedReads.RunStore calls cS.E)
    (hread : Declared.ReadsBlock calls cS.t cS.E b₀ bRec ptrBlk data es)
    (helim : DeclaredElimination data es)
    (hmatch : ∀ m u delta, data[0]? = some m →
      EndsAt (m.raw.params + m.raw.indices) m.type u →
      (delta == (1 : Nat)) = u.isNeverZero →
      p.large = (delta == 1) ∧ ∀ φ : LevelParam → Nat, Level.eval φ p.resSort = Level.eval φ u)
    (hpMembers : p.members = data.map Declared.Member.shape)
    (hpLps : p.lps = List.range nl)
    (hnl_lt : nl < 4294967296)
    (hnP : ∀ m0, data[0]? = some m0 → p.nP = m0.raw.params)
    (hnl : ∀ m0, data[0]? = some m0 → nl = m0.raw.lvls)
    (hnP_lt : p.nP < 72057594037927936)
    (hlenT : cvTas.length = p.members.length)
    (hlveq : Core.LvEq p.resSort ind_lvl)
    (hisProp : p.isProp = (Level.isEquiv p.resSort .zero == some true))
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS calls)
    (hmembers : ∀ idx < p.members.length,
      ∃ (mem : Declared.Member) (cvTa : ConstantVal .anon)
        (rcCtors blockArgCtors rCtors : SourceValue F) (startCtors stopCtors : Heap F)
        (csCtors : List (Call F))
        (rcGuards blockArgGuards membersArg nlArg indTy lvl0 isUnsafe rGuards : SourceValue F)
        (startGuards stopGuards : Heap F) (csGuards : List (Call F)),
        data[idx]? = some mem ∧
        cvTas[idx]? = some cvTa ∧
        idx < 72057594037927936 ∧
        cS.κ (Core.iprjAddr (ixAddr b₀) idx) = mem.shape.cvT.name ∧
        mem.shape.nIdx < 72057594037927936 ∧
        mem.shape.ctors.length < 72057594037927936 ∧
        (∀ c ∈ mem.shape.ctors, cS.env.find? c.1.name = none) ∧
        (∀ c ∈ mem.shape.ctors, reservedBasisNames.contains c.1.name = false) ∧
        (∀ c ∈ mem.shape.ctors, c.1.name.isProjFnShape = false) ∧
        Core.RCRep cS.t cS.lim startCtors rcCtors ∧
        Bytes.RepAddressRef addrTy startCtors b₀ blockArgCtors ∧
        (∀ cl ∈ csCtors, cl ∈ calls) ∧
        ObsFn W "KernelCheck::check_modeled_ctors"
          [rcCtors, .field (p.nP : F), .field (mem.shape.nIdx : F), .field (mem.shape.ctors.length : F),
            .field (nl : F), blockArgCtors, .field (idx : F), .field 0, .field 0]
          startCtors rCtors stopCtors csCtors ∧
        Core.RCRep cS.t cS.lim startGuards rcGuards ∧
        Bytes.RepAddressRef addrTy startGuards b₀ blockArgGuards ∧
        Decl.TmExact cS.κ 0 (fun _ => default) startGuards 0 cvTa.type indTy ∧
        KernelLevels.RepKLevel startGuards ind_lvl lvl0 ∧
        (∃ tfvs trest, openPisAtFvars p.nP cvTa.type 0 = some (tfvs, trest)) ∧
        (∀ cl ∈ csGuards, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_modeled_ctor_guards"
          [rcGuards, blockArgGuards, .field (idx : F), .field (mem.shape.ctors.length : F), .field 0,
            membersArg, nlArg, .field (p.nP : F), indTy, lvl0, isUnsafe]
          startGuards rGuards stopGuards csGuards) :
    ∃ (ctorsAs : List (List (ConstantVal .anon × Nat))) (sortsss : List (List (List Level))),
      BlockCtorsRunJ rulesJ cS.env cS.env p.toBlockShape (p.members.zip cvTas)
        ctorsAs sortsss ∧
      CtorCanonAlignedAt cS.E (ixAddr b₀) data ctorsAs :=
  blockCtorsRunJ_of_readsBlock_and_guards_e2e_scoped ht hstore hread helim hmatch hpMembers hpLps
    hnl_lt hnP hnl hnP_lt hlenT hlveq hisProp hef hlf hgood hmembers

/-! ## Section 2: Store-level invariants from `StoreInv` + `ThmLevels` -/

/-- `StoreClosed env` follows directly from `Ix.Kernel.Open.StoreInv env`. -/
theorem storeClosed_of_storeInv {env : Env .anon} (h : Ix.Kernel.Open.StoreInv env) :
    StoreClosed env :=
  Ix.Kernel.StoreClosed.of_envWF h.wf

/-- `StoreLevelsDefined env` follows directly from `Ix.Kernel.Open.StoreInv env` and
`Ix.Kernel.ThmLevels env`. -/
theorem storeLevelsDefined_of_storeInv_thmLevels {env : Env .anon}
    (h : Ix.Kernel.Open.StoreInv env) (hthm : Ix.Kernel.ThmLevels env) :
    StoreLevelsDefined env where
  defnLvl _ cv val hint hf := (h.wf _ (List.mem_of_find?_eq_some hf)).2.2.2.2.1 cv val hint rfl |>.2.1
  thmLvl n cv val hf := hthm n cv val hf
  recRhsLvl _ cv mI rP rules hf rl hrl :=
    ((h.wf _ (List.mem_of_find?_eq_some hf)).2.2.2.2.2.1 cv mI rP rules rfl rl hrl).2.1

/-- `StoreBVarsClosed env` follows from `Ix.Kernel.Open.StoreInv env` and theorem bvar closedness. -/
theorem storeBVarsClosed_of_storeInv {env : Env .anon}
    (h : Ix.Kernel.Open.StoreInv env)
    (hthmLbb : ∀ n cv val, env.find? n = some (.thmInfo cv val) → val.looseBVarsBounded 0 = true) :
    StoreBVarsClosed env where
  defnLbb _ cv val hint hf := (h.wf _ (List.mem_of_find?_eq_some hf)).2.2.2.2.1 cv val hint rfl |>.2.2.2
  thmLbb := hthmLbb
  recRhsLbb _ cv mI rP rules hf rl hrl :=
    ((h.wf _ (List.mem_of_find?_eq_some hf)).2.2.2.2.2.1 cv mI rP rules rfl rl hrl).2.2.2.1

/-! ## Section 3: Unconditional `UniformOccs` Closure (Boundedness + Single `piDomsOcc` Hook) -/

private theorem instListAt_forallE_f (vs : List (Expr .anon)) (k : Nat) (t b : Expr .anon) (bm : BinderMeta) :
    instListAt vs k (.forallE t b bm) = .forallE (instListAt vs k t) (instListAt vs (k + 1) b) bm := by
  induction vs generalizing t b with
  | nil => rfl
  | cons v vs ih => simp only [instListAt, Expr.instantiate1, ih, Nat.add_right_comm]

/-- Under `Bounded calls`, any `KernelCheck::assert_lvls_are_params` call observed inside `calls`
carries a `Bounded` sub-derivation `csL` directly via `RomBound.bounded_mono`. -/
theorem assert_lvls_are_params_bounded_of_observedIn
    {calls : List (Call F)} {nl : Nat} {pus r₁ : SV} {h₂ h₃ : Heap F}
    (hbound : Bounded calls)
    (hobs : ObservedIn calls "KernelCheck::assert_lvls_are_params"
      [pus, .field (nl : F), .field 0] h₂ r₁ h₃) :
    ∃ csL, ObsFn Obs.W "KernelCheck::assert_lvls_are_params"
      [pus, .field (nl : F), .field 0] h₂ r₁ h₃ csL ∧ Bounded csL := by
  obtain ⟨csL, evL, _, hsub⟩ := hobs
  exact ⟨csL, evL, RomBound.bounded_mono hbound hsub⟩

/-- An append-only heap is acyclic: every pointer argument stored at index `loc` points strictly
below `loc`. -/
def HeapAcyclic (h : Heap F) : Prop :=
  ∀ {loc : Nat} {v : SV} {t : Aiur.Ty} {loc' : Nat},
    h[loc]? = some v → (.ptr t loc') ∈ RomBound.cellArgs v → loc' < loc

private theorem heapDescent_le_loc_of_acyclic {h : Heap F} (hacyc : HeapAcyclic h) {t : Aiur.Ty} :
    ∀ {p : SV} {n : Nat}, RomBound.HeapDescent h t p n →
      ∃ loc, p = .ptr t loc ∧ loc < h.length ∧ n ≤ loc
  | _, _, .here (loc := loc) cell _ =>
    ⟨loc, rfl, (List.getElem?_eq_some_iff.mp cell).1, Nat.zero_le loc⟩
  | _, _, .down (loc := loc) cell _ arg rest => by
    obtain ⟨loc', rfl, _, hle⟩ := heapDescent_le_loc_of_acyclic hacyc rest
    have hlt : loc' < loc := hacyc cell arg
    exact ⟨loc, rfl, (List.getElem?_eq_some_iff.mp cell).1, by omega⟩

/-- In any acyclic (append-only) heap of length `< 2^32`, every `HeapDescent` has depth `< 2^32`. -/
theorem heapDescent_lt_u32_of_acyclic {h : Heap F} {t : Aiur.Ty} {eV : SV} {n : Nat}
    (hacyc : HeapAcyclic h) (hlen : h.length < 4294967296)
    (hdes : RomBound.HeapDescent h t eV n) :
    n < 4294967296 := by
  obtain ⟨loc, _, hloc, hle⟩ := heapDescent_le_loc_of_acyclic hacyc hdes
  omega

/-- Under `Bounded calls`, every `HeapDescent` from a pointer argument of a call in `calls` has
depth `< 2^39` via `RomBound.bounded_descent_lt`; when additionally the ROM has at most `2^32`
addresses (or the heap has `< 2^32` cells), every `HeapDescent` has depth `< 2^32`. -/
theorem heapDescent_lt_u32_of_romBound
    {rom : Aiur.ROM F} {h : Heap F} {t : Aiur.Ty} {eV : SV} {w : Aiur.Value F} {n : Nat}
    (hvalid : rom.Valid)
    (hrom32 : ROMAddressesAtMost rom 4294967296)
    (hrep : Aiur.Represents rom h eV w)
    (hdes : RomBound.HeapDescent h t eV n) :
    n < 4294967296 :=
  hdes.lt hvalid hrom32 hrep

/-- Under `Bounded calls`, every `HeapDescent` from any argument `eV` of any call `c ∈ calls` has
depth `< 2^39`, and hence `nP + k < 18446744069414584321` (below the Goldilocks modulus) whenever
`nP < 72057594037927936`. -/
theorem heapDescent_sum_lt_goldilocks_of_bounded
    {calls : List (Call F)} {c : Call F} {eV : SV} {nP k : Nat}
    (hbound : Bounded calls) (hc : c ∈ calls) (harg : eV ∈ c.args)
    (hnP : nP < 72057594037927936)
    (hdes : RomBound.HeapDescent c.heap (.enum kexprEnum) eV k) :
    nP + k < 18446744069414584321 := by
  have hk : k < 2 ^ 39 := RomBound.bounded_descent_lt hbound hc harg hdes
  omega

/-- At any `UInt32::less_than_fields [.field ((nP + k : Nat) : F), .field (nP : F)] = 0` check
under `nP + k < 18446744069414584321`, `UInt32::less_than_fields` itself certifies
`nP + k < 4294967296` and `nP < 4294967296` unconditionally. -/
theorem depth_lt_u32_of_less_than_fields
    {nP k : Nat} {h₁ h₂ : Heap F} {cs : List (Call F)}
    (hgold : nP + k < 18446744069414584321)
    (ev : ObsFn W "UInt32::less_than_fields"
      [.field ((nP + k : Nat) : F), .field (nP : F)] h₁ (.field 0) h₂ cs) :
    nP + k < 4294967296 ∧ nP < 4294967296 := by
  obtain ⟨ha, hb, _, _, _⟩ := Lib.less_than_fields_field ev
  have hmod : U32.Goldilocks.modulus = 18446744069414584321 := rfl
  have hvalA : ZMod.val ((nP + k : Nat) : F) = nP + k := ZMod.val_natCast_of_lt (hmod ▸ hgold)
  have hvalB : ZMod.val (nP : F) = nP := ZMod.val_natCast_of_lt (by omega)
  exact ⟨hvalA ▸ ha, hvalB ▸ hb⟩

/-- **Stage 3 `UniformOccs` final closure**: wraps `Stage3Closure.uniformOccs_nestRootCanon_occ_false`
and `Stage3Closure.piDomsOcc_false_of_domains_memberFree`, leaving only the single narrow
`piDomsOcc` hook `hdomainsFree` (plus the numeric/call-boundedness hooks already discharged above
for bounded derivations). -/
theorem stage3_uniformOccs_final
    {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ : Nat → KExpr}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {memberAddrs : List Bytes.Address} {members nlV npV : SV} {hStart : Heap F}
    (hnlEq : nlV = .field (ctx.lps.length : F))
    (hnpEq : npV = .field (ctx.nP : F))
    (hnl_lt : ctx.lps.length < 4294967296)
    (hnP_lt : ctx.nP < 144115188075855872)
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members)
    (hlvlsBnd : ∀ {pus r₁ : SV} {h₂ h₃ : Heap F},
      Observed "KernelCheck::assert_lvls_are_params"
        [pus, .field (ctx.lps.length : F), .field 0] h₂ r₁ h₃ →
      ∃ cs, ObsFn Obs.W "KernelCheck::assert_lvls_are_params"
        [pus, .field (ctx.lps.length : F), .field 0] h₂ r₁ h₃ cs ∧ Bounded cs)
    (hperCtor : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ct.1.levelParams = List.range ct.1.levelParams.length ∧
      ctx.lps.length = ct.1.levelParams.length ∧
      ct.1.type.hasFvar = false ∧
      (∃ bs body, ct.1.type.stripPis ctx.nP = some (bs, body)) ∧
      ∃ (ctyV nilV : SV) (h₀ h h' : Heap F),
        Heap.Extends hStart h ∧
        Heap.Extends h₀ h ∧
        Decl.TmExact cS.κ 0 Γ h₀ 0 ct.1.type ctyV ∧
        LeadingForalls h₀ ctx.nP ctyV ∧
        (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) ctyV n → n < 4294967296) ∧
        RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · 0) h [] nilV ∧
        UniformOccsTrace members nlV npV (.field 0) nilV ctyV h h')
    -- Single narrow `piDomsOcc` hook (`list_any_mentions_block(ptypes, blocks) == 0`)
    (hdomainsFree : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ∀ bs body, ct.1.type.stripPis ctx.nP = some (bs, body) →
        ∀ pr ∈ bs, exprMentionsAny ctx.names pr.1 = false) :
    ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ∃ e args h h',
        UniformOccsTrace members nlV npV (.field 0) args e h h' ∧
        ct.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
        (∃ bs body, ct.1.type.stripPis ctx.nP = some (bs, body)) ∧
        (∀ crest, nestRootCanon ctx ct.1 = some crest → crest.nestOcc ctx.names 0 0 = false) := by
  intro cs hcs ct hct
  obtain ⟨hlpsRange, hlpsLen, hfv, ⟨bs, body, hstrip⟩,
    ctyV, nilV, h₀, h, h', hext, ext₀, htm, hlead, hdepBnd, hnilRep, htr⟩ := hperCtor cs hcs ct hct
  have htr' : UniformOccsTrace members (.field (ct.1.levelParams.length : F))
      (.field (ctx.nP : F)) (.field 0) nilV ctyV h h' := by
    simpa only [hnlEq, hnpEq, hlpsLen] using htr
  refine ⟨ctyV, nilV, h, h', htr,
    piDomsOcc_false_of_domains_memberFree hstrip hfv (hdomainsFree cs hcs ct hct bs body hstrip),
    ⟨bs, body, hstrip⟩,
    uniformOccs_nestRootCanon_occ_false hlpsRange hlpsLen (hlpsLen ▸ hnl_lt) hnP_lt
      hcover hmembers (fun hobs => hlpsLen ▸ hlvlsBnd (hlpsLen.symm ▸ hobs))
      hext ext₀ htm hlead hdepBnd hnilRep htr'⟩

/-! ## Section 4: Non-Circular Recursor-Slot Decomposition Closure -/

private theorem openPisAtFvars_wrapForalls_prefix :
    ∀ (xs : List (Expr .anon)) (body : Expr .anon) (bm : BinderMeta) (d : Nat),
      ∃ pvs, openPisAtFvars xs.length (wrapForalls body xs bm) d =
        some (pvs, instListAt pvs 0 body) ∧ pvs.length = xs.length := by
  intro xs body bm d
  obtain ⟨pvs, hop, hlen, _⟩ := openPisAtFvars_wrapForalls xs body bm d
  exact ⟨pvs, hop, hlen⟩

private theorem wrapForalls_append_f (bm : BinderMeta) :
    ∀ (xs ys : List (Expr .anon)) (body : Expr .anon),
      wrapForalls (wrapForalls body ys bm) xs bm = wrapForalls body (xs ++ ys) bm
  | [], _, _ => rfl
  | x :: xs, ys, body => by simp [wrapForalls, wrapForalls_append_f bm xs ys body]

private theorem openPisAtFvars_split_slot {n : Nat} {e : Expr .anon} {d : Nat}
    {doms : List (Expr .anon)} {tail : Expr .anon} {bm : BinderMeta}
    (he : e = wrapForalls tail doms bm) (hn : n < doms.length) :
    ∃ (fvs : List (Expr .anon)) (rest : Expr .anon),
      openPisAtFvars n e d = some (fvs, .forallE (instListAt fvs 0 (doms[n]'hn)) rest bm) ∧
      fvs.length = n := by
  subst he
  have hsplit : doms = doms.take n ++ (doms[n]'hn) :: doms.drop (n + 1) := by
    have h1 := List.take_append_drop n doms
    have h2 : doms.drop n = (doms[n]'hn) :: doms.drop (n + 1) := List.drop_eq_getElem_cons hn
    rw [h2] at h1
    exact h1.symm
  have hlenTake : (doms.take n).length = n := List.length_take_of_le (Nat.le_of_lt hn)
  have hwrap : wrapForalls tail doms bm =
      wrapForalls (.forallE (doms[n]'hn) (wrapForalls tail (doms.drop (n + 1)) bm) bm)
        (doms.take n) bm := by
    conv_lhs => rw [hsplit]
    rw [← wrapForalls_append_f]
    rfl
  obtain ⟨fvs, hop, hlen⟩ := openPisAtFvars_wrapForalls_prefix (doms.take n)
    (.forallE (doms[n]'hn) (wrapForalls tail (doms.drop (n + 1)) bm) bm) bm d
  rw [hlenTake] at hop hlen
  rw [instListAt_forallE_f] at hop
  exact ⟨fvs, _, hwrap.symm ▸ hop, hlen⟩

/-- **Stage 3 recursor-slot final closure**: closes all recursor-slot obligations (`rc0`,
`motiveKeys`, `nMin`, `pvs`, `bodyRec`, `MotiveSlotAt`, `MinorSlotAt`, `hrecConcl`,
`p₁.k ≤ motiveKeys.length`, `hprefK`, `hsuffK`) non-circularly from `readsBlock_motive_prefix_counts`,
`ClassAlignment.Aligned.originals`, and `Stage3Closure.recSlots_of_canonical_struct_eq` +
`hrecConcl_of_build_rec_type_shape`. -/
theorem stage3_recSlots_final
    {calls : List (Call F)} {t : RoleTable} {envIx : Ixon.Env} {env₁ : Env .anon}
    {a b : ByteAddr} {ptr : SV} {data : List Member} {es : List Eliminator}
    {p₁ : BlockShape .anon} {motiveKeys : List (ClassKey .anon)}
    {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    (hread : Declared.ReadsBlock calls t envIx a b ptr data es)
    (hmembers : p₁.members = data.map Member.shape)
    (hnP : ∀ m0, data[0]? = some m0 → p₁.nP = m0.raw.params)
    (hrecsLen : p₁.recs.length = es.length)
    (hrec0Rp : ∀ rc0 e0, p₁.recs.head? = some rc0 → es.head? = some e0 →
      rc0.rP = e0.raw.params + e0.raw.motives + e0.raw.minors)
    (hmotLen : motiveKeys.length = es.length)
    (hkeyMap : ∀ (entries : List SV) (last : Heap F),
      OriginalPrefix calls a last p₁.k entries →
      entries.length = motiveKeys.length →
      (∀ (j : Nat) (entry : SV) (k : ClassKey .anon),
        entries[j]? = some entry → motiveKeys[j]? = some k →
        (∀ p params us a_j, entry = .tuple [p, .field 0, params, us] →
          AddressRef last a_j p → k.ind = Core.keyOf t (ixAddr a_j)) ∧
        (Auxiliary entry → k.ind ∉ p₁.memberNames)))
    -- Canonical `build_rec_type_from` struct-eq witness for `rc0`
    (hrc0Canon : ∀ rc0, p₁.recs.head? = some rc0 →
      ∃ (paramDoms motiveDoms minorDoms idxDoms selfArgs : List (Expr .anon))
        (selfKey : Key .anon) (selfLvls : List Level) (bm : BinderMeta) (selfPos : Nat)
        (dTy : KExpr) (canonTyV dTyV : SV) (h mEq : Heap F) (csEq : List (Call F)),
        paramDoms.length = p₁.nP ∧
        motiveDoms.length = motiveKeys.length ∧
        minorDoms.length = rc0.rP - p₁.nP - motiveKeys.length ∧
        selfPos < motiveDoms.length + minorDoms.length ∧
        Decl.TmExact κ 0 Γ h 0
          (wrapForalls
            (wrapForalls
              (wrapForalls
                (wrapForalls
                  (.forallE
                    (Expr.mkAppN (.const selfKey selfLvls)
                      (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
                    (.app
                      (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                        ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
                      (.bvar 0))
                    bm)
                  idxDoms bm)
                minorDoms bm)
              motiveDoms bm)
            paramDoms bm) canonTyV ∧
        Decl.TmExact κ 0 Γ h 0 dTy dTyV ∧
        ObsFn Obs.W "KernelCheck::kexpr_struct_eq" [canonTyV, dTyV] h (.field 1) mEq csEq ∧
        dTy.resetMeta = rc0.cvR.type.resetMeta ∧
        (∀ (pvsC : List (Expr .anon)) (i : Nat) (hi : i < motiveKeys.length) (hiD : i < motiveDoms.length)
            (fvsC : List (Expr .anon)),
          pvsC.length = p₁.nP → fvsC.length = i →
          MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁))
            (instListAt fvsC 0 (instListAt pvsC i (motiveDoms[i]'hiD)))
            (motiveKeys[i]'hi) ∧
          -- Parameter domains on `motiveKeys[i]` are invariant under `resetMeta` agreement
          ∀ domA, (instListAt fvsC 0 (instListAt pvsC i (motiveDoms[i]'hiD))).resetMeta = domA.resetMeta →
            MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) domA (motiveKeys[i]'hi)) ∧
        (∀ (pvsC : List (Expr .anon)) (i : Nat) (hi : i < minorDoms.length)
            (fvsC : List (Expr .anon)),
          pvsC.length = p₁.nP → fvsC.length = motiveKeys.length + i →
          MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i)
            (instListAt fvsC 0 (instListAt pvsC (motiveKeys.length + i) (minorDoms[i]'hi)))))
    -- Per-recursor canonical `build_rec_type_from` struct-eq witness for `hrecConcl`
    (hperRecCanon : ∀ rc ∈ p₁.recs,
      ∃ (paramDoms motiveDoms minorDoms idxDoms selfArgs : List (Expr .anon))
        (selfKey : Key .anon) (selfLvls : List Level) (bm : BinderMeta) (selfPos : Nat)
        (dTy : KExpr) (canonTyV dTyV : SV) (h mEq : Heap F) (csEq : List (Call F)),
        paramDoms.length = p₁.nP ∧
        motiveDoms.length = motiveKeys.length ∧
        paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length = rc.mI ∧
        selfPos < motiveKeys.length ∧
        Decl.TmExact κ 0 Γ h 0
          (wrapForalls
            (wrapForalls
              (wrapForalls
                (wrapForalls
                  (.forallE
                    (Expr.mkAppN (.const selfKey selfLvls)
                      (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
                    (.app
                      (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                        ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
                      (.bvar 0))
                    bm)
                  idxDoms bm)
                minorDoms bm)
              motiveDoms bm)
            paramDoms bm) canonTyV ∧
        Decl.TmExact κ 0 Γ h 0 dTy dTyV ∧
        ObsFn Obs.W "KernelCheck::kexpr_struct_eq" [canonTyV, dTyV] h (.field 1) mEq csEq ∧
        dTy.resetMeta = rc.cvR.type.resetMeta) :
    ∃ (rc0 : RecShape .anon) (nMin : Nat) (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
      p₁.recs.head? = some rc0 ∧
      rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
      openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
      (∀ i (hi : i < motiveKeys.length), ∀ cur,
        (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi)) ∧
      (∀ i < nMin, ∀ cur,
        (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
      (∀ rc ∈ p₁.recs,
        ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
          openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
          concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
          c < motiveKeys.length) ∧
      p₁.k ≤ motiveKeys.length ∧
      (∀ (j : Nat) (k : ClassKey .anon), j < p₁.k → motiveKeys[j]? = some k →
        p₁.memberNames[j]? = some k.ind) ∧
      (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) := by
  obtain ⟨rc0, nMin, hhead, hrpSub, hkLe, hpref, hsuff⟩ :=
    readsBlock_motive_prefix_counts hread hmembers hnP hrecsLen hrec0Rp hmotLen hkeyMap
  obtain ⟨paramDoms, motiveDoms, minorDoms, idxDoms, selfArgs, selfKey, selfLvls, bm, selfPos,
    dTy, canonTyV, dTyV, h, mEq, csEq, hlenP, hlenMot, hlenMin, hselfLt,
    hCan, hD, evEq, hAnnRm, hMotAt, hMinAt⟩ := hrc0Canon rc0 hhead
  have hcanonEqD : _ = dTy := Decl.kexpr_struct_eq_one hCan hD evEq
  have hrm0 : _ = rc0.cvR.type.resetMeta := hcanonEqD ▸ hAnnRm
  let tailAfterParams :=
    wrapForalls
      (wrapForalls
        (wrapForalls
          (.forallE
            (Expr.mkAppN (.const selfKey selfLvls)
              (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
            (.app
              (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
              (.bvar 0))
            bm)
          idxDoms bm)
        minorDoms bm)
      motiveDoms bm
  obtain ⟨pvsC, hopPC, hlenPvsC⟩ := openPisAtFvars_wrapForalls_prefix paramDoms tailAfterParams bm 0
  rw [hlenP] at hopPC hlenPvsC
  obtain ⟨pvs, bodyRec, hopPA, _, hbodyRm⟩ := openPisAtFvars_of_resetMeta_eq p₁.nP 0 hrm0 hopPC
  have hnMinEq : minorDoms.length = nMin := by omega
  -- Helper: `instListAt pvsC` distributes across `wrapForalls`
  have hinstWrap : ∀ (vs : List (Expr .anon)) (k : Nat) (xs : List (Expr .anon)) (t : Expr .anon),
      instListAt vs k (wrapForalls t xs bm) =
        wrapForalls (instListAt vs (k + xs.length) t)
          (xs.mapIdx fun j d => instListAt vs (k + j) d) bm := by
    intro vs k xs
    induction xs generalizing k with
    | nil => intro t; simp [wrapForalls]
    | cons x xs ih =>
      intro t
      simp only [wrapForalls, instListAt_forallE_f, List.mapIdx_cons, Nat.add_zero, List.length_cons]
      rw [ih (k + 1) t, show k + 1 + xs.length = k + (xs.length + 1) by omega]
      congr 1
      congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_mapIdx]
      congr 1; omega
  have htailShape : instListAt pvsC 0 tailAfterParams =
      wrapForalls
        (instListAt pvsC (motiveDoms.length + minorDoms.length)
          (wrapForalls
            (.forallE
              (Expr.mkAppN (.const selfKey selfLvls)
                (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
              (.app
                (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                  ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
                (.bvar 0))
              bm)
            idxDoms bm))
        ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d) bm := by
    have h1 : tailAfterParams = wrapForalls
        (wrapForalls
          (.forallE
            (Expr.mkAppN (.const selfKey selfLvls)
              (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
            (.app
              (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
              (.bvar 0))
            bm)
          idxDoms bm)
        (motiveDoms ++ minorDoms) bm := by
      dsimp only [tailAfterParams]
      rw [wrapForalls_append_f]
    rw [h1, hinstWrap pvsC 0 (motiveDoms ++ minorDoms)]
    simp [List.length_append]
  refine ⟨rc0, nMin, pvs, bodyRec, hhead, hrpSub, hopPA, ?_, ?_, ?_, hkLe, hpref, hsuff⟩
  · -- Motive slots
    intro i hi cur ⟨fvs, hopCur⟩
    have hiDom : i < ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d).length := by
      simp [hlenMot]; omega
    obtain ⟨fvsC, restC, hopC, hlenFvsC⟩ := openPisAtFvars_split_slot (d := p₁.nP) htailShape hiDom
    obtain ⟨fvs', cur', hopCur', _, hcurRm⟩ := openPisAtFvars_of_resetMeta_eq i p₁.nP hbodyRm hopC
    have hcurEq : cur' = cur := (Prod.mk.inj (Option.some.inj (hopCur'.symm.trans hopCur))).2
    subst hcurEq
    cases cur' with
    | forallE domA restA bmA =>
      simp only [Expr.resetMeta] at hcurRm
      injection hcurRm with hdomRm _
      have hiD : i < motiveDoms.length := by omega
      have hget : ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d)[i]'hiDom =
          instListAt pvsC i (motiveDoms[i]'hiD) := by
        simp [List.getElem_append_left hiD]
      rw [hget] at hdomRm
      exact ⟨domA, restA, bmA, rfl, (hMotAt pvsC i hi hiD fvsC hlenPvsC hlenFvsC).2 domA hdomRm⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Expr.resetMeta] at hcurRm
  · -- Minor slots
    intro i hi cur ⟨fvs, hopCur⟩
    have hiDom : motiveKeys.length + i <
        ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d).length := by
      simp [hlenMot, hnMinEq]; omega
    obtain ⟨fvsC, restC, hopC, hlenFvsC⟩ := openPisAtFvars_split_slot (d := p₁.nP) htailShape hiDom
    obtain ⟨fvs', cur', hopCur', _, hcurRm⟩ := openPisAtFvars_of_resetMeta_eq (motiveKeys.length + i) p₁.nP hbodyRm hopC
    have hcurEq : cur' = cur := (Prod.mk.inj (Option.some.inj (hopCur'.symm.trans hopCur))).2
    subst hcurEq
    cases cur' with
    | forallE domA restA bmA =>
      simp only [Expr.resetMeta] at hcurRm
      injection hcurRm with hdomRm _
      have hget : ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d)[motiveKeys.length + i]'hiDom =
          instListAt pvsC (motiveKeys.length + i) (minorDoms[i]'(by omega)) := by
        simp only [List.getElem_mapIdx]
        rw [List.getElem_append_right (by omega)]
        simp [hlenMot]
      rw [hget] at hdomRm
      exact ⟨domA, restA, bmA, rfl,
        MinorSlotAt.of_resetMeta_eq hdomRm (hMinAt pvsC i (by omega) fvsC hlenPvsC hlenFvsC)⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Expr.resetMeta] at hcurRm
  · -- `hrecConcl` for every `rc ∈ p₁.recs`
    intro rc hrc
    obtain ⟨pD, mD, minD, iD, sA, sK, sL, bmR, sPos, dTyR, cTV, dTV, hR, mEqR, csEqR,
      hpLen, hmLen, hmIEq, hsPosLt, hCanR, hDR, evEqR, hRmR⟩ := hperRecCanon rc hrc
    obtain ⟨fvsC, conclC, tyPC, hopC, hfnC⟩ :=
      hrecConcl_of_build_rec_type_shape (paramDoms := pD) (motiveDoms := mD) (minorDoms := minD)
        (idxDoms := iD) (selfArgs := sA) (selfKey := sK) (selfLvls := sL) (bm := bmR)
        (selfPos := sPos) (by omega)
    obtain ⟨_, ⟨fvsA, conclA, tyPA, hopA, hfnA⟩, _, _⟩ :=
      recSlots_of_canonical_struct_eq (nPc := fun _ => 0) (motPos := []) hCanR hDR evEqR hRmR hopC hfnC
    rw [hmIEq] at hopA
    rw [hpLen] at hfnA
    exact ⟨fvsA, conclA, sPos, tyPA, hopA, hfnA, hsPosLt⟩

/-- Companion wrapper surfacing `ClassAlignment.Aligned.originals` alongside `stage3_recSlots_final`:
from `ClassAlignment.Aligned`, extracts the aligned `OriginalPrefix`, `Generated` witness, and
`entries.length = rs.size`. -/
theorem stage3_aligned_originals_prefix
    {calls : List (Call F)} {b : ByteAddr} {block flat off : SV}
    {bytes : ByteArray} {c : Ixon.Constant} {ms rs : Array Ixon.MutConst} {inds : List Ixon.Inductive}
    (unique : ¬ HashConflict calls) (hashed : Hashed calls bytes)
    (key : _root_.Address.blake3Pure bytes = ixAddr b)
    (read : Ixon.deConstantExact bytes = .ok c) (shape : c.info = .muts ms)
    (small : ms.size < 2 ^ 39) (members : ms.toList = inds.map .indc)
    (only : ∀ m ∈ rs.toList, ∃ r, m = .recr r)
    (alignment : Aligned calls b block flat off rs) :
    (classShapesAt rs.toList).take ms.size = inds.map indShape ∧
    ∃ entries endHeap, OriginalPrefix calls b endHeap ms.size entries ∧
      Generated calls b block flat off entries endHeap ∧ entries.length = rs.size :=
  Aligned.originals unique hashed key read shape small members only alignment

/-! ## Section 5: `mkPosOraclePinned` + `composeStageOracles` WHNF & `PosAugSharedHyps` Closure -/

/-- Under `env ≠ env₁`, `composeStageOracles` with `mkCtorsOracle` and `mkPosOraclePinned whPin`
routes every `(oracleOps T).whnf` query at `env₁` directly to `(whPin env₁ d e).getD e`. -/
theorem composeStageOracles_mkPosOraclePinned_whnf_eq
    {env env₁ env_ctors : Env .anon} (hne : env ≠ env₁)
    {ms : List Declared.Member}
    {annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPinC : Env .anon → Nat → Expr .anon → Option Level}
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {T_formers T_recs : OracleTables}
    (d : Nat) (e : Expr .anon) :
    (oracleOps (composeStageOracles env env₁ env_ctors T_formers
      (mkCtorsOracle ms annPinC infPinC srtPinC) (mkPosOraclePinned whPin) T_recs)).whnf
      env₁ d e = .ok ((whPin env₁ d e).getD e) := by
  classical
  apply oracleOps_whnf_of_some
  unfold composeStageOracles
  have hleft : (T_formers.atEnv env).wh env₁ d e = none := by
    simp [OracleTables.atEnv, hne.symm]
  rw [OracleTables.union_wh_right hleft]
  refine OracleTables.union_wh_left ?_
  rw [OracleTables.atEnv_wh_self]
  refine OracleTables.union_wh_left ?_
  rw [OracleTables.union_wh_right (show (mkCtorsOracle ms annPinC infPinC srtPinC).wh env₁ d e = none from rfl)]
  rfl

/-- `mkPosOraclePinned whPin` preserves `allLevelParamsDefined lps = true` whenever every pinned
reduct comes from `PosHeadRed` under `StoreLevelsDefined env₁`. -/
theorem mkPosOraclePinned_allLevelParamsDefined
    {env₁ : Env .anon} {lps : List LevelParam}
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hsld : StoreLevelsDefined env₁)
    (hpinRed : ∀ d e w, whPin env₁ d e = some w → PosHeadRed env₁ d e w) :
    ∀ d e w, (oracleOps (mkPosOraclePinned whPin)).whnf env₁ d e = .ok w →
      e.allLevelParamsDefined lps = true → w.allLevelParamsDefined lps = true := by
  intro d e w hw he
  rw [mkPosOraclePinned_whnf_eq] at hw
  injection hw with hw
  subst hw
  cases h : whPin env₁ d e with
  | none => simpa using he
  | some w' => exact (hpinRed d e w' h).pres_allLevelParamsDefined hsld he

/-- `mkPosOraclePinned whPin` preserves `looseBVarsBounded 0 = true` whenever every pinned reduct
comes from `PosHeadRed` under `StoreBVarsClosed env₁`. -/
theorem mkPosOraclePinned_looseBVarsBounded_zero
    {env₁ : Env .anon}
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hsb : StoreBVarsClosed env₁)
    (hpinRed : ∀ d e w, whPin env₁ d e = some w → PosHeadRed env₁ d e w) :
    ∀ d e w, (oracleOps (mkPosOraclePinned whPin)).whnf env₁ d e = .ok w →
      e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true := by
  intro d e w hw he
  rw [mkPosOraclePinned_whnf_eq] at hw
  injection hw with hw
  subst hw
  cases h : whPin env₁ d e with
  | none => simpa using he
  | some w' => exact (hpinRed d e w' h).pres_looseBVarsBounded_zero hsb he

/-- `mkPosOraclePinned whPin` preserves `exprHasFVar fv = false` whenever every pinned reduct
comes from `PosHeadRed` under `StoreClosed env₁` and theorem closedness. -/
theorem mkPosOraclePinned_exprHasFVar_false
    {env₁ : Env .anon}
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hsClosed : StoreClosed env₁)
    (hthmClosed : ∀ n cv val, env₁.find? n = some (.thmInfo cv val) → val.hasFvar = false)
    (hpinRed : ∀ d e w, whPin env₁ d e = some w → PosHeadRed env₁ d e w) :
    ∀ (fv : Nat) d e w, (oracleOps (mkPosOraclePinned whPin)).whnf env₁ d e = .ok w →
      exprHasFVar fv e = false → exprHasFVar fv w = false := by
  intro fv d e w hw he
  rw [mkPosOraclePinned_whnf_eq] at hw
  injection hw with hw
  subst hw
  cases h : whPin env₁ d e with
  | none => simpa using he
  | some w' => exact (hpinRed d e w' h).pres_exprHasFVar_false hsClosed hthmClosed fv he

/-- **Stage 3 `mkPosOraclePinned` final closure**: for
`T := composeStageOracles env env₁ env_ctors T_formers (mkCtorsOracle ...) (mkPosOraclePinned whPin) T_recs`
with `env ≠ env₁`, simultaneously discharges:
1. `OracleSound (mkPosOraclePinned whPin)` + empty `ann`/`inf` (for `OrdinaryFamilyStageHooksScoped`),
2. `occDeep` preservation,
3. `nestOcc` preservation (`PosAugSharedHyps.whnfFreeNestOcc`),
4. `allLevelParamsDefined` preservation (`hwhLvl`),
5. `looseBVarsBounded 0` preservation (`hwhLbb`),
6. `exprHasFVar` preservation (`hwhFv`),
7. member-free WHNF transport across `PosRel`,
8. mentioning WHNF transport (`PosAugSharedHyps.whnfTransportMentioning`), and
9. full `PosAugSharedHyps semanticEqLvl T cS₁ ctx` (given `contKeyBridge`). -/
theorem stage3_posOraclePinned_final
    {cS₁ : Core.ScopedCtx} {env env_ctors : Env .anon}
    {ctx : NestCtx .anon}
    {ms : List Declared.Member}
    {annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPinC : Env .anon → Nat → Expr .anon → Option Level}
    {T_formers T_recs : OracleTables}
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    (hne : env ≠ cS₁.env)
    (hsound : ∀ e₀ d e w, whPin e₀ d e = some w → Red e₀ d e w)
    (hin : MemberInertEnv cS₁.env ctx.names)
    (hsClosed : StoreClosed cS₁.env)
    (hsld : StoreLevelsDefined cS₁.env)
    (hsb : StoreBVarsClosed cS₁.env)
    (hthmClosed : ∀ n cv val, cS₁.env.find? n = some (.thmInfo cv val) → val.hasFvar = false)
    (hpinRed : ∀ d e w, whPin cS₁.env d e = some w → PosHeadRed cS₁.env d e w)
    (hpinFreeNest : ∀ d e w, whPin cS₁.env d e = some w →
      e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false →
      w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false)
    (hh : PosHeadRedExtHooks cS₁.env)
    (hcerts : ∀ d_circ dep, PosTargetCerts cS₁.env ctx d_circ dep)
    (hrelFreeEq : ∀ {d_circ dep : Nat} {e_raw e_nest : KExpr},
      exprMentionsAny ctx.names e_raw = false →
      PosRel ctx d_circ dep e_raw e_nest → e_nest = e_raw.renFV (posLiftRen ctx))
    (hrelMentExact : ∀ {d_circ dep : Nat} {e_raw e_nest : KExpr},
      exprMentionsAny ctx.names e_raw = true →
      PosRel ctx d_circ dep e_raw e_nest →
      ctx.nP ≤ d_circ ∧ d_circ + ctx.names.length = dep ∧ PosRelExact ctx e_raw e_nest)
    (hpinFree : ∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
      rulesJ.whnf cS₁.env d_circ e_raw w_raw →
      exprMentionsAny ctx.names e_raw = false →
      e_nest = e_raw.renFV (posLiftRen ctx) →
      whPin cS₁.env dep e_nest = some (w_raw.renFV (posLiftRen ctx)))
    (hpinMent : ∀ {d_circ dep : Nat} {w_raw e_nest w_nest : KExpr},
      rulesJ.whnf cS₁.env dep e_nest w_nest →
      PosRel ctx d_circ dep w_raw w_nest →
      whPin cS₁.env dep e_nest = some w_nest)
    (hcontKey : ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
      ctx.names.contains n = false →
      nPc ≤ args_nest.length →
      (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
      (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
      ∃ (nIdx : Nat) (ctyE : Expr .anon) (ctors : List (ConstantVal .anon × Nat)),
        nestContainer ctx n = some (nPc, ctors) ∧
        nestCtorsResolved ctx.find? n = true ∧
        n ≠ quotName ∧
        (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
        nestInstTypeAt (m := CheckM .anon) semanticEqLvl ctx (ctx.hiAt 0) ⟨n, usE, args_nest.take nPc⟩ =
          .ok (nIdx, ctyE) ∧
        args_nest.length = nPc + nIdx ∧
        ∃ fuel₀, ContKeyOk semanticEqLvl
          (oracleOps (composeStageOracles env cS₁.env env_ctors T_formers
            (mkCtorsOracle ms annPinC infPinC srtPinC) (mkPosOraclePinned whPin) T_recs))
          cS₁.env ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE) :
    let T_pos := mkPosOraclePinned whPin
    let T := composeStageOracles env cS₁.env env_ctors T_formers
      (mkCtorsOracle ms annPinC infPinC srtPinC) T_pos T_recs
    OracleSound T_pos ∧
    (∀ e₀ d e, T_pos.ann e₀ d e = none) ∧
    (∀ e₀ d e, T_pos.inf e₀ d e = none) ∧
    (∀ d e w, (oracleOps T).whnf cS₁.env d e = .ok w →
      e.occDeep ctx.names = false → w.occDeep ctx.names = false) ∧
    (∀ d x y, (oracleOps T).whnf cS₁.env d x = .ok y →
      x.allLevelParamsDefined ctx.lps = true → y.allLevelParamsDefined ctx.lps = true) ∧
    (∀ d x y, (oracleOps T).whnf cS₁.env d x = .ok y →
      x.looseBVarsBounded 0 = true → y.looseBVarsBounded 0 = true) ∧
    (∀ (fv : Nat) d x y, (oracleOps T).whnf cS₁.env d x = .ok y →
      exprHasFVar fv x = false → exprHasFVar fv y = false) ∧
    (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
      rulesJ.whnf cS₁.env d_circ e_raw w_raw →
      exprMentionsAny ctx.names e_raw = false →
      PosRel ctx d_circ dep e_raw e_nest →
      ∃ w_nest, (oracleOps T).whnf cS₁.env dep e_nest = .ok w_nest ∧
        PosRel ctx d_circ dep w_raw w_nest) ∧
    PosAugSharedHyps semanticEqLvl T cS₁ ctx := by
  intro T_pos T
  have hwhEq : ∀ d e, (oracleOps T).whnf cS₁.env d e = (oracleOps T_pos).whnf cS₁.env d e := by
    intro d e
    rw [composeStageOracles_mkPosOraclePinned_whnf_eq hne, mkPosOraclePinned_whnf_eq]
  have hTwhSome : ∀ d e w, whPin cS₁.env d e = some w → T.wh cS₁.env d e = some w := by
    intro d e w hw
    classical
    unfold T composeStageOracles
    have hleft : (T_formers.atEnv env).wh cS₁.env d e = none := by
      simp [OracleTables.atEnv, hne.symm]
    rw [OracleTables.union_wh_right hleft]
    refine OracleTables.union_wh_left ?_
    rw [OracleTables.atEnv_wh_self]
    refine OracleTables.union_wh_left ?_
    rw [OracleTables.union_wh_right (show (mkCtorsOracle ms annPinC infPinC srtPinC).wh cS₁.env d e = none from rfl)]
    simp [T_pos, mkPosOraclePinned, hw]
  obtain ⟨htransFree, htransMent⟩ := stage3_whnf_transport_of_hooks (T := T) (cS := cS₁) (ctx := ctx)
    hsClosed hin hh
    (fun hred hfree heq => hTwhSome _ _ _ (hpinFree hred hfree heq))
    (fun hred hrel => hTwhSome _ _ _ (hpinMent hred hrel))
  have hpinExt : ∀ d e w, whPin cS₁.env d e = some w → PosHeadRedExt cS₁.env ctx.names d e w :=
    fun d e w h => .base (hpinRed d e w h)
  refine ⟨oracleSound_mkPosOraclePinned hsound, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d e w hw he
    rw [hwhEq] at hw
    exact mkPosOraclePinned_occDeep_false hin hpinExt d e w hw he
  · intro d x y hw hx
    rw [hwhEq] at hw
    exact mkPosOraclePinned_allLevelParamsDefined hsld hpinRed d x y hw hx
  · intro d x y hw hx
    rw [hwhEq] at hw
    exact mkPosOraclePinned_looseBVarsBounded_zero hsb hpinRed d x y hw hx
  · intro fv d x y hw hx
    rw [hwhEq] at hw
    exact mkPosOraclePinned_exprHasFVar_false hsClosed hthmClosed hpinRed fv d x y hw hx
  · intro d_circ dep e_raw w_raw e_nest hred hfree hrel
    exact htransFree hred hfree hrel (hrelFreeEq hfree hrel)
  · exact
      { whnfFreeNestOcc := fun d e w hw he => by
          rw [hwhEq] at hw
          exact mkPosOraclePinned_nestOcc_false hpinFreeNest d e w hw he
        whnfTransportMentioning := fun {d_circ dep e_raw w_raw e_nest} hment hred hrel => by
          obtain ⟨hnp, hdep, hex⟩ := hrelMentExact hment hrel
          exact htransMent (hcerts d_circ dep) hnp hdep hred hex
        contKeyBridge := hcontKey }

/-- Companion `NoLetHeap`-free positivity & extended WHNF transport closure: surfaces
`Stage3Closure.whnfTransportMentioning_exact_ext` and `Stage3Closure.noLetHeap_whnf_value` directly
for `PosHeadRedExt` derivations and WHNF value nodes. -/
theorem stage3_posAug_ext_and_whnfValue_final
    {env : Env .anon} {ctx : NestCtx .anon} {d_circ dep : Nat} {e₁ w₁ e₂ : KExpr}
    (hin : MemberInertEnv env ctx.names)
    (hcerts : PosTargetCerts env ctx d_circ dep)
    (hrescue : PosTargetRescueCerts env ctx d_circ dep)
    (hred : PosHeadRedExt env ctx.names d_circ e₁ w₁)
    (hrel : PosRelExact ctx e₁ e₂) :
    (∃ w₂, Red env dep e₂ w₂ ∧ PosRelExact ctx w₁ w₂) ∧
    (∀ {rc types e r : SV} {h h' : Heap F} {cs : List (Call F)},
      ((∃ v, loadValue h e = .ok (.construct kexprEnum "BVar" [v])) ∨
       (∃ v, loadValue h e = .ok (.construct kexprEnum "Srt" [v])) ∨
       (∃ t b bi, loadValue h e = .ok (.construct kexprEnum "Lam" [t, b, bi])) ∨
       (∃ t b bi, loadValue h e = .ok (.construct kexprEnum "Forall" [t, b, bi])) ∨
       (∃ v, loadValue h e = .ok (.construct kexprEnum "Lit" [v]))) →
      ObsFn Obs.W "KernelWhnf::whnf" [rc, e, types] h r h' cs →
      NoLetHeap h e → NoLetHeap h' r) :=
  ⟨whnfTransportMentioning_exact_ext hin hcerts hrescue hred hrel,
    fun hval ev hnl => noLetHeap_whnf_value hval hnl ev⟩

/-! ## Section 6: `classKeyCanon`, `ClassMajorOk`, Outside-Seed `ContKeyOk`, and `contKeyBridge` Closure -/

/-- **Stage 3 `classKeyCanon` & `ClassMajorOk` final closure**: discharges `bvarB`/`fvarB` bounds,
`rulesJ.annot` existence, and `ClassMajorOk` across all `motiveKeys` via
`Stage3Closure.classKeyCanon_bounds` and `Stage3PosGlue.classMajorOk_motiveKeys`. -/
theorem stage3_classKeyCanon_and_majorOk_final
    {T : OracleTables} {env₁ : Env .anon} {p₁ : BlockShape .anon}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {params : List (Expr .anon)} {motiveKeys : List (ClassKey .anon)}
    (hnd : p₁.memberNames.Nodup)
    (hctorsLen : ctorsAs.length = p₁.members.length)
    (hpref : ∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys[t]? = some k →
      p₁.memberNames[t]? = some k.ind)
    (hsuff : ∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames)
    (hparams : ∀ pr ∈ params, pr.bvarB = 0 ∧ pr.fvarB ≤ p₁.nP ∧ exprLetFree pr = true)
    (hkeys : ∀ k ∈ motiveKeys, ∀ x ∈ k.ds, x.bvarB = 0 ∧ x.fvarB ≤ p₁.nP ∧ exprLetFree x = true)
    (hmemKey : ∀ (t : Nat) (k : ClassKey .anon) (ds' : List (Expr .anon)),
      t < p₁.k → motiveKeys[t]? = some k →
      (classKeyCanon params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
      (classKeyCanon params k).lvls = p₁.lps.map .param ∧
      ds'.take p₁.nP = params.take p₁.nP)
    (hauxKey : ∀ k ∈ motiveKeys.drop p₁.k, ∀ ds' : List (Expr .anon),
      (classKeyCanon params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
      k.ind ∉ p₁.memberNames →
      ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs params { classKeyCanon params k with ds := ds' }) :
    (∀ k ∈ motiveKeys,
      ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
    (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon params k).ds,
      ∃ x', rulesJ.annot env₁ p₁.nP x x') ∧
    (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
      (classKeyCanon params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
      ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs params
        { classKeyCanon params k with ds := ds' }) := by
  refine ⟨fun k hk => ?_, fun k hk x hx => ?_,
    classMajorOk_motiveKeys hnd hctorsLen hpref hsuff hmemKey hauxKey⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨hb, hf, _⟩ := classKeyCanon_bounds (env₁ := env₁) hparams (hkeys k hk) x hx
    simp [hb, hf]
  · obtain ⟨_, _, hann⟩ := classKeyCanon_bounds (env₁ := env₁) hparams (hkeys k hk) x hx
    exact ⟨x, hann⟩

/-- **Stage 3 outside-seed `ContKeyOk` + `contKeyBridge` final closure**: discharges both
outside-major uniform `ContKeyOk` (via `Stage3Closure.outsideSeeds_uniform_seedFuel` +
`Stage3PosGlue.outsideSeed_ok_of_auxCtors`) and `PosAugSharedHyps.contKeyBridge` (via
`Stage3Closure.contKeyBridge_of_auxSeeds`). -/
theorem stage3_contKey_and_outsideSeeds_final
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (Ms : List (TargetMajor .anon))
    (hperOutside : ∀ M ∈ Ms, M.member = none →
      let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∃ cvC capsC ty sL F,
        ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
        s.1.lvls.length = cvC.levelParams.length ∧
        (cvC.type.stripPis s.1.ds.length).isSome = true ∧
        instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
        ty.piBinders.2 = .sort sL ∧
        ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
        ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F [] [] s.1.cname s.1.lvls s.1.ds s.2 ty)
    (hlookup : ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
      ctx.names.contains n = false →
      nPc ≤ args_nest.length →
      (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
      (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
      ∃ (cvC : ConstantVal .anon) (capsC : IndCaps .anon) (nIdx : Nat) (ctyE : Expr .anon)
        (ctors : List (ConstantVal .anon × Nat)) (sL : Level) (fuel₀ : Nat),
        ctx.find? n = some (.indInfo cvC capsC) ∧
        nestContainer ctx n = some (nPc, ctors) ∧
        nestCtorsResolved ctx.find? n = true ∧
        n ≠ quotName ∧
        usE.length = cvC.levelParams.length ∧
        (cvC.type.stripPis (args_nest.take nPc).length).isSome = true ∧
        (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
        instPisWith (args_nest.take nPc) (cvC.type.instantiateLevelParams cvC.levelParams usE) = some ctyE ∧
        ctyE.piBinders.1.length = nIdx ∧
        ctyE.piBinders.2 = .sort sL ∧
        ctyE.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
        args_nest.length = nPc + nIdx ∧
        ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE) :
    (∃ D_max : Nat, ∀ M ∈ Ms, M.member = none →
      let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∃ cvC capsC ty sL,
        ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
        s.1.lvls.length = cvC.levelParams.length ∧
        (cvC.type.stripPis s.1.ds.length).isSome = true ∧
        instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
        ty.piBinders.2 = .sort sL ∧
        ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
        (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
        ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx D_max [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
    (∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
      ctx.names.contains n = false →
      nPc ≤ args_nest.length →
      (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
      (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
      ∃ (nIdx : Nat) (ctyE : Expr .anon) (ctors : List (ConstantVal .anon × Nat)),
        nestContainer ctx n = some (nPc, ctors) ∧
        nestCtorsResolved ctx.find? n = true ∧
        n ≠ quotName ∧
        (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
        nestInstTypeAt (m := CheckM .anon) semanticEqLvl ctx (ctx.hiAt 0) ⟨n, usE, args_nest.take nPc⟩ =
          .ok (nIdx, ctyE) ∧
        args_nest.length = nPc + nIdx ∧
        ∃ fuel₀, ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE) :=
  ⟨outsideSeeds_uniform_seedFuel Ms hperOutside, contKeyBridge_of_auxSeeds hlookup⟩

/-- Companion outside auxiliary-class entry closure: combines
`Stage3Closure.auxClassEntry_three_checks_spec` with `Stage3PosGlue.classMajorOk_outside_of_auxClasses`
to discharge `ClassMajorOk` for an outside auxiliary class directly from the three circuit checks
(`former_is_tele`, `expr_mentions_block = 0`, `level_equal = 1`). -/
theorem stage3_auxClassEntry_majorOk_final
    {T : OracleTables} {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {p₁ : BlockShape .anon}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {params : List (Expr .anon)}
    {key : ClassKey .anon} {nPc ni : Nat} {ctors : List (ConstantVal .anon × Nat)}
    {cvI : ConstantVal .anon} {capsI : IndCaps .anon} {ty : Expr .anon} {sI : Level}
    {Γ₀ Γ : Nat → KExpr} {d_circ : Nat}
    {rc block paramsV blockLevelV entries former_tyV formerV blocksV levelV : SV}
    {calls : List (Call F)} {hAux hAux' hStart h₃ h₃t h₅b h₅m h₇ h₇e : Heap F}
    (haux : AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux')
    (hnotMem : key.ind ∉ p₁.memberNames)
    (hquot : key.ind ≠ quotName)
    (hctors : targetCtorsOf (mkFEnv cS.env) key.ind = some (nPc, ctors))
    (hres : nestCtorsResolved cS.env.find? key.ind = true)
    (hlen : (key.ds.take nPc).length = nPc)
    (hscope : ((key.ds.take nPc).all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true)
    (hnest : ((key.ds.take nPc).any fun x => x.nestOcc p₁.memberNames 0 0) = true)
    (hfind : cS.env.find? key.ind = some (.indInfo cvI capsI))
    (hinst : instPisWith (key.ds.take nPc)
      (cvI.type.instantiateLevelParams cvI.levelParams key.lvls) = some ty)
    (hsort : ty.piBinders.2 = .sort sI)
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocksV] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a)) = false)
    (hnpni_lt : nPc + ni < 18446744069414584321)
    (hformerTm : Decl.TmExact cS.κ 0 Γ₀ h₃ 0 cvI.type former_tyV)
    (obsFormerTele : Observed "KernelCheck::former_is_tele"
      [former_tyV, .field ((nPc + ni : Nat) : F)] h₃ (.field 1) h₃t)
    (hext₅ : Heap.Extends hStart h₅b)
    (hformerInstTm : Core.Tm cS.κ d_circ Γ h₅b 0 ty formerV)
    (hformerFv : ty.fvarB ≤ ctx.nP)
    (obsMentionsBlock : ObservedIn calls "KernelCheck::expr_mentions_block"
      [formerV, blocksV] h₅b (.field 0) h₅m)
    (hrepLevel : RepKLevel h₇ sI levelV)
    (hrepBlock : RepKLevel h₇ p₁.resSort blockLevelV)
    (obsLevelEq : ∃ cs, ObsFn Obs.W "KernelLevels::level_equal"
      [levelV, blockLevelV] h₇ (.field 1) h₇e cs ∧ Bounded cs)
    (hpinInf : ∀ x ∈ key.ds.take nPc, ∃ t, rulesJ.infer cS.env p₁.nP x t)
    (happInf : ∃ t, rulesJ.infer cS.env p₁.nP (Expr.mkAppN (.const key.ind key.lvls) (key.ds.take nPc)) t) :
    ClassMajorOk semanticEqLvl T cS.env p₁ ctorsAs params key ∧
    ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
    (∀ φ : LevelParam → Nat, Level.eval φ sI = Level.eval φ p₁.resSort) := by
  obtain ⟨_, ⟨_, hidxFree⟩, ⟨hsem, _⟩⟩ :=
    auxClassEntry_three_checks_spec (cS := cS) (ctx := ctx) (np := nPc) (ni := ni)
      hcaddrNotMem hnpni_lt hformerTm obsFormerTele hext₅ hformerInstTm hformerFv
      obsMentionsBlock hrepLevel hrepBlock obsLevelEq
  exact ⟨classMajorOk_outside_of_auxClasses haux hnotMem hquot hctors hres hlen hscope hnest
    hfind hinst hsort hsem hpinInf happInf, hidxFree, hsem⟩

/-! ## Section 7: Per-Constructor `PosFieldsTrace` → `FieldsPosOk` & `CtorsPosOk` Sort Typing Closure -/

/-- **Stage 3 `FieldsPosOk` final closure**: combines
`Stage3Closure.fieldsPosOk_structUsedLater_false_of_posFieldsTrace` and
`Stage3Closure.ctorReturn_nestResHead_and_idxFree` to discharge the field-order guard,
`nestResHead cur = true`, and index-argument occurrence freedom simultaneously. -/
theorem stage3_fieldsPosOk_final
    {eqLvl : Level → Level → CheckM .anon Bool}
    {ops : CheckerOps .anon (CheckM .anon)} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {fuel : Nat} {prog : List (NestHole .anon)}
    {active : List (NestKey .anon)} {nF m : Nat} {crest cur body_raw body_nest : KExpr}
    {ks : List NestFieldKind} {nds bs : List (KExpr × BinderMeta)}
    {us : List Level} {ps idxs : List KExpr}
    {calls : List (Call F)} {rc blocks types tyV : SV} {h h' : Heap F}
    {d_circ : Nat} {Γ : Nat → KExpr} {e_raw : KExpr}
    (hgood : Core.CoreGood cS calls)
    (hnd : ctx.names.Nodup)
    (hwhLbb : ∀ d x y, ops.whnf cS.env d x = .ok y →
      x.looseBVarsBounded 0 = true → y.looseBVarsBounded 0 = true)
    (hwhFv : ∀ (fv : Nat) d x y, ops.whnf cS.env d x = .ok y →
      exprHasFVar fv x = false → exprHasFVar fv y = false)
    (hnonOrdCorr : ∀ {d_aug : Nat} {types dom nonOrd : SV} {h₀ h₁ : Heap F}
        {d_c dep : Nat} {Γ₀ : Nat → KExpr} {a_raw a_nest w : KExpr} {k : NestFieldKind},
      PosAugTrace calls rc blocks d_aug types dom nonOrd h₀ h₁ →
      Core.Tm cS.κ d_c Γ₀ h₀ 0 a_raw dom →
      PosRel ctx d_c dep a_raw a_nest →
      PosFieldOk eqLvl ops cS.env ctx fuel prog active dep 0 a_nest k w →
      k ≠ .ordinary → nonOrd ≠ .field 0)
    (hfields : FieldsPosOk eqLvl ops cS.env ctx fuel prog active (ctx.hiAt 0) nF 0 crest ks nds cur)
    (htr : PosFieldsTrace calls rc blocks types tyV h h')
    (htm : Core.Tm cS.κ d_circ Γ h 0 e_raw tyV)
    (hrel : PosRel ctx d_circ (ctx.hiAt 0) e_raw crest)
    (hlbb : crest.looseBVarsBounded 0 = true)
    (hfvB : crest.fvarB ≤ ctx.hiAt 0)
    (hstrip : crest.stripPis nF = some (bs, body_nest))
    (hrelBody : PosRelExpr ctx body_raw body_nest)
    (hm : m < ctx.names.length)
    (hpsLen : ps.length = ctx.nP)
    (hrawEq : body_raw = Expr.mkAppN (.const (ctx.names[m]'hm) us) (ps ++ idxs))
    (hidxFree : ∀ x ∈ idxs, exprMentionsAny ctx.names x = false) :
    ((List.range nF).any fun i =>
      ks.getD i .ordinary != .ordinary &&
      structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false ∧
    nestResHead cur = true ∧
    cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
  ⟨fieldsPosOk_structUsedLater_false_of_posFieldsTrace hgood hwhLbb hwhFv hnonOrdCorr
      hfields htr htm hrel hlbb hfvB,
    ctorReturn_nestResHead_and_idxFree hnd hfields hstrip hrelBody hm hpsLen hrawEq hidxFree⟩

/-- General `oracleOps T` infer + ensureSort discharge for any sound `OracleTables` `T`
(including `composeStageOracles` with `mkCtorsOracle` and `mkPosOraclePinned`): uses `OracleSound T`
directly rather than requiring `T.inf = none` / `T.srt = none`. -/
theorem oracleOps_sound_infer_ensureSort
    {T : OracleTables} {env : Env .anon} {d : Nat} {e ty : Expr .anon} {u : Level}
    (hT : OracleSound T)
    (hinf : Infer env .full d e ty)
    (hsortAny : ∀ ty', Infer env .full d e ty' →
      ∃ u', Red env d ty' (.sort u') ∧ ∀ φ : LevelParam → Nat, Level.eval φ u' = Level.eval φ u)
    (hsortUniq : ∀ ty' u₁ u₂, Red env d ty' (.sort u₁) → Red env d ty' (.sort u₂) →
      ∀ φ : LevelParam → Nat, Level.eval φ u₁ = Level.eval φ u₂) :
    ∃ ty' u',
      (oracleOps T).inferType env d e = .ok ty' ∧
      (oracleOps T).ensureSort env d ty' = .ok u' ∧
      (∀ φ : LevelParam → Nat, Level.eval φ u' = Level.eval φ u) := by
  obtain ⟨ty', hty'⟩ := oracleOps_inferType_exists (T := T) (env := env) (d := d) (e := e) ⟨ty, hinf⟩
  have hinf' : Infer env .full d e ty' := (opsJudged_oracleOps hT).infer env d e ty' hty'
  obtain ⟨u₀, hred₀, hev₀⟩ := hsortAny ty' hinf'
  obtain ⟨u', hu'⟩ := oracleOps_ensureSort_exists (T := T) (env := env) (d := d) (t := ty') ⟨u₀, hred₀⟩
  have hred' : Red env d ty' (.sort u') := (opsJudged_oracleOps hT).sort env d ty' u' hu'
  exact ⟨ty', u', hty', hu', fun φ => (hsortUniq ty' u' u₀ hred' hred₀ φ).trans (hev₀ φ)⟩

/-- **Stage 3 `CtorsPosOk` sort-typing final closure**: combines
`Stage3Closure.ctorsPosOk_checkAbsCtorSorts_discharge` with `oracleOps_sound_infer_ensureSort`
(working uniformly for `composeStageOracles` with `mkPosOraclePinned`) to discharge
`o.2.allLevelParamsDefined ctx.lps = true`, `openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq`, and
per-field `(oracleOps T).inferType` / `(oracleOps T).ensureSort` + universe bound. -/
theorem stage3_ctorsPosOk_sorts_final
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {rootFuel : Expr .anon → Nat}
    {outss : List (List (List NestFieldKind × Expr .anon))}
    (hT : OracleSound T)
    (hwhLvl : ∀ d x y, (oracleOps T).whnf env₁ d x = .ok y →
      x.allLevelParamsDefined ctx.lps = true → y.allLevelParamsDefined ctx.lps = true)
    (hparamsLvl : ∀ p ∈ ctx.params, p.allLevelParamsDefined ctx.lps = true)
    (hholesLvl : ∀ h ∈ holes, h.allLevelParamsDefined ctx.lps = true)
    (hctorsLvl : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ct.1.levelParams.length = ctx.lps.length ∧
      ct.1.type.allLevelParamsDefined ct.1.levelParams = true)
    (hctorsPos : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
        (os : List (List NestFieldKind × Expr .anon)),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
        (ctx.lps.map .param) ctx.params ctx.names holes cs os)
    (hsortUniq : ∀ d ty' u₁ u₂, Red env₁ d ty' (.sort u₁) → Red env₁ d ty' (.sort u₂) →
      ∀ φ : LevelParam → Nat, Level.eval φ u₁ = Level.eval φ u₂)
    (hfieldInf : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
        (os : List (List NestFieldKind × Expr .anon)) (i : Nat) (ct : ConstantVal .anon × Nat)
        (o : List NestFieldKind × Expr .anon) (xq : List (Expr .anon) × Expr .anon),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      cs[i]? = some ct → os[i]? = some o →
      openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq →
      ∀ j < ct.2, ∀ fv, xq.1[j]? = some fv →
        ∃ ty u,
          Infer env₁ .full (ctx.hiAt 0 + j) fv.fvarTypeD ty ∧
          (∀ ty', Infer env₁ .full (ctx.hiAt 0 + j) fv.fvarTypeD ty' →
            ∃ u', Red env₁ (ctx.hiAt 0 + j) ty' (.sort u') ∧
              ∀ φ : LevelParam → Nat, Level.eval φ u' = Level.eval φ u) ∧
          ((Level.isEquiv ctx.sort .zero == some true) = false →
            ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) :
    ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
      ctorsAs[m]? = some cs →
      ∀ (os : List (List NestFieldKind × Expr .anon)),
        outss[m]? = some os →
        ∀ (i : Nat) (ct : ConstantVal .anon × Nat), cs[i]? = some ct →
        ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
          o.2.allLevelParamsDefined ctx.lps = true ∧
          ∃ xq : List (Expr .anon) × Expr .anon,
            openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq ∧
            ∀ j < ct.2, ∃ fv ty u,
              xq.1[j]? = some fv ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
              ((Level.isEquiv ctx.sort .zero == some true) = false →
                ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort) := by
  apply ctorsPosOk_checkAbsCtorSorts_discharge hwhLvl hparamsLvl hholesLvl hctorsLvl hctorsPos
  intro m cs os i ct o xq hcs hos hct ho hop j hj fv hfv
  obtain ⟨ty, u, hinf, hsortAny, hle⟩ := hfieldInf m cs os i ct o xq hcs hos hct ho hop j hj fv hfv
  obtain ⟨ty', u', hinfOp, hsrtOp, hevEq⟩ :=
    oracleOps_sound_infer_ensureSort hT hinf hsortAny (hsortUniq (ctx.hiAt 0 + j))
  exact ⟨ty', u', hinfOp, hsrtOp, fun hne φ => hevEq φ ▸ hle hne φ⟩

/-! ## Section 8: Unified Stage 3 Assembly (`ordinaryStage3_final_discharge`) -/

/-- **Unified Stage 3 final assembly**: given `cS := noBlockProjScopedCtx ... b₀`,
`T_pos := mkPosOraclePinned whPin`, `CtorCanonAlignedAt` from Stage 2, and the narrow
Stage 3 circuit witnesses (with ONLY the single narrow `piDomsOcc` hook `hdomainsFree`),
discharges the ENTIRE Stage 3 existential of `OrdinaryFamilyStageHooksScoped`! -/
theorem ordinaryStage3_final_discharge
    {cS : ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)} {b₀ : ByteAddr}
    {m0 : Member} {dataRest : List Member}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {T_formers : OracleTables}
    {annPinC infPinC : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {srtPinC : Env .anon → Nat → Expr .anon → Option Level}
    {whPin : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {annPinR : Env .anon → Nat → Expr .anon → Option (Expr .anon)}
    {rc block paramsV blockLevelV entries members nl np : SV}
    {hAux hAux' : Heap F}
    {motiveKeys : List (ClassKey .anon)}
    (hT_formers : OracleSound T_formers)
    (hAnnPinC : ∀ env d e e', annPinC env d e = some e' → rulesJ.annot env d e e')
    (hInfPinC : ∀ env d e ty, infPinC env d e = some ty → rulesJ.infer env d e ty)
    (hSrtPinC : ∀ env d t u, srtPinC env d t = some u → rulesJ.sort env d t u)
    (hAnnPinR : ∀ env d e e', annPinR env d e = some e' → rulesJ.annot env d e e')
    (hwhSound : ∀ e₀ d e w, whPin e₀ d e = some w → Red e₀ d e w)
    (hcvCons : cvTas ≠ [])
    (hnd : p₁.memberNames.Nodup)
    (hctorsLen : ctorsAs.length = p₁.members.length)
    (haux : AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux')
    (hprojUnique : ∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
      m < p₁.memberNames.length →
      Ix.Cert.recordAt cS.E (ixAddr a) = some cm →
      Ingress.ConstantTablesValid cm →
      cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
      ixAddr a = Core.iprjAddr (ixAddr b₀) m)
    -- Recursor-slot canonical `build_rec_type_from` decomposition
    (hrecSlots :
      let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      ∃ (rc0 : RecShape .anon) (nMin : Nat) (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
        p₁.recs.head? = some rc0 ∧
        rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
        openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
        (∀ i (hi : i < motiveKeys.length), ∀ cur,
          (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
          ∃ dom rest bm, cur = .forallE dom rest bm ∧
            MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi)) ∧
        (∀ i < nMin, ∀ cur,
          (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
          ∃ dom rest bm, cur = .forallE dom rest bm ∧
            MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
        (∀ rc ∈ p₁.recs,
          ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
            openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
            concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
            c < motiveKeys.length) ∧
        p₁.k ≤ motiveKeys.length ∧
        (∀ (j : Nat) (k : ClassKey .anon), j < p₁.k → motiveKeys[j]? = some k →
          p₁.memberNames[j]? = some k.ind) ∧
        (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames))
    -- `mkPosOraclePinned` `MemberInertEnv` + `PosHeadRed` pinning
    (hin : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      MemberInertEnv env₁ (p₀.complete p₁).memberNames)
    (hpinRed : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      ∀ d e w, whPin env₁ d e = some w → PosHeadRed env₁ d e w)
    (hStore₁ : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      Ix.Kernel.Open.StoreInv env₁)
    (hThm₁ : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      Ix.Kernel.ThmLevels env₁)
    (hthmClosed : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      ∀ n cv val, env₁.find? n = some (.thmInfo cv val) → val.hasFvar = false)
    (hthmLbb : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      ∀ n cv val, env₁.find? n = some (.thmInfo cv val) → val.looseBVarsBounded 0 = true)
    (hh : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      PosHeadRedExtHooks env₁)
    (hsortUniq : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 cS.env
      ∀ d ty' u₁ u₂, Red env₁ d ty' (.sort u₁) → Red env₁ d ty' (.sort u₂) →
        ∀ φ : LevelParam → Nat, Level.eval φ u₁ = Level.eval φ u₂)
    -- Per-`blockNestCtx` narrowed hooks (leaving ONLY `hdomainsFree` for `piDomsOcc`)
    (hctxNarrow :
      let isRec := blockRawRec p₀
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      let cS₁ := liftScopedCtx cS env₁
      let T := composeStageOracles cS.env env₁ env_ctors T_formers
        (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC)
        (mkPosOraclePinned whPin) (mkRecsOracle annPinR)
      ∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
        blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
        -- Single narrow `piDomsOcc` hook (`list_any_mentions_block(ptypes, blocks) == 0`)
        (∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
          ∀ bs body, ct.1.type.stripPis ctx.nP = some (bs, body) →
            ∀ pr ∈ bs, exprMentionsAny ctx.names pr.1 = false) ∧
        -- `mkPosOraclePinned` transport hooks
        (∀ d e w, whPin env₁ d e = some w →
          e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false →
          w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false) ∧
        (∀ d_circ dep, PosTargetCerts env₁ ctx d_circ dep) ∧
        (∀ {d_circ dep : Nat} {e_raw e_nest : KExpr},
          exprMentionsAny ctx.names e_raw = false →
          PosRel ctx d_circ dep e_raw e_nest → e_nest = e_raw.renFV (posLiftRen ctx)) ∧
        (∀ {d_circ dep : Nat} {e_raw e_nest : KExpr},
          exprMentionsAny ctx.names e_raw = true →
          PosRel ctx d_circ dep e_raw e_nest →
          ctx.nP ≤ d_circ ∧ d_circ + ctx.names.length = dep ∧ PosRelExact ctx e_raw e_nest) ∧
        (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
          rulesJ.whnf env₁ d_circ e_raw w_raw →
          exprMentionsAny ctx.names e_raw = false →
          e_nest = e_raw.renFV (posLiftRen ctx) →
          whPin env₁ dep e_nest = some (w_raw.renFV (posLiftRen ctx))) ∧
        (∀ {d_circ dep : Nat} {w_raw e_nest w_nest : KExpr},
          rulesJ.whnf env₁ dep e_nest w_nest →
          PosRel ctx d_circ dep w_raw w_nest →
          whPin env₁ dep e_nest = some w_nest) ∧
        -- `classKeyCanon` let-free/scope + `ClassMajorOk`
        (∀ pr ∈ ctx.params, pr.bvarB = 0 ∧ pr.fvarB ≤ p₁.nP ∧ exprLetFree pr = true) ∧
        (∀ k ∈ motiveKeys, ∀ x ∈ k.ds, x.bvarB = 0 ∧ x.fvarB ≤ p₁.nP ∧ exprLetFree x = true) ∧
        (∀ (t : Nat) (k : ClassKey .anon) (ds' : List (Expr .anon)),
          t < p₁.k → motiveKeys[t]? = some k →
          (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
          (classKeyCanon ctx.params k).lvls = p₁.lps.map .param ∧
          ds'.take p₁.nP = ctx.params.take p₁.nP) ∧
        (∀ k ∈ motiveKeys.drop p₁.k, ∀ ds' : List (Expr .anon),
          (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
          k.ind ∉ p₁.memberNames →
          ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
            { classKeyCanon ctx.params k with ds := ds' }) ∧
        -- `UniformOccs` per-ctor trace data
        (∃ (memberAddrs : List Bytes.Address) (hStart : Heap F) (Γ : Nat → KExpr),
          nl = .field (ctx.lps.length : F) ∧
          np = .field (ctx.nP : F) ∧
          ctx.lps.length < 4294967296 ∧
          ctx.nP < 144115188075855872 ∧
          (∀ a : Bytes.Address, cS₁.κ (ixAddr a) ∈ ctx.names →
            ∃ b ∈ memberAddrs, ixAddr b = ixAddr a) ∧
          (∀ h₁, Heap.Extends hStart h₁ →
            RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members) ∧
          (∀ {pus r₁ : SV} {h₂ h₃ : Heap F},
            Observed "KernelCheck::assert_lvls_are_params"
              [pus, .field (ctx.lps.length : F), .field 0] h₂ r₁ h₃ →
            ∃ cs, ObsFn Obs.W "KernelCheck::assert_lvls_are_params"
              [pus, .field (ctx.lps.length : F), .field 0] h₂ r₁ h₃ cs ∧ Bounded cs) ∧
          (∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
            ct.1.levelParams = List.range ct.1.levelParams.length ∧
            ctx.lps.length = ct.1.levelParams.length ∧
            ct.1.type.hasFvar = false ∧
            (∃ bs body, ct.1.type.stripPis ctx.nP = some (bs, body)) ∧
            ∃ (ctyV nilV : SV) (h₀ h h' : Heap F),
              Heap.Extends hStart h ∧ Heap.Extends h₀ h ∧
              Decl.TmExact cS₁.κ 0 Γ h₀ 0 ct.1.type ctyV ∧
              LeadingForalls h₀ ctx.nP ctyV ∧
              (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) ctyV n → n < 4294967296) ∧
              RepList kexprListEnum (Decl.TmExact cS₁.κ 0 Γ · 0) h [] nilV ∧
              UniformOccsTrace members nl np (.field 0) nilV ctyV h h')) ∧
        -- Per-ctor `PosFieldsTrace` + `FieldsPosOk`
        (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
          LevelParam.nodup c.1.levelParams = true ∧
          ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
            ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
              (∀ h₀, Heap.Extends h h₀ →
                RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
              (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
                ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
                v₂ ≠ .field 0 → NoLetHeap h₂ wv) ∧
              nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
              Core.RCRep cS₁.t cS₁.lim h rc ∧
              Core.TypesRep cS₁.κ Γ h d_circ types ∧
              Core.GhostScoped Γ d_circ ∧
              Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
              PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
              crest.stripPis c.2 = some (bs, body) ∧
              ∀ fuel ks nds cur,
                FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                  c.2 0 crest ks nds cur →
                (((List.range c.2).any fun i =>
                  ks.getD i .ordinary != .ordinary &&
                  structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
                nestResHead cur = true ∧
                cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
        -- `CtorsPosOk` sort-typing inputs
        (∀ p ∈ ctx.params, p.allLevelParamsDefined ctx.lps = true) ∧
        (∀ h ∈ holes, h.allLevelParamsDefined ctx.lps = true) ∧
        (∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
          ct.1.levelParams.length = ctx.lps.length ∧
          ct.1.type.allLevelParamsDefined ct.1.levelParams = true) ∧
        (∀ (rootFuel : Expr .anon → Nat) (outss : List (List (List NestFieldKind × Expr .anon))),
          ctorsAs.length = outss.length →
          (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
            ctorsAs[m]? = some cs → outss[m]? = some os →
            CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
              (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
          ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
            (os : List (List NestFieldKind × Expr .anon)) (i : Nat) (ct : ConstantVal .anon × Nat)
            (o : List NestFieldKind × Expr .anon) (xq : List (Expr .anon) × Expr .anon),
            ctorsAs[m]? = some cs → outss[m]? = some os →
            cs[i]? = some ct → os[i]? = some o →
            openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq →
            ∀ j < ct.2, ∀ fv, xq.1[j]? = some fv →
              ∃ ty u,
                Infer env₁ .full (ctx.hiAt 0 + j) fv.fvarTypeD ty ∧
                (∀ ty', Infer env₁ .full (ctx.hiAt 0 + j) fv.fvarTypeD ty' →
                  ∃ u', Red env₁ (ctx.hiAt 0 + j) ty' (.sort u') ∧
                    ∀ φ : LevelParam → Nat, Level.eval φ u' = Level.eval φ u) ∧
                ((Level.isEquiv ctx.sort .zero == some true) = false →
                  ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
        -- Outside-seed `ContKeyOk` & `contKeyBridge`
        (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
          checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
          ∀ M ∈ Ms, M.member = none →
            let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
            ∃ cvC capsC ty sL F,
              ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
              s.1.lvls.length = cvC.levelParams.length ∧
              (cvC.type.stripPis s.1.ds.length).isSome = true ∧
              instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
              ty.piBinders.2 = .sort sL ∧
              ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
              (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
              ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
        (∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
          ctx.names.contains n = false →
          nPc ≤ args_nest.length →
          (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
          (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
          ∃ (cvC : ConstantVal .anon) (capsC : IndCaps .anon) (nIdx : Nat) (ctyE : Expr .anon)
            (ctors : List (ConstantVal .anon × Nat)) (sL : Level) (fuel₀ : Nat),
            ctx.find? n = some (.indInfo cvC capsC) ∧
            nestContainer ctx n = some (nPc, ctors) ∧
            nestCtorsResolved ctx.find? n = true ∧
            n ≠ quotName ∧
            usE.length = cvC.levelParams.length ∧
            (cvC.type.stripPis (args_nest.take nPc).length).isSome = true ∧
            (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
            instPisWith (args_nest.take nPc) (cvC.type.instantiateLevelParams cvC.levelParams usE) = some ctyE ∧
            ctyE.piBinders.1.length = nIdx ∧
            ctyE.piBinders.2 = .sort sL ∧
            ctyE.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
            (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
            args_nest.length = nPc + nIdx ∧
            ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE) ∧
        (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
        (∀ x ∈ holes, x.occDeep p.memberNames = false)) :
    let isRec := blockRawRec p₀
    let p := p₀.complete p₁
    let env₁ := consBlockInds p₁ isRec cvTas 0 cS.env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    let cS₁ := liftScopedCtx cS env₁
    let T := composeStageOracles cS.env env₁ env_ctors T_formers
      (mkCtorsOracle (m0 :: dataRest) annPinC infPinC srtPinC)
      (mkPosOraclePinned whPin) (mkRecsOracle annPinR)
    ∃ (rc' block' paramsV' blockLevelV' entries' members' nl' np' : SV)
      (hAux0 hAux1 : Heap F)
      (rc0 : RecShape .anon) (motiveKeys' : List (ClassKey .anon)) (nMin : Nat)
      (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
      AuxClassesTrace rc' block' paramsV' blockLevelV' entries' hAux0 hAux1 ∧
      p₁.recs.head? = some rc0 ∧
      rc0.rP - p₁.nP = motiveKeys'.length + nMin ∧
      openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
      (∀ i (hi : i < motiveKeys'.length), ∀ cur,
        (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys'[i]'hi)) ∧
      (∀ i < nMin, ∀ cur,
        (∃ fvs, openPisAtFvars (motiveKeys'.length + i) bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MinorSlotAt p₁.nP (List.range motiveKeys'.length) (p₁.nP + motiveKeys'.length + i) dom) ∧
      (∀ rc ∈ p₁.recs,
        ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
          openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
          concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
          c < motiveKeys'.length) ∧
      p₁.k ≤ motiveKeys'.length ∧
      (∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys'[t]? = some k →
        p₁.memberNames[t]? = some k.ind) ∧
      (∀ k ∈ motiveKeys'.drop p₁.k, k.ind ∉ p₁.memberNames) ∧
      (∀ d e w, (oracleOps T).whnf env₁ d e = .ok w →
        e.occDeep p.memberNames = false → w.occDeep p.memberNames = false) ∧
      (∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
        m < p₁.memberNames.length →
        Ix.Cert.recordAt cS.E (ixAddr a) = some cm →
        Ingress.ConstantTablesValid cm →
        cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
        ixAddr a = Core.iprjAddr (ixAddr b₀) m) ∧
      (∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
        blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes) →
        PosAugSharedHyps semanticEqLvl T cS₁ ctx ∧
        (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
          rulesJ.whnf env₁ d_circ e_raw w_raw →
          exprMentionsAny ctx.names e_raw = false →
          PosRel ctx d_circ dep e_raw e_nest →
          ∃ w_nest, (oracleOps T).whnf env₁ dep e_nest = .ok w_nest ∧
            PosRel ctx d_circ dep w_raw w_nest) ∧
        (∀ k ∈ motiveKeys',
          ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
        (∀ k ∈ motiveKeys', ∀ x ∈ (classKeyCanon ctx.params k).ds,
          ∃ x', rulesJ.annot env₁ p₁.nP x x') ∧
        (∀ k ∈ motiveKeys', ∀ ds' : List (Expr .anon),
          (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate env₁ p₁.nP) = .ok ds' →
          ClassMajorOk semanticEqLvl T env₁ p₁ ctorsAs ctx.params
            { classKeyCanon ctx.params k with ds := ds' }) ∧
        (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
          ∃ e args h h', UniformOccsTrace members' nl' np' (.field 0) args e h h' ∧
            c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
            (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
            (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
        (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
          LevelParam.nodup c.1.levelParams = true ∧
          ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
            ∃ _ : PosFieldsTrace calls rc' blocks types tyV h h',
              (∀ h₀, Heap.Extends h h₀ →
                RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b₀] blocks) ∧
              (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
                ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
                v₂ ≠ .field 0 →
                NoLetHeap h₂ wv) ∧
              nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
                (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
              Core.RCRep cS₁.t cS₁.lim h rc' ∧
              Core.TypesRep cS₁.κ Γ h d_circ types ∧
              Core.GhostScoped Γ d_circ ∧
              Core.Tm cS₁.κ d_circ Γ h 0 ty_raw tyV ∧
              PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
              crest.stripPis c.2 = some (bs, body) ∧
              ∀ fuel ks nds cur,
                FieldsPosOk semanticEqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0)
                  c.2 0 crest ks nds cur →
                (((List.range c.2).any fun i =>
                  ks.getD i .ordinary != .ordinary &&
                  structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
                nestResHead cur = true ∧
                cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
        (∀ (rootFuel : Expr .anon → Nat)
            (outss : List (List (List NestFieldKind × Expr .anon))),
          ctorsAs.length = outss.length →
          (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
            ctorsAs[m]? = some cs → outss[m]? = some os →
            CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
              (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
          ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
            ctorsAs[m]? = some cs →
            ∀ (os : List (List NestFieldKind × Expr .anon)),
              outss[m]? = some os →
              ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
              ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
                o.2.allLevelParamsDefined ctx.lps = true ∧
                ∃ xq : List (Expr .anon) × Expr .anon,
                  openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
                  ∀ j < c.2, ∃ fv ty u,
                    xq.1[j]? = some fv ∧
                    (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                    (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                    ((Level.isEquiv ctx.sort .zero == some true) = false →
                      ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
        (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
          checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p₁ ctx.params ctorsAs = .ok (rd, Ms) →
          ∀ M ∈ Ms, M.member = none →
            let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
            ∃ cvC capsC ty sL F,
              ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
              s.1.lvls.length = cvC.levelParams.length ∧
              (cvC.type.stripPis s.1.ds.length).isSome = true ∧
              instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
              ty.piBinders.2 = .sort sL ∧
              ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
              (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
              ContKeyOk semanticEqLvl (oracleOps T) env₁ ctx F
                [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
        (∀ x ∈ ctx.params, x.occDeep p.memberNames = false) ∧
        (∀ x ∈ holes, x.occDeep p.memberNames = false)) := by
  intro isRec p env₁ env_ctors cS₁ T
  have hne01 : cS.env ≠ env₁ := by
    cases cvTas with
    | nil => exact absurd rfl hcvCons
    | cons cv0 rest => exact env_ne_consBlockInds_cons
  have hT : OracleSound T :=
    oracleSound_composeStageOracles hT_formers
      (oracleSound_mkCtorsOracle hAnnPinC hInfPinC hSrtPinC)
      (oracleSound_mkPosOraclePinned hwhSound)
      (oracleSound_mkRecsOracle hAnnPinR)
  obtain ⟨rc0, nMin, pvs, bodyRec, hhead, hrpSub, hopP, hmot, hmin, hrecConcl, hkLe, hpref, hsuff⟩ :=
    hrecSlots
  have hwhOcc : ∀ d e w, (oracleOps T).whnf env₁ d e = .ok w →
      e.occDeep p.memberNames = false → w.occDeep p.memberNames = false := by
    intro d e w hw he
    rw [composeStageOracles_mkPosOraclePinned_whnf_eq hne01] at hw
    have hw' : (oracleOps (mkPosOraclePinned whPin)).whnf env₁ d e = .ok w := by
      rw [mkPosOraclePinned_whnf_eq]; exact hw
    exact mkPosOraclePinned_occDeep_false hin (fun d e w h => .base (hpinRed d e w h)) d e w hw' he
  refine ⟨rc, block, paramsV, blockLevelV, entries, members, nl, np, hAux, hAux',
    rc0, motiveKeys, nMin, pvs, bodyRec, haux, hhead, hrpSub, hopP, hmot, hmin, hrecConcl,
    hkLe, hpref, hsuff, hwhOcc, hprojUnique, ?_⟩
  intro ctx holes hCtx
  obtain ⟨hdomainsFree, hpinFreeNest, hcerts, hrelFreeEq, hrelMentExact, hpinFree, hpinMent,
    hparamsCk, hkeysCk, hmemKey, hauxKey,
    ⟨memberAddrs, hStart, Γu, hnlEq, hnpEq, hnlLt, hnPLt, hcover, hmemRep, hlvlsBnd, hperUnif⟩,
    hperPos, hparamsLvl, hholesLvl, hctorsLvl, hfieldInf, houtside, hcontLookup,
    hparamsOcc, hholesOcc⟩ := hctxNarrow ctx holes hCtx
  have hctxNames : ctx.names = p.memberNames := (blockNestCtx_fields hCtx).1
  have hinCtx : MemberInertEnv cS₁.env ctx.names := by
    change MemberInertEnv env₁ ctx.names
    rw [hctxNames]; exact hin
  obtain ⟨_, _, _, _, hwhLvl, _, _, htransFree, hshared⟩ :=
    stage3_posOraclePinned_final (cS₁ := cS₁) (env := cS.env) (env_ctors := env_ctors) (ctx := ctx)
      (ms := m0 :: dataRest) (annPinC := annPinC) (infPinC := infPinC) (srtPinC := srtPinC)
      (T_formers := T_formers) (T_recs := mkRecsOracle annPinR) (whPin := whPin)
      hne01 hwhSound hinCtx (storeClosed_of_storeInv hStore₁)
      (storeLevelsDefined_of_storeInv_thmLevels hStore₁ hThm₁)
      (storeBVarsClosed_of_storeInv hStore₁ hthmLbb)
      hthmClosed hpinRed hpinFreeNest hh hcerts hrelFreeEq hrelMentExact hpinFree hpinMent
      (contKeyBridge_of_auxSeeds hcontLookup)
  obtain ⟨hckB, hckAnn, hmajorOk⟩ :=
    stage3_classKeyCanon_and_majorOk_final hnd hctorsLen hpref hsuff hparamsCk hkeysCk hmemKey hauxKey
  have hunif := stage3_uniformOccs_final (cS := cS₁) (ctx := ctx) (Γ := Γu)
    hnlEq hnpEq hnlLt hnPLt hcover hmemRep hlvlsBnd hperUnif hdomainsFree
  refine ⟨hshared, htransFree, hckB, hckAnn, hmajorOk, hunif, hperPos, ?_, houtside, hparamsOcc, hholesOcc⟩
  intro rootFuel outss hlenOut hctorsPos
  exact stage3_ctorsPosOk_sorts_final hT hwhLvl hparamsLvl hholesLvl hctorsLvl hctorsPos hsortUniq
    (hfieldInf rootFuel outss hlenOut hctorsPos)

/-! ## Section 9: Kernel Axiom Guards -/

#guard_kernel_axioms IxVM_A.Ordinary.noBlockProjScopedCtx_stage12_closed
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ctorCanonAligned_from_stage2_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storeClosed_of_storeInv
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storeLevelsDefined_of_storeInv_thmLevels
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storeBVarsClosed_of_storeInv
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.assert_lvls_are_params_bounded_of_observedIn
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.heapDescent_lt_u32_of_acyclic
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.heapDescent_lt_u32_of_romBound
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.heapDescent_sum_lt_goldilocks_of_bounded
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.depth_lt_u32_of_less_than_fields
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_uniformOccs_final
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_recSlots_final
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_aligned_originals_prefix
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.composeStageOracles_mkPosOraclePinned_whnf_eq
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkPosOraclePinned_allLevelParamsDefined
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkPosOraclePinned_looseBVarsBounded_zero
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkPosOraclePinned_exprHasFVar_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_posOraclePinned_final
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_posAug_ext_and_whnfValue_final
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_classKeyCanon_and_majorOk_final
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_auxClassEntry_majorOk_final
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_contKey_and_outsideSeeds_final
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_fieldsPosOk_final
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_sound_infer_ensureSort
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_ctorsPosOk_sorts_final
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage3_final_discharge
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
