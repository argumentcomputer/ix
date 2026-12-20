import IxVM_A_Refinement.Ordinary.FamilyGraph
import IxVM_A_Refinement.Ordinary.OrdinaryBinding
import IxVM_A_Refinement.Ordinary.OrdinaryFamilyStep
import IxVM_A_Refinement.Ordinary.OrdinaryTwinStep
import IxVM_A_Refinement.Ordinary.UniformEtaExtra
import IxVM_A_Refinement.Ordinary.UniformStoreAr
import IxVM_A_Refinement.Decl.UniformNative
import IxVM_A_Refinement.Decl.UniformPrefixInv
import IxVM_A_Refinement.Binding.StoreLevelsDef
import IxVM_A_Refinement.Binding.FamilyRecon
import IxVM_A_Refinement.StatementRel.LoadedReadsCanonRec
import IxVM_A_Refinement.RoleOps.Schedule
import Ix.IxVM_A.Consistency.CircuitToSource
import Ix.Cert.RecordTransfer

/-! # Model-free, channel-7-free `IxVM.Consistency.CircuitComposed` composition skeleton

Assembles the complete two-run consistency statement `IxVM.Consistency.CircuitComposed.{u}`
over the uniform model-free invariant `IxVM.Refinement.Decl.Uniform.Inv` (from
`Decl.UniformFold` and `Decl.UniformTwin`), replacing the legacy channel-7
`FamilyAlias` / `runPayload` / `HasModel` / `twinModels` / `AdviceCheckIn` composition in
`IxVM_A_Refinement/Endpoint/ComposedResidual.lean`.

Structure:
1. **Model-free uniform environment invariant (`UniformEnvInv`) & `OrdinaryFacts`**:
   replaces `Decl.PrefixInv` / `FullDeclInv` with `Decl.Uniform.Inv V env` + `Clean env`,
   giving `claimedEnv env = env`, `∀ k, ¬ HasModel env k`, and
   `Nonempty (Ix.Kernel.Model W (claimedEnv env))` directly.
2. **Step-preservation bridges to `OrdinaryFamilyStep` & `OrdinaryTwinStep`**:
   connects plain `DeclRunJ rulesJ` (`Uniform.Inv.step`), first-time modeled blocks
   (`OrdinaryFamilyStep.ordinaryFamilyStep` / `Uniform.Inv.install`), and twin recursor blocks
   (`OrdinaryTwinStep.uniformInv_of_scopedTwinRecSlots` / `Uniform.Inv.installTwin`) directly
   to `Uniform.Inv V env₂`, `Clean env₂`, `claimedEnv env₂ = env₂`, and `¬ HasModel env₂ k`.
3. **Self-contained rank-ordered unit fold (`OrdinaryUnitFold`)**:
   proves the rank-ordered fold lemma (zero external `TypingFold` / `FamilyGraph` imports).
4. **Model-free typing-half fold over `OrdinaryTop` + `Typing.TopGraph`**:
   defines `OrdinaryFamGraph` (zero `adv`, zero `Inner`, zero `AdviceCheckIn`, zero
   `FamilyRecsModeled`), folds over `OrdinaryUnitFold` with `UniformUnitStep`,
   `UniformFamilyStep`, and `UniformTwinStep`, and proves `TypingSpecOn.{u} OrdinaryFacts.{u}`
   using `FamilyGraph.ordinaryExport_source` unconditionally.
5. **Model-free binding-half fold over groups `0..79`**:
   threads `OrdinaryBnd` (over `UniformEnvInv`) from the 6 basis groups (`0..5`) through
   groups `6..79` using `OrdinaryBinding.OrdinaryGroupClosure` (zero `runPayload`, zero
   `AdviceListedIn`, zero `DirectContOwn`), and proves `BindingSpecOn.{u} OrdinaryFacts.{u}`.
6. **Two-run composition (`ordinary_composed_skeleton` & `ordinary_circuitComposed`)**:
   joins the binding and typing halves through `IxVM.Consistency.binding_discharge` and
   `IxVM.Consistency.circuitToSource` to prove `IxVM.Consistency.CircuitComposed.{u}` from
   explicit, narrow step-obligation interfaces.
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel ScopedCtx)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

/-! ## Section 1: Model-free uniform environment invariant & `OrdinaryFacts` -/

/-- Every member and constructor address of block `B` (`ms`) is stored in `env`. -/
def BlockStored (t : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon)
    (B : _root_.Address) (ms : Array Ixon.MutConst) : Prop :=
  ∀ i m, ms[i]? = some m →
    (env.find? (keyOf t (memberAddr B i m))).isSome = true ∧
    ∀ ind j, m = .indc ind → j < ind.ctors.size →
      (env.find? (keyOf t (ctorAddr B i j))).isSome = true

/-- Two stores agree wherever both hold a record or a blob. -/
def StoresAgree (R E : Ixon.Env) : Prop :=
  (∀ x c c', recordOf E x = some c → recordOf R x = some c' → c = c') ∧
  (∀ x b b', E.blobs.get? x = some b → R.blobs.get? x = some b' → b = b')

/-- `env` stores a constant at the key of address `x`. -/
def StoredAt (t : RoleTable) (env : Env .anon) (x : _root_.Address) : Prop :=
  ∃ ci ∈ env.consts, ci.name = keyOf t x

/-- Canonical loaded form of one stored recursor member of a family record `crb` (`rs`),
matching `LoadedReads.canonAnn` / `LoadedReads.canonRules` with `rc.k = false`. -/
structure OrdinaryMemberLoaded (crb : Ixon.Constant) (rs : Array Ixon.MutConst)
    (p : Ixon.RecursorProj) (rc : Ixon.Recursor) (ps : List LevelParam) (ty₀ : KExpr)
    (rules₀ : List (RecRule .anon)) (cv' : ConstantVal .anon)
    (rules' : List (RecRule .anon)) : Prop where
  lvls : ps.length = rc.lvls.toNat
  tyBounded : ty₀.looseBVarsBounded 0 = true
  tyLevels : ty₀.allLevelParamsDefined ps = true
  rulesScoped : ∀ rl ∈ rules₀,
    rl.rhs.looseBVarsBounded 0 = true ∧ rl.rhs.allLevelParamsDefined ps = true
  notK : rc.k = false
  ty : LoadedReads.canonAnn crb ps
      ((Ingress.mutsRootOffset rs.toList p.idx.toNat : Nat) : F) rc.typ ty₀ = some cv'.type
  rules : ∃ rls : List (RecRule .anon),
    LoadedReads.canonRules crb ps rc.k rc.params.toNat
      (((Ingress.mutsRootOffset rs.toList p.idx.toNat : Nat) : F) + 1) rc.rules.toList rules₀ =
        some rls ∧
    List.Forall₂ (fun rl rl' : RecRule .anon => rl'.nfields = rl.nfields ∧ rl'.rhs = rl.rhs)
      rls rules' ∧
    (∀ rl rl', rls = [rl] → rules' = [rl'] → rl.k = true →
      rl'.k = true ∧ rl'.ctorParams = rl.ctorParams)

/-- Model-free counterpart of `Binding.StoredFamilyRecs`: each recursor member of a stored
family record `(rb, crb)` for `(B, cb)` is stored in `env` with its reading, canonical loaded
form, absence of self-references to recursor keys of `rb`, and header-count / elimination-offset
agreement. Zero `.model` companions. -/
structure StoredOrdinaryFamilyRecs (t : RoleTable) (R : Ixon.Env) (env : Env .anon)
    (B : _root_.Address) (cb : Ixon.Constant) (rb : _root_.Address) (crb : Ixon.Constant) :
    Prop where
  member : ∀ (ms rs : Array Ixon.MutConst) (k : Nat) (rc : Ixon.Recursor),
    cb.info = .muts ms → crb.info = .muts rs → rs[k]? = some (.recr rc) →
    ∃ (cv : ConstantVal .anon) (mI rP : Nat) (rules₀ : List (RecRule .anon))
      (cv' : ConstantVal .anon) (rules' : List (RecRule .anon)),
      k < UInt64.size ∧
      RecReads t (recordOf R) (fun x => R.blobs.get? x) crb (blockSelf t rb rs)
        (keyOf t (memberAddr rb k (.recr rc))) rc (.recInfo cv mI rP rules₀) ∧
      env.find? (keyOf t (memberAddr rb k (.recr rc))) = some (.recInfo cv' mI rP rules') ∧
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      StoredAs (.recInfo cv' mI rP rules') (.recInfo cv mI rP rules₀) ∧
      OrdinaryMemberLoaded crb rs ⟨k.toUInt64, rb⟩ rc cv.levelParams cv.type rules₀ cv' rules' ∧
      (∀ (j : Nat) (rc_j : Ixon.Recursor), rs[j]? = some (.recr rc_j) →
        cv'.type.mentionsConst (keyOf t (memberAddr rb j (.recr rc_j))) = false) ∧
      (∀ (ind₀ : Ixon.Inductive), ms[0]? = some (.indc ind₀) →
        rc.params.toNat = ind₀.params.toNat) ∧
      rc.motives.toNat = rs.size ∧
      (∃ (Bm : _root_.Address) (im : Nat) (cbm : Ixon.Constant) (msm : Array Ixon.MutConst)
        (indm : Ixon.Inductive) (D : KExpr) (lvls : List KLevel),
        im < UInt64.size ∧
        recordOf R (memberAddr Bm im (.indc indm)) = some (memberProjection Bm im (.indc indm)) ∧
        recordOf R Bm = some cbm ∧ cbm.info = .muts msm ∧ msm[im]? = some (.indc indm) ∧
        Core.piDomAt mI cv'.type = some D ∧
        D.getAppFn = .const (keyOf t (memberAddr Bm im (.indc indm))) lvls ∧
        rc.indices.toNat = indm.indices.toNat) ∧
      (∃ bs concl, (Core.posOf cv'.levelParams cv'.type).stripPis (mI + 1) = some (bs, concl) ∧
        ∀ d b m, concl ≠ .forallE d b m)
  lvls : ∀ (ms rs : Array Ixon.MutConst),
    cb.info = .muts ms → crb.info = .muts rs →
    ∃ off : Nat, Binding.FamilyFlat.BlockElim t R B off ∧
      ∀ (ind₀ : Ixon.Inductive) (k : Nat) (rc : Ixon.Recursor),
        ms[0]? = some (.indc ind₀) → rs[k]? = some (.recr rc) →
        rc.lvls.toNat = ind₀.lvls.toNat + off

/-- Model-free counterpart of `Binding.StoredFamilies` + `StoredFamiliesRForm RFormS`:
one selected family record per stored modeled block of `R`, with `FamilyOfBlock`, `RecordFlat`,
`BlockDerivedFlat`, `RFormS`, `StoredOrdinaryFamilyRecs`, and `ConstAddrOf rb crb x → StoredAt t env x`,
with zero `.model` companions. -/
structure StoredOrdinaryFamilies (t : RoleTable) (R : Ixon.Env) (env : Env .anon)
    (famOf : _root_.Address → Option _root_.Address) : Prop where
  selected : ∀ B cb, recordOf R B = some cb → Route.blockRoute R B = some true →
    (∀ x, ConstAddrOf B cb x → StoredAt t env x) → ∃ rb, famOf B = some rb
  family : ∀ B rb, famOf B = some rb →
    ∃ cb ms crb rs flat, Binding.FamilyOf.FamilyOfBlock R B cb ms rb crb rs flat
  blockStored : ∀ B rb cb, famOf B = some rb → recordOf R B = some cb →
    ∀ x, ConstAddrOf B cb x → StoredAt t env x
  recStored : ∀ B rb crb, famOf B = some rb → recordOf R rb = some crb →
    ∀ x, ConstAddrOf rb crb x → StoredAt t env x
  flat : ∀ B rb, famOf B = some rb →
    ∃ (cb crb : Ixon.Constant) (ms rs : Array Ixon.MutConst)
      (es : List Binding.FamilyFlat.FlatEntry) (off : Nat),
      Binding.FamilyOf.FamilyOfBlock R B cb ms rb crb rs (es.map Binding.FamilyFlat.FlatEntry.addr) ∧
      Binding.FamilyFlat.RecordFlat t R rb crb rs es ∧
      Binding.FamilyFlat.BlockDerivedFlat t R B off es
  form : ∀ B rb, famOf B = some rb → Binding.FamilyRecon.RFormS t R B rb
  recs : ∀ B rb cb crb, famOf B = some rb → recordOf R B = some cb → recordOf R rb = some crb →
    StoredOrdinaryFamilyRecs t R env B cb rb crb

/-- Model-free prefix invariant attachment (`Decl.UniformPrefixInv`) over every record store
for `R` and every limit within `G`. -/
def UniformPrefixFacts (t : Ix.Kernel.RoleTable) (G : Nat → Prop) (R : Ixon.Env)
    (env : Ix.Kernel.Env .anon) : Prop :=
  ∀ E, RecordsFor R E → ∀ lim, LimWithin G t lim → Decl.UniformPrefixInv.{u} E t lim env

/-- Level-parameter well-scopedness for records in `S`, matching the expressions checked by
`validate_expr_well_scoped` in `KernelCheck` / `KernelModeled::check_generated_recs` (`defnVal`,
`dPrjVal`, `indTy`, `ctorTy`, and `recr` type). -/
structure OrdinaryLevelsOk (t : Ix.Kernel.RoleTable) (E : Ixon.Env)
    (S : _root_.Address → Prop) : Prop where
  defnVal : ∀ a c d, S a → recordOf E a = some c → c.info = .defn d → d.kind = .defn →
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E.blobs.get? x) c id (soloSelf t a)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true
  dPrjVal : ∀ a c p cb ms d, S a → recordOf E a = some c → c.info = .dPrj p →
    recordOf E p.block = some cb → cb.info = .muts ms → ms[p.idx.toNat]? = some (.defn d) →
    d.kind = .defn →
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E.blobs.get? x) cb id
        (blockSelf t p.block ms)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true
  indTy : ∀ a c p cb ms ind, S a → recordOf E a = some c → c.info = .iPrj p →
    recordOf E p.block = some cb → cb.info = .muts ms → ms[p.idx.toNat]? = some (.indc ind) →
    ind.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E.blobs.get? x) cb id
        (blockSelf t p.block ms)).read ind.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true
  ctorTy : ∀ (b : _root_.Address) (cb : Ixon.Constant) (ms : Array Ixon.MutConst)
      (i : Nat) (ind : Ixon.Inductive) (j : Nat) (ct : Ixon.Constructor),
    S b → recordOf E b = some cb → cb.info = .muts ms →
    ms[i]? = some (.indc ind) → ind.ctors[j]? = some ct →
    ct.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E.blobs.get? x) cb id
        (blockSelf t b ms)).read ct.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true
  recr : ∀ (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst)
      (k : Nat) (r : Ixon.Recursor),
    S rb → recordOf E rb = some crb → crb.info = .muts rs →
    rs[k]? = some (.recr r) →
    r.lvls.toNat < 4294967296 ∧
    (∀ E_rd, (exprReader t (fun x => E.blobs.get? x) crb id
        (blockSelf t rb rs)).read r.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range r.lvls.toNat) = true)

/-- Blob-independent level-parameter well-scopedness and inductive parameter coherence on `R`. -/
def OrdinaryLevelsParams (t : Ix.Kernel.RoleTable) (R : Ixon.Env) : Prop :=
  ∀ E : Ixon.Env, (∀ y c, recordOf R y = some c → recordOf E y = some c) →
    OrdinaryLevelsOk t E (Binding.FamilyFlat.Held R) ∧
    Binding.FamilyRecon.StoreIndParamsOk E (Binding.FamilyFlat.Held R)

theorem OrdinaryLevelsParams.of_storeLevelsParams {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    (h : Binding.StoreLevelsParams t R) : OrdinaryLevelsParams t R := by
  intro E hRE
  obtain ⟨hlv, hpar⟩ := h E hRE
  exact ⟨⟨hlv.defnVal, hlv.dPrjVal, hlv.indTy, hlv.ctorTy, fun rb crb rs k r hrb hcrb hrs hk =>
    let h' := hlv.recr rb crb rs k r hrb hcrb hrs hk
    ⟨h'.1, h'.2.1⟩⟩, hpar⟩

theorem OrdinaryLevelsParams.of_storeCongr {t : Ix.Kernel.RoleTable} {R R' : Ixon.Env}
    (hc : ∀ a, R.consts.get? a = R'.consts.get? a) (h : OrdinaryLevelsParams t R) :
    OrdinaryLevelsParams t R' := by
  intro E hRE
  have hrec : recordOf R = recordOf R' := by
    funext a
    simp only [recordOf, hc]
  have hheld : Binding.FamilyFlat.Held R' = Binding.FamilyFlat.Held R := by
    funext a
    simp only [Binding.FamilyFlat.Held, hrec]
  rw [hheld]
  exact h E (fun y c hy => hRE y c (hrec ▸ hy))

/-- Model-free internal witness facts joining `BindingSpecOn` and `TypingSpecOn` through
`IxVM.Consistency.binding_discharge`: carries `UniformEnvInv` (over `Decl.Uniform.Inv`),
block wholeness, admitted-operation group discipline, blob-independent store levels/params,
and model-free stored ordinary families (`StoredOrdinaryFamilies`), with zero `HasModel` or
`.model` companions. -/
structure OrdinaryFacts (t : Ix.Kernel.RoleTable) (G : Nat → Prop) (R : Ixon.Env)
    (env : Ix.Kernel.Env .anon) : Prop where
  envInv : UniformEnvInv.{u} t env
  whole : ∀ (E : Ixon.Env), StoresAgree R E →
    ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
      (env.find? (keyOf t a)).isSome = true → recordOf E a = some c →
      Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
      BlockStored t env B ms
  opsAdmitted : ∀ r ∈ RoleOps.opRoles, (env.find? (.role r)).isSome = true →
    G (Ix.SpecDigest.groupOf r)
  levelsParams : OrdinaryLevelsParams t R
  storedFams : ∃ famOf : _root_.Address → Option _root_.Address,
    StoredOrdinaryFamilies t R env famOf
  allStored : ∀ a c, recordOf R a = some c → (∀ ms, c.info ≠ .muts ms) → StoredAt t env a

/-! ## Section 2: `Uniform.Inv` preservation bridges for plain, family, and twin steps -/

/-- Plain declaration step: preserves `Uniform.Inv`, `claimedEnv env₂ = env₂`, and `¬ HasModel`. -/
theorem uniformInv_preserve_of_plainStep {V : Type u} [Ix.Kernel.SetTheory V]
    {env env₂ : Env .anon} {d : Declaration .anon}
    (inv : Decl.Uniform.Inv V env)
    (names : Decl.DeclNonAux d)
    (run : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) :
    Decl.Uniform.Inv V env₂ ∧ claimedEnv env₂ = env₂ ∧ (∀ k, ¬ HasModel env₂ k) ∧
      Nonempty (Ix.Kernel.Model V (claimedEnv env₂)) := by
  have inv' := inv.step names run
  refine ⟨inv', inv'.clean.claimed, inv'.clean.noModel, ?_⟩
  rw [inv'.clean.claimed]
  exact IxVM.Consistency.model_of_envModelOk inv'.strong.1

/-- First-time modeled-block step via `OrdinaryFamilyStep.ordinaryFamilyStep`: yields
`BlockRouteJ rulesJ`, preserves `Uniform.Inv`, keeps `claimedEnv env₂ = env₂`, and leaves
every key free of `.model` companions. -/
theorem uniformInv_preserve_of_ordinaryFamilyStep {V : Type u} [Ix.Kernel.SetTheory V]
    {cS : ScopedCtx} [cS.TableKeyed]
    {calls : List (Call F)}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Declared.Member} {dataRest : List Declared.Member} {es : List Declared.Eliminator}
    {delta : Nat}
    {T_ctors T_pos T_recs : OracleTables}
    (inv : Decl.Uniform.Inv V cS.env)
    (hThm₀ : Ix.Kernel.ThmLevels cS.env)
    (hAr₀ : Ix.Kernel.Model.StoreArR cS.env)
    (res : OrdinaryStepResidual cS calls b₀ bRec ptrBlk m0 dataRest es delta T_ctors T_pos T_recs) :
    ∃ (p₀ : BlockParts .anon) (env₂ : Env .anon),
      blockParts? m0.raw.params (Declared.block (m0 :: dataRest) es) = some p₀ ∧
      BlockRouteJ rulesJ cS.env (Declared.block (m0 :: dataRest) es) p₀.nP env₂ ∧
      Decl.Uniform.Inv V env₂ ∧
      claimedEnv env₂ = env₂ ∧
      (∀ k, ¬ HasModel env₂ k) ∧
      Nonempty (Ix.Kernel.Model V (claimedEnv env₂)) := by
  obtain ⟨p₀, env₂, hparts, hroute, inv', hclaimed, hnoModel⟩ := ordinaryFamilyStep inv hThm₀ hAr₀ res
  refine ⟨p₀, env₂, hparts, hroute, inv', hclaimed, hnoModel, ?_⟩
  rw [hclaimed]
  exact IxVM.Consistency.model_of_envModelOk inv'.strong.1

/-- Twin recursor block step via `OrdinaryTwinStep.uniformInv_of_twinRun`: preserves
`Uniform.Inv`, keeps `claimedEnv env₂ = env₂`, and leaves every key free of `.model`
companions. -/
theorem uniformInv_preserve_of_ordinaryTwinStep {V : Type u} [Ix.Kernel.SetTheory V]
    {env env₂ : Env .anon} {block : List (ConstantInfo .anon)}
    (inv : Decl.Uniform.Inv V env)
    (names : ∀ ci ∈ block, Decl.NonAuxKey ci.name)
    (step : DeclRecTwinRunJ rulesJ env block env₂) :
    DeclRecTwinRunJ rulesJ env block env₂ ∧
    Decl.Uniform.Inv V env₂ ∧
    claimedEnv env₂ = env₂ ∧
    (∀ k, ¬ HasModel env₂ k) ∧
    Nonempty (Ix.Kernel.Model V (claimedEnv env₂)) :=
  uniformInv_of_twinRun inv names step

/-! ## Section 3: Self-contained rank-ordered unit fold and store helpers -/

/-- Generic rank-ordered fold over units. -/
structure OrdinaryUnitFold (σ : Type _) (α : Type _) (κ : Type _) where
  Inv : σ → Prop
  Ext : σ → σ → Prop
  Stored : σ → κ → Prop
  Post : α → σ → Prop
  owns : α → κ → Prop
  needs : α → κ → Prop
  rank : α → Nat
  ext_refl : ∀ s, Ext s s
  ext_trans : ∀ {s₁ s₂ s₃ : σ}, Ext s₁ s₂ → Ext s₂ s₃ → Ext s₁ s₃
  stored_mono : ∀ {s s' : σ} (x : κ), Ext s s' → Stored s x → Stored s' x
  post_mono : ∀ {s s' : σ} (a : α), Ext s s' → Post a s → Post a s'

namespace OrdinaryUnitFold

variable {σ α κ : Type _}

private theorem exists_rank_bound (rank : α → Nat) (us : List α) : ∃ N, ∀ a ∈ us, rank a < N := by
  induction us with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons b us ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + rank b + 1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := hN a h; omega

def Running (F : OrdinaryUnitFold σ α κ) (s₀ : σ) (us : List α) (s : σ) (D : α → Prop) : Prop :=
  F.Inv s ∧ F.Ext s₀ s ∧
    (∀ a, D a → a ∈ us ∧ (∀ x, F.owns a x → F.Stored s x) ∧ F.Post a s) ∧
    ∀ x, F.Stored s x → F.Stored s₀ x ∨ ∃ a, D a ∧ F.owns a x

def Steps (F : OrdinaryUnitFold σ α κ) (s₀ : σ) (us : List α) : Prop :=
  ∀ s, ∀ a ∈ us, F.Inv s → F.Ext s₀ s →
    (∀ x, F.needs a x → F.Stored s x ∨ F.owns a x) →
    (∀ x, F.owns a x → ¬ F.Stored s x) →
    ∃ s', F.Inv s' ∧ F.Ext s s' ∧ (∀ x, F.owns a x → F.Stored s' x) ∧ F.Post a s' ∧
      ∀ x, F.Stored s' x → F.Stored s x ∨ F.owns a x

def OwnsApart (F : OrdinaryUnitFold σ α κ) (us : List α) : Prop :=
  ∀ a ∈ us, ∀ b ∈ us, ∀ x, F.owns a x → F.owns b x → a = b

def FreshAt (F : OrdinaryUnitFold σ α κ) (s₀ : σ) (us : List α) : Prop :=
  ∀ a ∈ us, ∀ x, F.owns a x → ¬ F.Stored s₀ x

def NeedsEarlier (F : OrdinaryUnitFold σ α κ) (s₀ : σ) (us : List α) : Prop :=
  ∀ a ∈ us, ∀ x, F.needs a x →
    F.Stored s₀ x ∨ F.owns a x ∨ ∃ b ∈ us, F.owns b x ∧ F.rank b < F.rank a

private theorem run_rank (F : OrdinaryUnitFold σ α κ) {s₀ : σ} {us : List α}
    (hown : F.OwnsApart us) (hfresh : F.FreshAt s₀ us) (hneeds : F.NeedsEarlier s₀ us)
    (hstep : F.Steps s₀ us) (n : Nat) (l : List α) (hl : ∀ a ∈ l, a ∈ us)
    (hstart : ∃ s D, F.Running s₀ us s D ∧ ∀ a ∈ us, F.rank a < n → D a) :
    ∃ s D, F.Running s₀ us s D ∧ (∀ a ∈ us, F.rank a < n → D a) ∧
      ∀ a ∈ l, F.rank a = n → D a := by
  induction l with
  | nil =>
    obtain ⟨s, D, hr, hlt⟩ := hstart
    exact ⟨s, D, hr, hlt, fun _ h => nomatch h⟩
  | cons b l ih =>
    obtain ⟨s, D, hr, hlt, heq⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have hb : b ∈ us := hl b (List.mem_cons.mpr (Or.inl rfl))
    by_cases hD : D b
    · refine ⟨s, D, hr, hlt, fun a ha han => ?_⟩
      rcases List.mem_cons.mp ha with rfl | h
      · exact hD
      · exact heq a h han
    · by_cases hn : F.rank b = n
      · obtain ⟨hinv, hext, hdone, hframe⟩ := hr
        have hneed : ∀ x, F.needs b x → F.Stored s x ∨ F.owns b x := by
          intro x hx
          rcases hneeds b hb x hx with h0 | hself | ⟨c, hc, hcx, hcr⟩
          · exact Or.inl (F.stored_mono x hext h0)
          · exact Or.inr hself
          · exact Or.inl ((hdone c (hlt c hc (by omega))).2.1 x hcx)
        have hfr : ∀ x, F.owns b x → ¬ F.Stored s x := by
          intro x hx hst
          rcases hframe x hst with h0 | ⟨c, hDc, hcx⟩
          · exact hfresh b hb x hx h0
          · have hbc : b = c := hown b hb c (hdone c hDc).1 x hx hcx
            rw [← hbc] at hDc
            exact hD hDc
        obtain ⟨s', hinv', hext', hown', hpost', hframe'⟩ := hstep s b hb hinv hext hneed hfr
        refine ⟨s', fun a => D a ∨ a = b, ⟨hinv', F.ext_trans hext hext', ?_, ?_⟩, ?_, ?_⟩
        · intro a ha
          rcases ha with ha | rfl
          · obtain ⟨h1, h2, h3⟩ := hdone a ha
            exact ⟨h1, fun x hx => F.stored_mono x hext' (h2 x hx), F.post_mono a hext' h3⟩
          · exact ⟨hb, hown', hpost'⟩
        · intro x hx
          rcases hframe' x hx with h | h
          · rcases hframe x h with h0 | ⟨c, hDc, hcx⟩
            · exact Or.inl h0
            · exact Or.inr ⟨c, Or.inl hDc, hcx⟩
          · exact Or.inr ⟨b, Or.inr rfl, h⟩
        · exact fun a ha han => Or.inl (hlt a ha han)
        · intro a ha han
          rcases List.mem_cons.mp ha with rfl | h
          · exact Or.inr rfl
          · exact Or.inl (heq a h han)
      · refine ⟨s, D, hr, hlt, fun a ha han => ?_⟩
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd han hn
        · exact heq a h han

private theorem run_below (F : OrdinaryUnitFold σ α κ) {s₀ : σ} {us : List α}
    (h₀ : F.Inv s₀) (hown : F.OwnsApart us) (hfresh : F.FreshAt s₀ us)
    (hneeds : F.NeedsEarlier s₀ us) (hstep : F.Steps s₀ us) (n : Nat) :
    ∃ s D, F.Running s₀ us s D ∧ ∀ a ∈ us, F.rank a < n → D a := by
  induction n with
  | zero =>
    exact ⟨s₀, fun _ => False,
      ⟨h₀, F.ext_refl s₀, fun _ h => h.elim, fun _ hx => Or.inl hx⟩,
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨s, D, hr, hlt, heq⟩ :=
      F.run_rank hown hfresh hneeds hstep n us (fun _ h => h) ih
    refine ⟨s, D, hr, fun a ha han => ?_⟩
    rcases Nat.lt_or_ge (F.rank a) n with h | h
    · exact hlt a ha h
    · exact heq a ha (by omega)

theorem run (F : OrdinaryUnitFold σ α κ) {s₀ : σ} {us : List α} (h₀ : F.Inv s₀)
    (hown : F.OwnsApart us) (hfresh : F.FreshAt s₀ us) (hneeds : F.NeedsEarlier s₀ us)
    (hstep : F.Steps s₀ us) :
    ∃ s, F.Inv s ∧ F.Ext s₀ s ∧
      (∀ a ∈ us, (∀ x, F.owns a x → F.Stored s x) ∧ F.Post a s) ∧
      ∀ x, F.Stored s x → F.Stored s₀ x ∨ ∃ a ∈ us, F.owns a x := by
  obtain ⟨N, hN⟩ := exists_rank_bound F.rank us
  obtain ⟨s, D, ⟨hinv, hext, hdone, hframe⟩, hlt⟩ := F.run_below h₀ hown hfresh hneeds hstep N
  refine ⟨s, hinv, hext, fun a ha => (hdone a (hlt a ha (hN a ha))).2, fun x hx => ?_⟩
  rcases hframe x hx with h | ⟨a, hDa, hax⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, (hdone a hDa).1, hax⟩

end OrdinaryUnitFold

/-! ### Store agreement, `ReadsIn` monotonicity, and environment lookup helpers -/

private theorem storesAgree_of_noCollision {calls : List (Call F)} {V : View}
    {extra : List ByteArray} {R E₀ : Ixon.Env}
    (hload : LoadedBy calls E₀) (hnc : ¬ CollisionWith V extra R calls) :
    StoresAgree R E₀ := by
  constructor
  · intro x c c' hc hc'
    unfold recordOf at hc hc'
    cases h0 : E₀.consts.get? x with
    | none => rw [h0] at hc; cases hc
    | some lc₀ =>
      cases h1 : R.consts.get? x with
      | none => rw [h1] at hc'; cases hc'
      | some lc₁ =>
        rw [h0] at hc; rw [h1] at hc'
        simp only [Option.bind_some] at hc hc'
        have hraw : lc₀.rawBytes = lc₁.rawBytes := by
          by_contra hne
          obtain ⟨hh, hbl⟩ := hload.1 x lc₀ h0
          exact hnc (Or.inr (Or.inl ⟨x, lc₁.rawBytes, lc₀.rawBytes,
            Or.inl ⟨lc₁, h1, rfl⟩, hh, hne, hbl⟩))
        rw [hraw] at hc
        exact Option.some.inj (hc.symm.trans hc')
  · intro x b b' hb hb'
    by_contra hne
    obtain ⟨hh, hbl⟩ := hload.2 x b hb
    exact hnc (Or.inr (Or.inl ⟨x, b', b, Or.inr hb', hh, hne, hbl⟩))

private theorem storeOver_left {E₀ R : Ixon.Env} {x : _root_.Address} {c : Ixon.Constant}
    (h : recordOf E₀ x = some c) : storeOver E₀ R x = some c :=
  (congrArg (fun (o : Option Ixon.Constant) => o.orElse fun _ => recordOf R x) h).trans rfl

private theorem blobOver_left {E₀ R : Ixon.Env} {x : _root_.Address} {b : ByteArray}
    (h : E₀.blobs.get? x = some b) : blobOver E₀ R x = some b :=
  (congrArg (fun (o : Option ByteArray) => o.orElse fun _ => R.blobs.get? x) h).trans rfl

private theorem storeOver_right {E₀ R : Ixon.Env} (hagree : StoresAgree R E₀)
    {x : _root_.Address} {c : Ixon.Constant} (h : recordOf R x = some c) :
    storeOver E₀ R x = some c := by
  cases h0 : recordOf E₀ x with
  | none =>
    exact (congrArg (fun (o : Option Ixon.Constant) => o.orElse fun _ => recordOf R x) h0).trans h
  | some c₀ =>
    have e : c₀ = c := hagree.1 x c₀ c h0 h
    subst e
    exact storeOver_left h0

private theorem blobOver_right {E₀ R : Ixon.Env} (hagree : StoresAgree R E₀)
    {x : _root_.Address} {b : ByteArray} (h : R.blobs.get? x = some b) :
    blobOver E₀ R x = some b := by
  cases h0 : E₀.blobs.get? x with
  | none =>
    exact (congrArg (fun (o : Option ByteArray) => o.orElse fun _ => R.blobs.get? x) h0).trans h
  | some b₀ =>
    have e : b₀ = b := hagree.2 x b₀ b h0 h
    subst e
    exact blobOver_left h0

private theorem exprReader_mono {t : RoleTable} {blob blob' : _root_.Address → Option ByteArray}
    (hb : ∀ x b, blob x = some b → blob' x = some b)
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    {e : Ixon.Expr} {v : Ix.Kernel.Reader.CExpr .anon}
    (h : (exprReader t blob src param self).read e = .ok v) :
    (exprReader t blob' src param self).read e = .ok v :=
  Ix.Cert.RecordTransfer.read_le
    (cx := readCtx t blob) (cx' := readCtx t blob')
    ⟨fun _ _ _ hk => hk, fun a _ b hbl => hb a b hbl⟩
    param self e h

private theorem readsIn_mono {t : RoleTable} {store store' : Ix.Kernel.Reader.Store}
    {blob blob' : _root_.Address → Option ByteArray}
    (hs : ∀ x c, store x = some c → store' x = some c)
    (hb : ∀ x b, blob x = some b → blob' x = some b) {a : _root_.Address}
    {ci₀ : ConstantInfo .anon} (h : ReadsIn t store blob a ci₀) :
    ReadsIn t store' blob' a ci₀ := by
  have hmem : ∀ {a c B cb ms i m}, MemberAt store a c B cb ms i m →
      MemberAt store' a c B cb ms i m := fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨hs _ _ h1, h2, h3, h4, h5, h6⟩
  have hindK : ∀ {k B i ind}, IndKeyAt t store k B i ind → IndKeyAt t store' k B i ind :=
    fun ⟨a, c, p, cb, ms, h1, h2, h3, h4, h5, h6⟩ =>
      ⟨a, c, p, cb, ms, h1, hs _ _ h2, h3, h4, h5, hmem h6⟩
  have hrec : ∀ {src : Ixon.Constant} {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
      {name : Key .anon} {rc : Ixon.Recursor} {ci₀ : ConstantInfo .anon},
      RecReads t store blob src self name rc ci₀ →
      RecReads t store' blob' src self name rc ci₀ := by
    intro src self name rc ci₀ hrr
    obtain ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hrr
    refine ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules, exprReader_mono hb h1, h2,
      hindK h3, h4, hindK h5, h6, exprReader_mono hb h7, h8, ?_, h10⟩
    exact List.Forall₂.imp (fun _ _ ⟨rhs, r1, r2⟩ => ⟨rhs, exprReader_mono hb r1, r2⟩) h9
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hs _ _ hc, ?_⟩
  generalize c.info = info at h ⊢
  cases info with
  | defn d =>
    obtain ⟨h1, ty, val, r1, r2, r3⟩ := h
    exact ⟨h1, ty, val, exprReader_mono hb r1, exprReader_mono hb r2, r3⟩
  | axio ax =>
    obtain ⟨h1, h0, ty, r1, r2⟩ := h
    exact ⟨h1, h0, ty, exprReader_mono hb r1, r2⟩
  | quot q =>
    obtain ⟨ty, r1, r2, r3⟩ := h
    exact ⟨ty, exprReader_mono hb r1, r2, r3⟩
  | recr rc =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, hrec h2⟩
  | dPrj p =>
    obtain ⟨cb, ms, d, hm, ty, val, r1, r2, r3⟩ := h
    exact ⟨cb, ms, d, hmem hm, ty, val, exprReader_mono hb r1, exprReader_mono hb r2, r3⟩
  | iPrj p =>
    obtain ⟨cb, ms, ind, hm, ty, caps, r1, r2⟩ := h
    exact ⟨cb, ms, ind, hmem hm, ty, caps, exprReader_mono hb r1, r2⟩
  | cPrj p =>
    obtain ⟨cb, ms, ind, ct, h1, h2, h3, h4, h5, h6, h7, h8, ty, r1, r2⟩ := h
    exact ⟨cb, ms, ind, ct, hs _ _ h1, h2, h3, h4, h5, h6, h7, h8, ty, exprReader_mono hb r1, r2⟩
  | rPrj p =>
    obtain ⟨cb, ms, rc, hm, hr⟩ := h
    exact ⟨cb, ms, rc, hmem hm, hrec hr⟩
  | muts ms => exact False.elim h

private theorem keptIn_over_run {t : RoleTable} {E₀ R : Ixon.Env} {a : _root_.Address}
    {ci : ConstantInfo .anon}
    (hnoAx : ∀ c ax, recordOf E₀ a = some c → c.info = .axio ax → False)
    (hreads : ∃ ci₀, Reads t E₀ a ci₀ ∧ StoredAs ci ci₀) :
    KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci := by
  obtain ⟨ci₀, hr, hst⟩ := hreads
  refine ⟨fun c ax hc hax => ?_, ci₀,
    readsIn_mono (fun _ _ => storeOver_left) (fun _ _ => blobOver_left) hr, hst⟩
  obtain ⟨c₀, hc₀, -⟩ := hr
  have hso := storeOver_left (R := R) hc₀
  rw [hso] at hc
  have e : c₀ = c := Option.some.inj hc
  subst e
  exact (hnoAx c₀ ax hc₀ hax).elim

private theorem keptIn_over_witness {t : RoleTable} {E₀ R : Ixon.Env} (hagree : StoresAgree R E₀)
    {a : _root_.Address} {ci : ConstantInfo .anon}
    (h : KeptIn t (recordOf R) (fun x => R.blobs.get? x) a ci) :
    KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci := by
  obtain ⟨hax, ci₀, hr, hst⟩ := h
  refine ⟨fun c ax hc hinfo => ?_, ci₀,
    readsIn_mono (fun _ _ => storeOver_right hagree) (fun _ _ => blobOver_right hagree) hr, hst⟩
  obtain ⟨cR, hcR, -⟩ := hr
  have hso := storeOver_right hagree hcR
  rw [hso] at hc
  have e : cR = c := Option.some.inj hc
  subst e
  exact hax cR ax hcR hinfo

private theorem readsIn_name {t : RoleTable} {store : Ix.Kernel.Reader.Store}
    {blob : _root_.Address → Option ByteArray} {a : _root_.Address} {ci₀ : ConstantInfo .anon}
    (h : ReadsIn t store blob a ci₀) : ci₀.name = keyOf t a := by
  have hdefn : ∀ {mr name d ci₀}, DefnReads mr name d ci₀ → ci₀.name = name := by
    intro mr name d ci₀ hdef
    obtain ⟨ty, val, -, -, hs⟩ := hdef
    generalize d.kind = kind at hs
    cases kind with
    | defn => obtain ⟨_, rfl⟩ := hs; rfl
    | thm => cases hs; rfl
    | opaq => cases hs; rfl
  have hrec : ∀ {src self name rc ci₀}, RecReads t store blob src self name rc ci₀ →
      ci₀.name = name := by
    intro src self name rc ci₀ hrr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ := hrr
    subst e; rfl
  have hquotPin : ∀ k : Ix.QuotKind,
      ((Ix.Kernel.BasisKind.quotK.declsA : List (ConstantInfo .anon))[(quotSlot k).slot]?).map
        (·.name) =
      some ((Ix.Kernel.BasisKind.quotK.decls (md := .anon)).getD (quotSlot k).slot
        (.axiomInfo default)).toConstantVal.name := by
    intro k; cases k <;> rfl
  obtain ⟨c, -, h⟩ := h
  generalize c.info = info at h
  cases info with
  | defn d => exact hdefn h.2
  | axio ax => obtain ⟨-, -, ty, -, e⟩ := h; subst e; rfl
  | quot q =>
    obtain ⟨ty, -, hpin, hget⟩ := h
    have hc := congrArg Ix.Kernel.ConstantVal.name (of_decide_eq_true hpin)
    have hp := hquotPin q.kind
    rw [hget] at hp
    exact (Option.some.inj hp).trans hc.symm
  | recr rc => exact hrec h.2
  | dPrj p => obtain ⟨_, _, _, _, hr⟩ := h; exact hdefn hr
  | iPrj p => obtain ⟨_, _, _, _, _, _, -, e⟩ := h; subst e; rfl
  | cPrj p => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, e⟩ := h; subst e; rfl
  | rPrj p => obtain ⟨_, _, _, _, hr⟩ := h; exact hrec hr
  | muts ms => exact False.elim h

private theorem storedAs_name {ci ci₀ : ConstantInfo .anon} (h : StoredAs ci ci₀) :
    ci.name = ci₀.name := by
  cases ci <;> cases ci₀ <;> first | exact h.2.elim | exact h.1.1

private theorem bound_nodup_snd {l : List (Role × _root_.Address)}
    (hnd : (l.map (·.1)).Nodup) {r : Role} {a b : _root_.Address}
    (ha : (r, a) ∈ l) (hb : (r, b) ∈ l) : a = b := by
  induction l with
  | nil => cases ha
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with he | hb'
      · exact (Prod.mk.inj he).2.symm
      · exact absurd (List.mem_map.mpr ⟨(r, b), hb', rfl⟩) hnd.1
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (List.mem_map.mpr ⟨(r, a), ha', rfl⟩) hnd.1
      · exact ih hnd.2 ha' hb'

private theorem keyOf_inj {t : RoleTable} (hroles : (t.bound.toList.map (·.1)).Nodup)
    {a b : _root_.Address} (h : keyOf t a = keyOf t b) : a = b := by
  unfold keyOf at h
  cases ha : t.bound.find? (fun x => x.2 == a) with
  | none =>
    cases hb : t.bound.find? (fun x => x.2 == b) with
    | none => rw [ha, hb] at h; exact Key.id.inj h
    | some pb => rw [ha, hb] at h; cases h
  | some pa =>
    cases hb : t.bound.find? (fun x => x.2 == b) with
    | none => rw [ha, hb] at h; cases h
    | some pb =>
      rw [ha, hb] at h
      have er : pa.1 = pb.1 := Key.role.inj h
      have hma : pa ∈ t.bound.toList := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some ha)
      have hmb : pb ∈ t.bound.toList := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hb)
      have hea : pa.2 = a :=
        beq_iff_eq.mp (Array.find?_some (p := fun x : Role × _root_.Address => x.2 == a) ha)
      have heb : pb.2 = b :=
        beq_iff_eq.mp (Array.find?_some (p := fun x : Role × _root_.Address => x.2 == b) hb)
      rw [← hea, ← heb]
      exact bound_nodup_snd hroles (by exact hma) (by rw [er]; exact hmb)

private theorem keyOf_nonAux (t : RoleTable) (a : _root_.Address) (k : Key .anon)
    (s : Ix.Kernel.Derived) : keyOf t a ≠ .aux k s := by
  unfold keyOf
  cases h : t.bound.find? (fun x => x.2 == a) <;> intro he <;> cases he

private theorem eq_of_name_eq {l : List (ConstantInfo .anon)} (hnd : (l.map (·.name)).Nodup)
    {c₁ c₂ : ConstantInfo .anon} (h1 : c₁ ∈ l) (h2 : c₂ ∈ l) (he : c₁.name = c₂.name) :
    c₁ = c₂ := by
  induction l with
  | nil => cases h1
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨c₂, h2', he.symm⟩) hnd.1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd (List.mem_map.mpr ⟨c₁, h1', he⟩) hnd.1
      · exact ih hnd.2 h1' h2'

private theorem find_of_mem_nodup {env : Env .anon} (hnd : (env.consts.map (·.name)).Nodup)
    {ci : ConstantInfo .anon} (h : ci ∈ env.consts) : env.find? ci.name = some ci := by
  obtain ⟨consts⟩ := env
  unfold Env.find?
  dsimp only at hnd h ⊢
  induction consts with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have hne : (a.name == ci.name) = false := by
        cases hb : (a.name == ci.name) with
        | false => rfl
        | true =>
          exact absurd (List.mem_map.mpr ⟨ci, h', (beq_iff_eq.mp hb).symm⟩) hnd.1
      rw [hne]
      exact ih hnd.2 h'

private theorem projInfo_of_aux {ci : ConstantInfo .anon} (haux : ∃ k s, ci.name = .aux k s)
    (hkeep : isModelAux ci = false) : ∃ tbl, ci = .projInfo tbl := by
  obtain ⟨k, s, haux⟩ := haux
  cases ci with
  | projInfo tbl => exact ⟨tbl, rfl⟩
  | _ =>
    unfold isModelAux at hkeep
    rw [haux] at hkeep
    cases hkeep

private theorem storedAt_of_find {t : RoleTable} {env : Env .anon} {x : _root_.Address}
    {ci : ConstantInfo .anon} (h : env.find? (keyOf t x) = some ci) : StoredAt t env x :=
  ⟨ci, Env.find?_mem h, Env.find?_name h⟩

private theorem find_isSome_of_storedAt {t : RoleTable} {env : Env .anon} {x : _root_.Address}
    (h : StoredAt t env x) : (env.find? (keyOf t x)).isSome = true := by
  obtain ⟨ci, hci, hname⟩ := h
  unfold Env.find?
  exact List.find?_isSome.mpr ⟨ci, hci, by simpa using hname⟩

private theorem find_none_of_not_storedAt {t : RoleTable} {env : Env .anon} {x : _root_.Address}
    (h : ¬ StoredAt t env x) : env.find? (keyOf t x) = none := by
  cases hf : env.find? (keyOf t x) with
  | none => rfl
  | some ci => exact absurd (storedAt_of_find hf) h

private theorem storedAt_of_role {t : RoleTable} (htwf : t.wf = true) {env : Env .anon}
    {r : Role} {a : _root_.Address} (ha : t.addressOf? r = some a)
    {ci : ConstantInfo .anon} (hci : ci ∈ env.consts) (hname : ci.name = .role r) :
    StoredAt t env a := by
  have hk : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
  exact ⟨ci, hci, hname.trans hk.symm⟩

private theorem covered_stored {t : RoleTable} {R : Ixon.Env} {envT : Env .anon}
    (hshape : TableShape.{u} t (fun _ => True) R envT) (htwf : t.wf = true)
    {x : _root_.Address} (h : Covered t x) : StoredAt t envT x := by
  obtain ⟨r, ha, hw | ha'⟩ := h
  · obtain ⟨ci, hfind, -⟩ := hshape.kept (Ix.SpecDigest.groupOf r) r x trivial
      (role_mem_roleGroup r) (Or.inl (Or.inl hw)) ha
    exact storedAt_of_role htwf ha (Env.find?_mem hfind) (Env.find?_name hfind)
  · rcases coveredAnchors_mem_shape_or_prelude r ha' with hs | hp
    · obtain ⟨ci, hfind, -⟩ := hshape.kept (Ix.SpecDigest.groupOf r) r x trivial
        (role_mem_roleGroup r) (Or.inl (Or.inr hs)) ha
      exact storedAt_of_role htwf ha (Env.find?_mem hfind) (Env.find?_name hfind)
    · obtain ⟨ci, hfind, -⟩ := hshape.preludeKept (Ix.SpecDigest.groupOf r) r x trivial
        (role_mem_roleGroup r) hp ha
      exact storedAt_of_role htwf ha (Env.find?_mem hfind) (Env.find?_name hfind)

private theorem quotPins_names :
    ((Ix.Kernel.BasisKind.quotK.declsA : List (ConstantInfo .anon)).map (·.name)) =
      ([.quot, .quotMk, .quotLift, .quotInd, .quotSound] : List Role).map Key.role := rfl

private theorem standing_stored {t : RoleTable} {R : Ixon.Env} {envT : Env .anon}
    (hshape : TableShape.{u} t (fun _ => True) R envT) (htwf : t.wf = true)
    {r : Role} {a : _root_.Address} (hr : r ∈ standingRoles)
    (ha : t.addressOf? r = some a) : StoredAt t envT a := by
  rcases List.mem_cons.mp hr with rfl | hr1
  · obtain ⟨ci, hfind, -⟩ := hshape.kept (Ix.SpecDigest.groupOf .propext) .propext a trivial
      (role_mem_roleGroup .propext) (Or.inr (List.mem_cons.mpr (Or.inl rfl))) ha
    exact storedAt_of_role htwf ha (Env.find?_mem hfind) (Env.find?_name hfind)
  · rcases List.mem_cons.mp hr1 with rfl | hr2
    · obtain ⟨ci, hfind, -⟩ := hshape.kept (Ix.SpecDigest.groupOf .choice) .choice a trivial
        (role_mem_roleGroup .choice)
        (Or.inr (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))) ha
      exact storedAt_of_role htwf ha (Env.find?_mem hfind) (Env.find?_name hfind)
    · have hmem : Key.role r ∈
          ((Ix.Kernel.BasisKind.quotK.declsA : List (ConstantInfo .anon)).map (·.name)) := by
        rw [quotPins_names]
        exact List.mem_map.mpr ⟨r, hr2, rfl⟩
      obtain ⟨ci, hci, hname⟩ := List.mem_map.mp hmem
      exact storedAt_of_role htwf ha (hshape.pins .quotK ci hci) hname

private theorem exists_list_of_records (E₀ : Ixon.Env) (P : _root_.Address → Prop)
    (h : ∀ a, P a → ∃ c, recordOf E₀ a = some c) :
    ∃ us : List _root_.Address, ∀ a, a ∈ us ↔ P a := by
  have : DecidablePred P := fun a => Classical.propDecidable (P a)
  refine ⟨(E₀.consts.toList.map (·.1)).filter (fun a => decide (P a)), fun a => ?_⟩
  rw [List.mem_filter]
  constructor
  · intro h'; exact of_decide_eq_true h'.2
  · intro h'
    obtain ⟨c, hc⟩ := h a h'
    unfold recordOf at hc
    cases hl : E₀.consts.get? a with
    | none => rw [hl] at hc; cases hc
    | some lc =>
      have hmem : (a, lc) ∈ E₀.consts.toList := by
        refine Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_
        rw [← Std.HashMap.get?_eq_getElem?]
        exact hl
      exact ⟨List.mem_map.mpr ⟨(a, lc), hmem, rfl⟩, decide_eq_true h'⟩

private theorem stored_provenance {t : RoleTable} {E₀ R : Ixon.Env} {envT : Env .anon}
    (hroles : (t.bound.toList.map (·.1)).Nodup) (hagree : StoresAgree R E₀)
    (hclean : Decl.Uniform.Clean envT)
    (hprov : ∀ ci ∈ (claimedEnv envT).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (recordOf R) (fun x => R.blobs.get? x) a ci)
    {a : _root_.Address} {ci : ConstantInfo .anon}
    (hf : envT.find? (keyOf t a) = some ci) :
    PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci := by
  have hmem : ci ∈ (claimedEnv envT).consts := by
    rw [hclean.claimed]
    exact Env.find?_mem hf
  have hname : ci.name = keyOf t a := Env.find?_name hf
  rcases hprov ci hmem with ⟨tbl, rfl⟩ | hpin | ⟨a', hkept⟩
  · exact absurd hname.symm (keyOf_nonAux t a tbl.structName .projTable)
  · exact Or.inl hpin
  · obtain ⟨haxK, ci₀, hr, hst⟩ := hkept
    have hkey : keyOf t a = keyOf t a' :=
      hname.symm.trans ((storedAs_name hst).trans (readsIn_name hr))
    have e : a = a' := keyOf_inj hroles hkey
    subst e
    exact Or.inr (keptIn_over_witness hagree ⟨haxK, ci₀, hr, hst⟩)

/-! ## Section 4: Model-free typing-half fold over `OrdinaryTop` + `Typing.TopGraph` -/

/-- A family record at `rb` in `E₀`: a block of recursors whose member projections are stored. -/
structure OrdinaryFamRecRecord (E₀ : Ixon.Env) (rb : _root_.Address) (crb : Ixon.Constant)
    (rs : Array Ixon.MutConst) : Prop where
  record : recordOf E₀ rb = some crb
  muts : crb.info = .muts rs
  recs : ∀ m ∈ rs.toList, ∃ r, m = Ixon.MutConst.recr r
  members : ∀ i m, rs[i]? = some m → recordOf E₀ (memberAddr rb i m) = some (memberProjection rb i m)

/-- Constant addresses owned by unit `A`: those of `A`'s record, plus those of `A`'s
ordinary family record `rb` when `fam A = some rb`. -/
def OrdinaryOwns (E₀ : Ixon.Env) (fam : _root_.Address → Option _root_.Address)
    (A x : _root_.Address) : Prop :=
  ∃ c, recordOf E₀ A = some c ∧
    (ConstAddrOf A c x ∨
      ∃ rb crb, fam A = some rb ∧ recordOf E₀ rb = some crb ∧ ConstAddrOf rb crb x)

/-- Addresses needed before stepping unit `A`: in-logic references used by `A`, by `A`'s
family record `rb` (if `fam A = some rb`), and the canonical family record's constant
addresses when `A` is a twin of an unstored block `B`. Zero advice or inner-record needs. -/
def OrdinaryNeeds (E₀ : Ixon.Env) (fam twin : _root_.Address → Option _root_.Address)
    (A x : _root_.Address) : Prop :=
  (UsedRef E₀ A x ∧ NeedOk E₀ x) ∨
  (∃ rb, fam A = some rb ∧ UsedRef E₀ rb x ∧ NeedOk E₀ x) ∨
  (∃ B rb crb, twin A = some B ∧ fam B = some rb ∧ recordOf E₀ rb = some crb ∧
    ConstAddrOf rb crb x)

/-- No block claims `a` as its ordinary family record. -/
def Unclaimed (fam : _root_.Address → Option _root_.Address) (a : _root_.Address) : Prop :=
  ∀ B, fam B ≠ some a

/-- A unit of the ordinary typing fold: a top-walked record in Lean's logic that no block
claims as its family record, with a constant address not stored in `envT`. -/
def OrdinaryUnit (t : RoleTable) (envT : Env .anon) (E₀ : Ixon.Env)
    (Top : _root_.Address → Prop) (fam : _root_.Address → Option _root_.Address)
    (A : _root_.Address) : Prop :=
  Top A ∧ Unclaimed fam A ∧ ∃ c, recordOf E₀ A = some c ∧ InLogic c ∧
    ∃ x, ConstAddrOf A c x ∧ ¬ StoredAt t envT x

/-- Model-free, channel-7-free family graph over `Top` alone: zero `adv`, zero `Inner`,
zero `AdviceCheckIn`, zero `FamilyRecsModeled`. -/
structure OrdinaryFamGraph (t : RoleTable) (envT : Env .anon) (E₀ : Ixon.Env)
    (Top : _root_.Address → Prop) (rank : _root_.Address → Nat)
    (fam twin : _root_.Address → Option _root_.Address) : Prop where
  famBlock : ∀ B rb, fam B = some rb → Top B
  famUnit : ∀ B rb, fam B = some rb → Unclaimed fam B ∧
    ∃ cb, recordOf E₀ B = some cb ∧ InLogic cb ∧ ∃ x, ConstAddrOf B cb x ∧ ¬ StoredAt t envT x
  famRecord : ∀ B rb, fam B = some rb → ∃ crb rs, OrdinaryFamRecRecord E₀ rb crb rs
  famAfter : ∀ B rb, fam B = some rb → Top rb → rank B < rank rb
  famInj : ∀ B B' rb x crb, fam B = some rb → fam B' = some rb → recordOf E₀ rb = some crb →
    ConstAddrOf rb crb x → B = B'
  famFresh : ∀ B rb crb x, fam B = some rb → recordOf E₀ rb = some crb →
    ConstAddrOf rb crb x → ¬ StoredAt t envT x
  famClosed : ∀ B rb x, fam B = some rb → UsedRef E₀ rb x → NeedOk E₀ x →
    StoredAt t envT x ∨ Covered t x ∨
      (∃ cb, recordOf E₀ B = some cb ∧ ConstAddrOf B cb x) ∨
      (∃ crb, recordOf E₀ rb = some crb ∧ ConstAddrOf rb crb x) ∨
      ∃ D, Top D ∧ Unclaimed fam D ∧ rank D < rank B ∧ OrdinaryOwns E₀ fam D x
  twinBlock : ∀ rb' B, twin rb' = some B →
    (∃ rb, fam B = some rb ∧ rb' ≠ rb ∧ rank B < rank rb') ∨ fam B = none
  twinWalked : ∀ rb' B, twin rb' = some B → Top rb' ∧ Unclaimed fam rb' ∧ fam rb' = none
  twinRecord : ∀ rb' B, twin rb' = some B →
    ∃ crb' rs', OrdinaryFamRecRecord E₀ rb' crb' rs' ∧ rs'.size ≠ 0

/-- Model-free plain unit step threading `UniformEnvInv`. -/
def UniformUnitStep (t : RoleTable) (envT : Env .anon) (E₀ : Ixon.Env)
    (A : _root_.Address) (c : Ixon.Constant) : Prop :=
  ∀ env : Env .anon,
    (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
    (∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    ∃ new : List (ConstantInfo .anon),
      (new.map (·.name)).Nodup ∧ (∀ ci ∈ new, env.find? ci.name = none) ∧
      UniformEnvInv.{u} t ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      ∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s

/-- Model-free first-time modeled-block step threading `UniformEnvInv` (backed by
`OrdinaryFamilyStep.ordinaryFamilyStep` / `Uniform.Inv.install`). -/
def UniformFamilyStep (t : RoleTable) (envT : Env .anon) (E₀ : Ixon.Env)
    (A : _root_.Address) (c : Ixon.Constant) (rb : _root_.Address) (crb : Ixon.Constant) : Prop :=
  ∀ env : Env .anon,
    (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
    (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    ∃ new : List (ConstantInfo .anon),
      (new.map (·.name)).Nodup ∧ (∀ ci ∈ new, env.find? ci.name = none) ∧
      UniformEnvInv.{u} t ⟨new ++ env.consts⟩ ∧
      (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      ∀ ci ∈ new,
        (∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci.name = keyOf t x) ∨
        ∃ k s, ci.name = .aux k s

/-- Model-free twin recursor block step threading `UniformEnvInv` (backed by
`OrdinaryTwinStep.uniformInv_of_scopedTwinRecSlots` / `Uniform.Inv.installTwin`, needing
only the canonical family record `rb` stored — zero `HasModel` companions). -/
def UniformTwinStep (t : RoleTable) (envT : Env .anon) (E₀ : Ixon.Env)
    (A : _root_.Address) (c : Ixon.Constant) (rb : _root_.Address) (crb : Ixon.Constant) : Prop :=
  ∀ env : Env .anon,
    (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
    (∀ x, UsedRef E₀ A x →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    ∃ new : List (ConstantInfo .anon),
      (new.map (·.name)).Nodup ∧ (∀ ci ∈ new, env.find? ci.name = none) ∧
      UniformEnvInv.{u} t ⟨new ++ env.consts⟩ ∧
      (∀ x, ConstAddrOf A c x →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      ∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s

/-- Running fold invariant for the model-free typing fold. -/
structure OrdinaryFoldInv (t : RoleTable) (E₀ R : Ixon.Env) (env : Env .anon) : Prop where
  inv : UniformEnvInv.{u} t env
  prov : ∀ ci ∈ (claimedEnv env).consts,
    (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci

/-- The ordinary typing run as a rank-ordered `OrdinaryUnitFold`. -/
def ordinaryFold (t : RoleTable) (E₀ R : Ixon.Env) (rank : _root_.Address → Nat)
    (fam twin : _root_.Address → Option _root_.Address) :
    OrdinaryUnitFold (Env .anon) _root_.Address _root_.Address where
  Inv := OrdinaryFoldInv.{u} t E₀ R
  Ext := fun env env' => ∀ ci ∈ env.consts, ci ∈ env'.consts
  Stored := StoredAt t
  Post := fun A env => ∀ x, OrdinaryOwns E₀ fam A x →
    ∃ ci ∈ env.consts, ci.name = keyOf t x ∧ KeptIn t (storeOver E₀ R) (blobOver E₀ R) x ci
  owns := OrdinaryOwns E₀ fam
  needs := OrdinaryNeeds E₀ fam twin
  rank := rank
  ext_refl := fun _ _ h => h
  ext_trans := fun h₁ h₂ ci hci => h₂ ci (h₁ ci hci)
  stored_mono := fun _ h hx => by
    obtain ⟨ci, hci, hname⟩ := hx
    exact ⟨ci, h ci hci, hname⟩
  post_mono := fun _ h hp x hx => by
    obtain ⟨ci, hci, hname, hk⟩ := hp x hx
    exact ⟨ci, h ci hci, hname, hk⟩

section OrdinaryTypingFold

variable {t : RoleTable} {R E₀ : Ixon.Env} {envT : Env .anon}
  {seeds : List _root_.Address} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
  {us : List _root_.Address} {fam twin : _root_.Address → Option _root_.Address}

private theorem topGraph_block_record (hG : TopGraph t E₀ seeds Top rank) {A : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} (hT : Top A) (hc : recordOf E₀ A = some c)
    (hms : c.info = .muts ms) {i : Nat} {m : Ixon.MutConst} (hm : ms[i]? = some m)
    {x : _root_.Address}
    (hx : x = memberAddr A i m ∨ ∃ ind j, m = .indc ind ∧ j < ind.ctors.size ∧ x = ctorAddr A i j) :
    ∃ P, recordOf E₀ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = A := by
  obtain ⟨hmem, hctor⟩ := hG.members A c ms hT hc hms i m hm
  rcases hx with rfl | ⟨ind, j, hind, hj, rfl⟩
  · exact ⟨_, hmem, memberProjection_isProj A i m, ownerOf_memberProjection _ A i m⟩
  · exact ⟨_, hctor ind j hind hj, constructorProjection_isProj A i j,
      ownerOf_constructorProjection _ A i j⟩

private theorem topGraph_constAddr_cases (hG : TopGraph t E₀ seeds Top rank) {A : _root_.Address}
    {c : Ixon.Constant} {x : _root_.Address} (hT : Top A) (hc : recordOf E₀ A = some c)
    (hx : ConstAddrOf A c x) :
    (x = A ∧ Standalone c) ∨
      (IsBlock c ∧ ∃ P, recordOf E₀ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = A) := by
  rcases hx with h | ⟨ms, i, m, hms, hm, hx⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨ms, hms⟩, topGraph_block_record hG hT hc hms hm hx⟩

private theorem famRec_constAddr_cases {rb x : _root_.Address} {crb : Ixon.Constant}
    {rs : Array Ixon.MutConst} (hR : OrdinaryFamRecRecord E₀ rb crb rs)
    (hx : ConstAddrOf rb crb x) :
    ∃ P, recordOf E₀ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = rb := by
  rcases hx with ⟨-, hs⟩ | ⟨ms, i, m, hms, hm, hxm⟩
  · exact (standalone_not_block hs ⟨rs, hR.muts⟩).elim
  · rw [hR.muts] at hms
    have hEq : rs = ms := Ixon.ConstantInfo.muts.inj hms
    subst hEq
    rcases hxm with rfl | ⟨ind, _, hind, _, _⟩
    · exact ⟨_, hR.members i m hm, memberProjection_isProj rb i m,
        ownerOf_memberProjection _ rb i m⟩
    · obtain ⟨r, hr⟩ := hR.recs m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm))
      rw [hr] at hind
      cases hind

private theorem ordinary_constAddr_inj (hG : TopGraph t E₀ seeds Top rank)
    (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    {A A' x : _root_.Address} {c c' : Ixon.Constant}
    (hA : Top A ∨ ∃ B, fam B = some A) (hA' : Top A' ∨ ∃ B, fam B = some A')
    (hc : recordOf E₀ A = some c) (hc' : recordOf E₀ A' = some c')
    (hx : ConstAddrOf A c x) (hx' : ConstAddrOf A' c' x) : A = A' := by
  have casesOf : ∀ {D : _root_.Address} {cd : Ixon.Constant},
      (Top D ∨ ∃ B, fam B = some D) → recordOf E₀ D = some cd → ConstAddrOf D cd x →
      (x = D ∧ Standalone cd) ∨
        ∃ P, recordOf E₀ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = D := by
    intro D cd hD hcd hdx
    rcases hD with hT | ⟨B, hB⟩
    · rcases topGraph_constAddr_cases hG hT hcd hdx with h1 | ⟨-, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · obtain ⟨crb, rs, hR⟩ := hF.famRecord B D hB
      have e : crb = cd := Option.some.inj (hR.record.symm.trans hcd)
      subst e
      exact Or.inr (famRec_constAddr_cases hR hdx)
  rcases casesOf hA hc hx with ⟨h1, hs⟩ | ⟨P, hP, hPp, hPo⟩
  · rcases casesOf hA' hc' hx' with ⟨h1', -⟩ | ⟨P', hP', hPp', -⟩
    · exact h1.symm.trans h1'
    · rw [h1, hc] at hP'
      have e : c = P' := Option.some.inj hP'
      rw [e] at hs
      exact (standalone_not_proj hs hPp').elim
  · rcases casesOf hA' hc' hx' with ⟨h1', hs'⟩ | ⟨P', hP', -, hPo'⟩
    · rw [h1', hc'] at hP
      have e : c' = P := Option.some.inj hP
      rw [e] at hs'
      exact (standalone_not_proj hs' hPp).elim
    · rw [hP] at hP'
      have e : P = P' := Option.some.inj hP'
      rw [← e] at hPo'
      exact hPo.symm.trans hPo'

theorem ordinary_owns_apart (hG : TopGraph t E₀ seeds Top rank)
    (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hus : ∀ A, A ∈ us ↔ OrdinaryUnit t envT E₀ Top fam A) :
    (ordinaryFold.{u} t E₀ R rank fam twin).OwnsApart us := by
  intro A hA A' hA' x hx hx'
  obtain ⟨hTA, hUA, -⟩ := (hus A).mp hA
  obtain ⟨hTA', hUA', -⟩ := (hus A').mp hA'
  obtain ⟨cA, hcA, hcaA | ⟨rb, crb, hfb, hcrb, hrbA⟩⟩ := hx
  · obtain ⟨cA', hcA', hcaA' | ⟨rb', crb', hfb', hcrb', hrbA'⟩⟩ := hx'
    · exact ordinary_constAddr_inj hG hF (Or.inl hTA) (Or.inl hTA') hcA hcA' hcaA hcaA'
    · have e : A = rb' :=
        ordinary_constAddr_inj hG hF (Or.inl hTA) (Or.inr ⟨A', hfb'⟩) hcA hcrb' hcaA hrbA'
      rw [e] at hUA
      exact (hUA A' hfb').elim
  · obtain ⟨cA', hcA', hcaA' | ⟨rb', crb', hfb', hcrb', hrbA'⟩⟩ := hx'
    · have e : rb = A' :=
        ordinary_constAddr_inj hG hF (Or.inr ⟨A, hfb⟩) (Or.inl hTA') hcrb hcA' hrbA hcaA'
      rw [← e] at hUA'
      exact (hUA' A hfb).elim
    · have e : rb = rb' :=
        ordinary_constAddr_inj hG hF (Or.inr ⟨A, hfb⟩) (Or.inr ⟨A', hfb'⟩) hcrb hcrb' hrbA hrbA'
      subst e
      exact hF.famInj A A' rb x crb hfb hfb' hcrb hrbA

private theorem ordinary_unit_fresh (hG : TopGraph t E₀ seeds Top rank)
    (hwhole : ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
      (envT.find? (keyOf t a)).isSome = true → recordOf E₀ a = some c →
      Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E₀ B = some cb → cb.info = .muts ms →
      BlockStored t envT B ms)
    {A : _root_.Address} (hA : OrdinaryUnit t envT E₀ Top fam A) {c : Ixon.Constant}
    {x : _root_.Address} (hc : recordOf E₀ A = some c) (hx : ConstAddrOf A c x) :
    ¬ StoredAt t envT x := by
  obtain ⟨hT, -, c', hc', -, x₀, hx₀, hun⟩ := hA
  rw [hc] at hc'
  have hcc : c = c' := Option.some.inj hc'
  rw [← hcc] at hx₀
  intro hst
  rcases hx with ⟨h1, hs⟩ | ⟨ms, i, m, hms, hm, hxm⟩
  · rcases hx₀ with ⟨h0, -⟩ | ⟨ms₀, _, _, hms₀, -, -⟩
    · rw [h1] at hst; rw [h0] at hun; exact hun hst
    · exact standalone_not_block hs ⟨ms₀, hms₀⟩
  · rcases hx₀ with ⟨-, hs₀⟩ | ⟨ms₀, i₀, m₀, hms₀, hm₀, hx₀m⟩
    · exact standalone_not_block hs₀ ⟨ms, hms⟩
    · obtain ⟨P, hP, hPp, hPo⟩ := topGraph_block_record hG hT hc hms hm hxm
      have hne : A ≠ x := by
        intro hAx
        rw [← hAx, hc] at hP
        have hcP : c = P := Option.some.inj hP
        rw [← hcP] at hPp
        exact proj_not_block hPp ⟨ms, hms⟩
      have hbs : BlockStored t envT A ms :=
        hwhole x A P c ms (find_isSome_of_storedAt hst) hP hPo hne hc hms
      rw [hms] at hms₀
      have hmm : ms = ms₀ := Ixon.ConstantInfo.muts.inj hms₀
      rw [← hmm] at hm₀
      obtain ⟨hmem, hctor⟩ := hbs i₀ m₀ hm₀
      rcases hx₀m with rfl | ⟨ind, j, hind, hj, rfl⟩
      · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hmem
        exact hun (storedAt_of_find hci)
      · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hctor ind j hind hj)
        exact hun (storedAt_of_find hci)

theorem ordinary_fresh_at (hG : TopGraph t E₀ seeds Top rank)
    (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hwhole : ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
      (envT.find? (keyOf t a)).isSome = true → recordOf E₀ a = some c →
      Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E₀ B = some cb → cb.info = .muts ms →
      BlockStored t envT B ms)
    (hus : ∀ A, A ∈ us ↔ OrdinaryUnit t envT E₀ Top fam A) :
    (ordinaryFold.{u} t E₀ R rank fam twin).FreshAt envT us := by
  intro A hA x hx
  obtain ⟨c, hc, hca | ⟨rb, crb, hfb, hcrb, hrb⟩⟩ := hx
  · exact ordinary_unit_fresh hG hwhole ((hus A).mp hA) hc hca
  · exact hF.famFresh A rb crb x hfb hcrb hrb

private theorem ordinary_owner_of_top_const (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hus : ∀ A, A ∈ us ↔ OrdinaryUnit t envT E₀ Top fam A)
    {D x : _root_.Address} {cb : Ixon.Constant}
    (hT : Top D) (hcb : recordOf E₀ D = some cb) (hlog : InLogic cb)
    (hx : ConstAddrOf D cb x) (hst : ¬ StoredAt t envT x) :
    ∃ b ∈ us, OrdinaryOwns E₀ fam b x ∧ rank b ≤ rank D := by
  rcases Classical.em (∃ B, fam B = some D) with ⟨B, hB⟩ | hne
  · obtain ⟨hUB, cB, hcB, hlogB, x₀, hx₀, hun⟩ := hF.famUnit B D hB
    exact ⟨B, (hus B).mpr ⟨hF.famBlock B D hB, hUB, cB, hcB, hlogB, x₀, hx₀, hun⟩,
      ⟨cB, hcB, Or.inr ⟨D, cb, hB, hcb, hx⟩⟩, Nat.le_of_lt (hF.famAfter B D hB hT)⟩
  · exact ⟨D, (hus D).mpr ⟨hT, fun B hB => hne ⟨B, hB⟩, cb, hcb, hlog, x, hx, hst⟩,
      ⟨cb, hcb, Or.inl hx⟩, Nat.le_refl _⟩

theorem ordinary_needs_earlier (hG : TopGraph t E₀ seeds Top rank)
    (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hshape : TableShape.{u} t (fun _ => True) R envT) (htwf : t.wf = true)
    (hus : ∀ A, A ∈ us ↔ OrdinaryUnit t envT E₀ Top fam A) :
    (ordinaryFold.{u} t E₀ R rank fam twin).NeedsEarlier envT us := by
  intro A hA x hneed
  obtain ⟨hTA, _, cA, hcA, _, -⟩ := (hus A).mp hA
  rcases hneed with ⟨hused, cx, hcx, hnb, hlog, hlogB⟩ |
    ⟨rb, hfb, hused, hok⟩ | ⟨B, rb, crb, htw, hfb, hcrb, hca⟩
  · rcases hG.closed A x hTA hused with ⟨hTx, hrk⟩ | hcov
    · by_cases hst : StoredAt t envT x
      · exact Or.inl hst
      · rcases kind_cases cx with hsa | hpr | hbl
        · obtain ⟨b, hb, hown, hle⟩ :=
            ordinary_owner_of_top_const hF hus hTx hcx hlog (Or.inl ⟨rfl, hsa⟩) hst
          exact Or.inr (Or.inr ⟨b, hb, hown, Nat.lt_of_le_of_lt hle hrk⟩)
        · obtain ⟨hTB, hrkB⟩ := hG.owner x cx hTx hcx hpr
          obtain ⟨cb, hcb, hconst⟩ := hG.projMember x cx hTx hcx hpr
          obtain ⟨b, hb, hown, hle⟩ :=
            ordinary_owner_of_top_const hF hus hTB hcb (hlogB cb hcb) hconst hst
          exact Or.inr (Or.inr ⟨b, hb, hown, Nat.lt_of_le_of_lt hle (Nat.lt_trans hrkB hrk)⟩)
        · exact absurd hbl hnb
    · exact Or.inl (covered_stored hshape htwf hcov)
  · rcases hF.famClosed A rb x hfb hused hok with hst | hcov | ⟨cb, hcb, hca⟩ |
      ⟨crb, hcrb, hca⟩ | ⟨D, hTD, hUD, hrkD, hownD⟩
    · exact Or.inl hst
    · exact Or.inl (covered_stored hshape htwf hcov)
    · exact Or.inr (Or.inl ⟨cb, hcb, Or.inl hca⟩)
    · exact Or.inr (Or.inl ⟨cA, hcA, Or.inr ⟨rb, crb, hfb, hcrb, hca⟩⟩)
    · by_cases hst : StoredAt t envT x
      · exact Or.inl hst
      · rcases hownD with ⟨cD, hcD, hcaD | ⟨rbD, crbD, hfbD, hcrbD, hcaD⟩⟩
        · obtain ⟨cx, hcx, -, hlog, hlogB⟩ := hok
          have hlogD : InLogic cD := by
            rcases topGraph_constAddr_cases hG hTD hcD hcaD with ⟨h1, -⟩ | ⟨-, P, hP, _, hPo⟩
            · rw [h1, hcD] at hcx
              exact Option.some.inj hcx ▸ hlog
            · rw [hP] at hcx
              have e : P = cx := Option.some.inj hcx
              rw [← e, hPo] at hlogB
              exact hlogB cD hcD
          exact Or.inr (Or.inr ⟨D, (hus D).mpr ⟨hTD, hUD, cD, hcD, hlogD, x, hcaD, hst⟩,
            ⟨cD, hcD, Or.inl hcaD⟩, hrkD⟩)
        · obtain ⟨hUD', cD', hcD', hlogD', x₀, hx₀, hun⟩ := hF.famUnit D rbD hfbD
          exact Or.inr (Or.inr ⟨D, (hus D).mpr ⟨hTD, hUD', cD', hcD', hlogD', x₀, hx₀, hun⟩,
            ⟨cD, hcD, Or.inr ⟨rbD, crbD, hfbD, hcrbD, hcaD⟩⟩, hrkD⟩)
  · rcases hF.twinBlock A B htw with ⟨rb', hfb', -, hrkB⟩ | hnone
    · have e : rb' = rb := Option.some.inj (hfb'.symm.trans hfb)
      subst rb'
      obtain ⟨hUB, cB, hcB, hlogB, x₀, hx₀, hun⟩ := hF.famUnit B rb hfb
      exact Or.inr (Or.inr ⟨B, (hus B).mpr ⟨hF.famBlock B rb hfb, hUB, cB, hcB, hlogB, x₀, hx₀, hun⟩,
        ⟨cB, hcB, Or.inr ⟨rb, crb, hfb, hcrb, hca⟩⟩, hrkB⟩)
    · rw [hnone] at hfb
      cases hfb

theorem ordinary_fold_steps (hG : TopGraph t E₀ seeds Top rank)
    (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hshape : TableShape.{u} t (fun _ => True) R envT) (htwf : t.wf = true)
    (hroles : (t.bound.toList.map (·.1)).Nodup)
    (hwhole : ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
      (envT.find? (keyOf t a)).isSome = true → recordOf E₀ a = some c →
      Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E₀ B = some cb → cb.info = .muts ms →
      BlockStored t envT B ms)
    (hus : ∀ A, A ∈ us ↔ OrdinaryUnit t envT E₀ Top fam A)
    (hstep : ∀ A c, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
      UnitKind c → fam A = none → twin A = none → UniformUnitStep.{u} t envT E₀ A c)
    (hstepFam : ∀ A c rb crb rs, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
      fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
      UniformFamilyStep.{u} t envT E₀ A c rb crb)
    (hstepTwin : ∀ A c B rb crb, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
      UniformTwinStep.{u} t envT E₀ A c rb crb)
    (hstepTwinStored : ∀ A c B, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = none → UniformUnitStep.{u} t envT E₀ A c) :
    (ordinaryFold.{u} t E₀ R rank fam twin).Steps envT us := by
  intro env A hA hinv hext hneed hfr
  have hFI : OrdinaryFoldInv.{u} t E₀ R env := hinv
  have hextT : ∀ ci ∈ envT.consts, ci ∈ env.consts := hext
  obtain ⟨hT, hU, c, hc, hlog, x₀, hx₀, hun⟩ := (hus A).mp hA
  have hkind : UnitKind c := by
    rcases kind_cases c with hsa | hpr | hbl
    · rcases hsa with ⟨d, h⟩ | ⟨rc, h⟩ | hax | hq
      · exact Or.inl ⟨d, h⟩
      · exact Or.inr (Or.inl ⟨rc, h⟩)
      · exfalso
        obtain ⟨r, hr, ha⟩ := hG.standing A c hT hc (Or.inl hax)
        exact ordinary_unit_fresh hG hwhole ((hus A).mp hA) hc
          (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hax))⟩) (standing_stored hshape htwf hr ha)
      · exfalso
        obtain ⟨r, hr, ha⟩ := hG.standing A c hT hc (Or.inr hq)
        exact ordinary_unit_fresh hG hwhole ((hus A).mp hA) hc
          (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr hq))⟩) (standing_stored hshape htwf hr ha)
    · exfalso
      rcases hx₀ with ⟨-, hs⟩ | ⟨ms, _, _, hms, -, -⟩
      · exact standalone_not_proj hs hpr
      · exact proj_not_block hpr ⟨ms, hms⟩
    · exact Or.inr (Or.inr hbl)
  have hnaxA : ∀ x, ConstAddrOf A c x → ∀ c' ax, recordOf E₀ x = some c' →
      c'.info = .axio ax → False := by
    intro x hx c' ax hc' hinfo
    rcases topGraph_constAddr_cases hG hT hc hx with ⟨h1, -⟩ | ⟨-, P, hP, hPp, -⟩
    · rw [h1, hc] at hc'
      have e : c = c' := Option.some.inj hc'
      rw [← e] at hinfo
      rcases hkind with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ms, h⟩ <;> (rw [h] at hinfo; cases hinfo)
    · rw [hP] at hc'
      have e : P = c' := Option.some.inj hc'
      rw [← e] at hinfo
      rcases hPp with ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ <;> (rw [h] at hinfo; cases hinfo)
  have hfinish : ∀ (new : List (ConstantInfo .anon)) (Own : _root_.Address → Prop),
      (∀ x, Own x ↔ OrdinaryOwns E₀ fam A x) →
      (new.map (·.name)).Nodup → (∀ ci ∈ new, env.find? ci.name = none) →
      UniformEnvInv.{u} t ⟨new ++ env.consts⟩ →
      (∀ x, Own x → ∃ ci ∈ new, ci.name = keyOf t x ∧
        KeptIn t (storeOver E₀ R) (blobOver E₀ R) x ci) →
      (∀ ci ∈ new, (∃ x, Own x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) →
      ∃ s', (ordinaryFold.{u} t E₀ R rank fam twin).Inv s' ∧
        (∀ ci ∈ env.consts, ci ∈ s'.consts) ∧
        (∀ x, OrdinaryOwns E₀ fam A x → StoredAt t s' x) ∧
        (ordinaryFold.{u} t E₀ R rank fam twin).Post A s' ∧
        ∀ x, StoredAt t s' x → StoredAt t env x ∨ OrdinaryOwns E₀ fam A x := by
    intro new Own hOwn hnd' _ hinv' hkept hnames
    have hprov : ∀ ci ∈ (claimedEnv ⟨new ++ env.consts⟩).consts,
        (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
          ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci := by
      intro ci hci
      obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hci
      rcases List.mem_append.mp hmem with hnew | hold
      · rcases hnames ci hnew with ⟨x, hx, hname⟩ | haux
        · obtain ⟨ci', hci', hname', hk⟩ := hkept x hx
          have e : ci' = ci := eq_of_name_eq hnd' hci' hnew (hname'.trans hname.symm)
          rw [e] at hk
          exact Or.inr (Or.inr ⟨x, hk⟩)
        · exact Or.inl (projInfo_of_aux haux (by simpa using hkeep))
      · exact hFI.prov ci (List.mem_filter.mpr ⟨hold, hkeep⟩)
    refine ⟨⟨new ++ env.consts⟩, ⟨hinv', hprov⟩, fun ci hci => List.mem_append_right _ hci, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨ci, hci, hname, -⟩ := hkept x ((hOwn x).mpr hx)
      exact ⟨ci, List.mem_append_left _ hci, hname⟩
    · intro x hx
      obtain ⟨ci, hci, hname, hk⟩ := hkept x ((hOwn x).mpr hx)
      exact ⟨ci, List.mem_append_left _ hci, hname, hk⟩
    · intro x hx
      obtain ⟨ci, hci, hname⟩ := hx
      rcases List.mem_append.mp hci with hnew | hold
      · rcases hnames ci hnew with ⟨x', hx', hname'⟩ | ⟨k, s, haux⟩
        · have e : x = x' := keyOf_inj hroles (hname.symm.trans hname')
          rw [e]
          exact Or.inr ((hOwn x').mp hx')
        · exact absurd (hname.symm.trans haux) (keyOf_nonAux t x k s)
      · exact Or.inl ⟨ci, hold, hname⟩
  cases hfa : fam A with
  | none =>
    have hOwn : ∀ x, ConstAddrOf A c x ↔ OrdinaryOwns E₀ fam A x := by
      intro x
      constructor
      · intro hx; exact ⟨c, hc, Or.inl hx⟩
      · rintro ⟨c', hc', hca | ⟨rb, -, hfb, -⟩⟩
        · exact Option.some.inj (hc.symm.trans hc') ▸ hca
        · rw [hfa] at hfb; cases hfb
    have hrefs : ∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x := by
      intro x hused
      by_cases hok : NeedOk E₀ x
      · rcases hneed x (Or.inl ⟨hused, hok⟩) with hs | hown
        · exact Or.inl (find_isSome_of_storedAt hs)
        · exact Or.inr (Or.inl ((hOwn x).mpr hown))
      · exact Or.inr (Or.inr hok)
    have hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none :=
      fun x hx => find_none_of_not_storedAt (hfr x ((hOwn x).mp hx))
    cases htw : twin A with
    | none =>
      obtain ⟨new, hnd', hfresh', hinv', hreads, hnames⟩ :=
        hstep A c hT hU hc hlog hkind hfa htw env hextT hFI.inv hrefs hfresh
      refine hfinish new (ConstAddrOf A c) hOwn hnd' hfresh' hinv' ?_ hnames
      intro x hx
      obtain ⟨ci, hci, ci₀, hname, hr, hst⟩ := hreads x hx
      exact ⟨ci, hci, hname, keptIn_over_run (hnaxA x hx) ⟨ci₀, hr, hst⟩⟩
    | some B =>
      cases hfb : fam B with
      | some rb =>
        obtain ⟨crb, rs, hR⟩ := hF.famRecord B rb hfb
        have hrbStored : ∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true := by
          intro x hx
          rcases hneed x (Or.inr (Or.inr ⟨B, rb, crb, htw, hfb, hR.record, hx⟩)) with hs | hown
          · exact find_isSome_of_storedAt hs
          · have hca := (hOwn x).mpr hown
            have e : A = rb :=
              ordinary_constAddr_inj hG hF (Or.inl hT) (Or.inr ⟨B, hfb⟩) hc hR.record hca hx
            rw [e] at hU
            exact (hU B hfb).elim
        obtain ⟨new, hnd', hfresh', hinv', hreads, hnames⟩ :=
          hstepTwin A c B rb crb hT hc hlog htw hfb hR.record env hextT hFI.inv
            hrefs hrbStored hfresh
        refine hfinish new (ConstAddrOf A c) hOwn hnd' hfresh' hinv' ?_ hnames
        intro x hx
        obtain ⟨ci, hci, ci₀, hname, hr, hst⟩ := hreads x hx
        exact ⟨ci, hci, hname, keptIn_over_run (hnaxA x hx) ⟨ci₀, hr, hst⟩⟩
      | none =>
        obtain ⟨new, hnd', hfresh', hinv', hreads, hnames⟩ :=
          hstepTwinStored A c B hT hc hlog htw hfb env hextT hFI.inv hrefs hfresh
        refine hfinish new (ConstAddrOf A c) hOwn hnd' hfresh' hinv' ?_ hnames
        intro x hx
        obtain ⟨ci, hci, ci₀, hname, hr, hst⟩ := hreads x hx
        exact ⟨ci, hci, hname, keptIn_over_run (hnaxA x hx) ⟨ci₀, hr, hst⟩⟩
  | some rb =>
    obtain ⟨crb, rs, hR⟩ := hF.famRecord A rb hfa
    have hOwn : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ↔ OrdinaryOwns E₀ fam A x := by
      intro x
      constructor
      · rintro (hx | hx)
        · exact ⟨c, hc, Or.inl hx⟩
        · exact ⟨c, hc, Or.inr ⟨rb, crb, hfa, hR.record, hx⟩⟩
      · rintro ⟨c', hc', hca | ⟨rb', crb', hfb', hcrb', hx⟩⟩
        · exact Or.inl (Option.some.inj (hc.symm.trans hc') ▸ hca)
        · have e1 : rb' = rb := Option.some.inj (hfb'.symm.trans hfa)
          subst e1
          have e2 : crb' = crb := Option.some.inj (hcrb'.symm.trans hR.record)
          subst e2
          exact Or.inr hx
    have hrefs : ∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
          ¬ NeedOk E₀ x := by
      intro x hused
      by_cases hok : NeedOk E₀ x
      · have hn : OrdinaryNeeds E₀ fam twin A x := by
          rcases hused with h1 | h2
          · exact Or.inl ⟨h1, hok⟩
          · exact Or.inr (Or.inl ⟨rb, hfa, h2, hok⟩)
        rcases hneed x hn with hs | hown
        · exact Or.inl (find_isSome_of_storedAt hs)
        · rcases (hOwn x).mpr hown with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr hok))
    have hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none :=
      fun x hx => find_none_of_not_storedAt (hfr x ((hOwn x).mp (Or.inl hx)))
    have hfreshRb : ∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none :=
      fun x hx => find_none_of_not_storedAt (hfr x ((hOwn x).mp (Or.inr hx)))
    obtain ⟨new, hnd', hfresh', hinv', hreads, hnames⟩ :=
      hstepFam A c rb crb rs hT hc hlog hkind hfa hR env hextT hFI.inv hrefs hfreshA hfreshRb
    refine hfinish new (fun x => ConstAddrOf A c x ∨ ConstAddrOf rb crb x) hOwn hnd' hfresh'
      hinv' ?_ hnames
    intro x hx
    obtain ⟨ci, hci, ci₀, hname, hr, hst⟩ := hreads x hx
    refine ⟨ci, hci, hname, keptIn_over_run (fun c' ax hc' hinfo => ?_) ⟨ci₀, hr, hst⟩⟩
    rcases hx with hxA | hxRb
    · exact hnaxA x hxA c' ax hc' hinfo
    · obtain ⟨P, hP, hPp, -⟩ := famRec_constAddr_cases hR hxRb
      rw [hP] at hc'
      have e : P = c' := Option.some.inj hc'
      rw [← e] at hinfo
      rcases hPp with ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ <;> (rw [h] at hinfo; cases hinfo)

/-- Model-free typing conclusion (`ConsistentReadOver`) from `TopGraph`, `OrdinaryFamGraph`,
and the three model-free step interfaces (`UniformUnitStep`, `UniformFamilyStep`,
`UniformTwinStep`). -/
theorem ordinary_typing_skeleton_core {V : View} {extra : List ByteArray}
    {calls : List (Call F)}
    (hshape : TableShape.{u} t (fun _ => True) R envT)
    (hfacts : OrdinaryFacts.{u} t (fun _ => True) R envT)
    (ht : t.check = .ok ())
    (hnc : ¬ CollisionWith V extra R calls) (hS : LoadedReads.RunStore calls E₀)
    (hG : TopGraph t E₀ seeds Top rank)
    (hF : OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hstep : ∀ A c, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c → UnitKind c →
      fam A = none → twin A = none → UniformUnitStep.{u} t envT E₀ A c)
    (hstepFam : ∀ A c rb crb rs, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
      fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
      UniformFamilyStep.{u} t envT E₀ A c rb crb)
    (hstepTwin : ∀ A c B rb crb, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
      UniformTwinStep.{u} t envT E₀ A c rb crb)
    (hstepTwinStored : ∀ A c B, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = none → UniformUnitStep.{u} t envT E₀ A c) :
    ConsistentReadOver.{u} calls t R envT seeds := by
  have htwf : t.wf = true := by
    unfold Ix.Kernel.RoleTable.wf
    rw [ht]
    rfl
  have hroles : (t.bound.toList.map (·.1)).Nodup := (Ix.Kernel.RoleTable.check_nodup ht).1
  have hload : LoadedBy calls E₀ := hS.loaded
  have hagree : StoresAgree R E₀ := storesAgree_of_noCollision hload hnc
  have hwhole := hfacts.whole E₀ hagree
  obtain ⟨us, hus⟩ := exists_list_of_records E₀ (OrdinaryUnit t envT E₀ Top fam)
    (fun A hA => hG.record A hA.1)
  have hprov₀ : ∀ ci ∈ (claimedEnv envT).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci := by
    intro ci hci
    rcases hshape.reading.provenance ci hci with h1 | h2 | ⟨a, hk⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨a, keptIn_over_witness hagree hk⟩)
  have h₀ : OrdinaryFoldInv.{u} t E₀ R envT := ⟨hfacts.envInv, hprov₀⟩
  obtain ⟨env, hinv, hext, hdone, -⟩ :=
    (ordinaryFold.{u} t E₀ R rank fam twin).run h₀
      (ordinary_owns_apart hG hF hus)
      (ordinary_fresh_at hG hF hwhole hus)
      (ordinary_needs_earlier hG hF hshape htwf hus)
      (ordinary_fold_steps hG hF hshape htwf hroles hwhole hus
        hstep hstepFam hstepTwin hstepTwinStored)
  have hFI : OrdinaryFoldInv.{u} t E₀ R env := hinv
  have hextT : ∀ ci ∈ envT.consts, ci ∈ env.consts := hext
  refine ⟨E₀, env, hload, hFI.inv.nodup, hextT, hFI.prov, ?_, hFI.inv.model⟩
  intro a ha a' hsc
  have hTa := hG.seedsTop a ha
  obtain ⟨c, hc⟩ := hG.record a hTa
  obtain ⟨hlogc, hlogB⟩ := hG.seedLogic a ha c hc
  have hpost : ∀ (A : _root_.Address) (y : _root_.Address), A ∈ us →
      OrdinaryOwns E₀ fam A y →
      ∃ ci, env.find? (keyOf t y) = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) y ci) := by
    intro A y hA hown
    have hP : ∀ x, OrdinaryOwns E₀ fam A x →
        ∃ ci ∈ env.consts, ci.name = keyOf t x ∧
          KeptIn t (storeOver E₀ R) (blobOver E₀ R) x ci := (hdone A hA).2
    obtain ⟨ci, hci, hname, hk⟩ := hP y hown
    have hf := find_of_mem_nodup hFI.inv.nodup hci
    rw [hname] at hf
    exact ⟨ci, hf, Or.inr hk⟩
  by_cases hst : StoredAt t envT a'
  · obtain ⟨ci, hci, hname⟩ := hst
    have hfT := find_of_mem_nodup hshape.reading.nodup hci
    rw [hname] at hfT
    have hf := find_of_mem_nodup hFI.inv.nodup (hextT ci hci)
    rw [hname] at hf
    exact ⟨ci, hf, stored_provenance hroles hagree hfacts.envInv.clean hshape.reading.provenance hfT⟩
  · rcases hsc with ⟨haa, hnm⟩ | ⟨c', ms, i, m, hc', hms, hm, hx⟩
    · rw [haa] at hst
      rw [haa]
      rcases kind_cases c with hsa | hpr | hbl
      · obtain ⟨b, hb, hown, -⟩ :=
          ordinary_owner_of_top_const hF hus hTa hc hlogc (Or.inl ⟨rfl, hsa⟩) hst
        exact hpost b a hb hown
      · obtain ⟨hTB, -⟩ := hG.owner a c hTa hc hpr
        obtain ⟨cb, hcb, hconst⟩ := hG.projMember a c hTa hc hpr
        obtain ⟨b, hb, hown, -⟩ :=
          ordinary_owner_of_top_const hF hus hTB hcb (hlogB cb hcb) hconst hst
        exact hpost b a hb hown
      · obtain ⟨ms, hms⟩ := hbl
        exact absurd hms (hnm c ms hc)
    · rw [hc] at hc'
      have e : c = c' := Option.some.inj hc'
      rw [← e] at hms
      have hca : ConstAddrOf a c a' := Or.inr ⟨ms, i, m, hms, hm, hx⟩
      obtain ⟨b, hb, hown, -⟩ :=
        ordinary_owner_of_top_const hF hus hTa hc hlogc hca hst
      exact hpost b a' hb hown

end OrdinaryTypingFold

/-- Typing-half step obligations over `OrdinaryTop` + `TopGraph`:
given any ordinary walk and witness shape, produces the model-free `OrdinaryFamGraph` and the
four step obligations (ordinary units, first-time modeled blocks via `OrdinaryFamilyStep`,
and twins of unstored or stored blocks via `OrdinaryTwinStep`). -/
def OrdinaryTypingSteps (calls : List (Call F)) : Prop :=
  ∀ (b : _root_.Address) (t : RoleTable) (seeds : List _root_.Address)
    (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (rank : _root_.Address → Nat),
    OrdinaryTop calls b t seeds E₀ lim Top rank →
    TopGraph t E₀ seeds Top rank →
    ∀ (R : Ixon.Env) (envT : Env .anon),
      TableShape.{u} t (fun _ => True) R envT →
      ∃ (rank' : _root_.Address → Nat) (fam twin : _root_.Address → Option _root_.Address),
        TopGraph t E₀ seeds Top rank' ∧
        OrdinaryFamGraph t envT E₀ Top rank' fam twin ∧
        (∀ A c, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          fam A = none → twin A = none → UniformUnitStep.{u} t envT E₀ A c) ∧
        (∀ A c rb crb rs, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
          UniformFamilyStep.{u} t envT E₀ A c rb crb) ∧
        (∀ A c B rb crb, Top A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
          UniformTwinStep.{u} t envT E₀ A c rb crb) ∧
        (∀ A c B, Top A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = none → UniformUnitStep.{u} t envT E₀ A c)

/-- Every call recorded in `calls` was observed with its sub-calls inside `calls`. -/
def CallObservedIn (calls : List (Call F)) : Prop :=
  ∀ cl ∈ calls, ∃ r h' cs, ObsFn Core.W cl.name cl.args cl.heap r h' cs ∧ ∀ cl' ∈ cs, cl' ∈ calls

/-- Call-tracked typing export: combines `OrdinaryExport` with seed `TopWalkCallIn` witnesses
and binding-bytes collision freedom. -/
def OrdinaryExportWithCalls (calls : List (Call F)) (d : Digest) : Prop :=
  Typing.ClaimExport (fun t seeds env lim top rank =>
    ∃ b, OrdinaryTop calls b t seeds env lim top rank ∧
      Typing.TopGraph t env seeds top rank ∧
      (∀ a ∈ seeds, ∃ cs, TopWalkCallIn calls b t lim a cs) ∧
      (∀ tb, Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t →
        ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)) calls d

theorem ordinaryExportWithCalls_source : SourceSoundBounded OrdinaryExportWithCalls := by
  intro d value heap calls run bound bytes c parsed digest scope V seeds seed ctx hctx tb t admitted
  rcases ordinaryWalkWithCalls_source d value heap calls run bound bytes c parsed digest scope V
      seeds seed ctx hctx tb t admitted with collision | ⟨lim, top, rank, walk, hseedWalk, hbindNC⟩
  · exact .inl collision
  · refine .inr ⟨_, lim, SafeTop top (Claim.runEnv ⟨ctx.binding, tb⟩ (t := t) calls) t, rank,
      walk.1.runStore, ctx.binding, ?_, ?_, hseedWalk, ?_⟩
    · exact (ordinaryGraph walk).1
    · exact (ordinaryGraph walk).2
    · intro tb' hadm'
      have htbEq : tb = tb' := by
        have hc1 := ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp admitted).canonical.2
        have hc2 := ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm').canonical.2
        exact hc1.symm.trans hc2
      rw [← htbEq]
      exact hbindNC

/-- Full typing-half step obligations over `OrdinaryTop` + `TopGraph` receiving `Bounded calls`,
`CallObservedIn calls`, seed `TopWalkCallIn` witnesses, binding collision freedom, `OrdinaryFacts`,
and `StoresAgree R E₀`. -/
def OrdinaryTypingStepsFull (calls : List (Call F)) : Prop :=
  Bounded calls → CallObservedIn calls →
  ∀ (b : _root_.Address) (t : RoleTable) (seeds : List _root_.Address)
    (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (rank : _root_.Address → Nat),
    OrdinaryTop calls b t seeds E₀ lim Top rank →
    TopGraph t E₀ seeds Top rank →
    (∀ a ∈ seeds, ∃ cs, TopWalkCallIn calls b t lim a cs) →
    (∀ tb, Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t →
      ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls) →
    ∀ (R : Ixon.Env) (envT : Env .anon),
      TableShape.{u} t (fun _ => True) R envT →
      OrdinaryFacts.{u} t (fun _ => True) R envT →
      StoresAgree R E₀ →
      ∃ (Top' : _root_.Address → Prop) (rank' : _root_.Address → Nat)
        (fam twin : _root_.Address → Option _root_.Address),
        (∀ a, Top' a → Top a) ∧
        TopGraph t E₀ seeds Top' rank' ∧
        OrdinaryFamGraph t envT E₀ Top' rank' fam twin ∧
        (∀ A c, Top' A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          fam A = none → twin A = none → UniformUnitStep.{u} t envT E₀ A c) ∧
        (∀ A c rb crb rs, Top' A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
          UniformFamilyStep.{u} t envT E₀ A c rb crb) ∧
        (∀ A c B rb crb, Top' A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
          UniformTwinStep.{u} t envT E₀ A c rb crb) ∧
        (∀ A c B, Top' A → recordOf E₀ A = some c → InLogic c →
          twin A = some B → fam B = none → UniformUnitStep.{u} t envT E₀ A c)

/-- **The model-free typing half (`TypingSpecOn.{u} OrdinaryFacts.{u}`)** receiving
`Bounded calls`, `CallObservedIn calls`, seed `TopWalkCallIn` witnesses, `OrdinaryFacts`, and
`StoresAgree R E₀`. -/
theorem ordinary_typing_skeleton_full {calls : List (Call F)} {d : Digest}
    (hExport : OrdinaryExportWithCalls calls d)
    (hbnd : Bounded calls) (hobs : CallObservedIn calls)
    (hsteps : OrdinaryTypingStepsFull.{u} calls) :
    TypingSpecOn.{u} OrdinaryFacts.{u} calls d := by
  intro bytes c hde hdig hscope V seeds hseeds ctx hctx tb t hadm R envT hW
  by_cases hnc : CollisionWith V (bytes :: tb :: committedFootprint) R calls
  · exact Or.inl hnc
  · refine Or.inr ?_
    have ht : t.check = .ok () :=
      ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
    rcases hExport bytes c hde hdig hscope V seeds hseeds ctx hctx tb t hadm with
      hcol | ⟨E₀, lim, Top, rank, hS, b, hOrd, hG, hseedWalk, hbindNC⟩
    · exact (hnc (Or.inl hcol)).elim
    · have hagree : StoresAgree R E₀ := storesAgree_of_noCollision hS.loaded hnc
      obtain ⟨Top', rank', fam, twin, _, hG', hFG, hUnit, hFam, hTwin, hTwinStored⟩ :=
        hsteps hbnd hobs b t seeds E₀ lim Top rank hOrd hG hseedWalk hbindNC
          R envT hW.shape hW.facts hagree
      exact ordinary_typing_skeleton_core hW.shape hW.facts ht hnc hS hG' hFG
        hUnit hFam hTwin hTwinStored

/-- **The model-free typing half (`TypingSpecOn.{u} OrdinaryFacts.{u}`)**: uses
`FamilyGraph.ordinaryExport_source` unconditionally for the walk and graph, and folds over
`UniformEnvInv` via `ordinary_typing_skeleton_core`. -/
theorem ordinary_typing_skeleton {calls : List (Call F)} {d : Digest}
    (hExport : OrdinaryExport calls d)
    (hsteps : OrdinaryTypingSteps.{u} calls) :
    TypingSpecOn.{u} OrdinaryFacts.{u} calls d := by
  intro bytes c hde hdig hscope V seeds hseeds ctx hctx tb t hadm R envT hW
  by_cases hnc : CollisionWith V (bytes :: tb :: committedFootprint) R calls
  · exact Or.inl hnc
  · refine Or.inr ?_
    have ht : t.check = .ok () :=
      ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
    rcases hExport bytes c hde hdig hscope V seeds hseeds ctx hctx tb t hadm with
      hcol | ⟨E₀, lim, Top, rank, hS, b, hOrd, hG⟩
    · exact (hnc (Or.inl hcol)).elim
    · obtain ⟨rank', fam, twin, hG', hFG, hUnit, hFam, hTwin, hTwinStored⟩ :=
        hsteps b t seeds E₀ lim Top rank hOrd hG R envT hW.shape
      exact ordinary_typing_skeleton_core hW.shape hW.facts ht hnc hS hG' hFG
        hUnit hFam hTwin hTwinStored

/-! ## Section 5: Model-free binding-half fold over groups `0..79` -/

/-- Model-free boundary invariant on admitted groups `G`: combines `TableShape` and
`OrdinaryFacts` (over `UniformEnvInv`), with zero `HasModel` / `runPayload` / `AdviceListedIn`
/ `DirectContOwn`. -/
abbrev OrdinaryBnd (t : RoleTable) (G : Nat → Prop) (R : Ixon.Env) (env : Env .anon) : Prop :=
  TableWitness.{u} OrdinaryFacts.{u} t G R env

/-- What the binding fold reads of an accepted binding claim: the loaded run store `E₀`,
the binding address `bAddr`, the admitted role table `t`, and the sequence of stores `Rs g`
for groups `0..80` (with `Rs 80` contained in `E₀`). -/
def OrdinaryBindingExport
    (Run : List (Call F) → _root_.Address → RoleTable → Ixon.Env → (Nat → Ixon.Env) → Prop)
    (calls : List (Call F)) (d : Digest) : Prop :=
  ∀ (bytes : ByteArray) (spec a : _root_.Address), Ix.Claim.de bytes = .ok (.binding spec a) →
    packDigest (_root_.Address.blake3Pure bytes) = d → ∀ V : View,
      V.HashedCollision (bytes :: committedFootprint) calls ∨
        ∃ (tb : ByteArray) (t : RoleTable),
          Hashed calls tb ∧
          Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨a, tb⟩ = .ok t ∧
          AllBound t ∧
          ∃ (E₀ : Ixon.Env) (Rs : Nat → Ixon.Env),
            LoadedBy calls E₀ ∧
            (∀ x lc, (Rs 80).consts.get? x = some lc → E₀.consts.get? x = some lc) ∧
            (∀ x b, (Rs 80).blobs.get? x = some b → E₀.blobs.get? x = some b) ∧
            Run calls a t E₀ Rs

/-- Basis groups `0..5` invariant for `OrdinaryBnd`. -/
def OrdinaryBasisBase
    (Run : List (Call F) → _root_.Address → RoleTable → Ixon.Env → (Nat → Ixon.Env) → Prop)
    (calls : List (Call F)) : Prop :=
  ∀ bAddr t E₀ Rs, Run calls bAddr t E₀ Rs → AllBound t →
    ∃ env₆, OrdinaryBnd.{u} t (· < 6) (Rs 6) env₆

/-- Ordinary-locator closure chain for groups `6..79` (`OrdinaryBinding.OrdinaryGroupClosure`):
zero `runPayload`, zero `AdviceListedIn`, zero `DirectContOwn`. -/
def OrdinaryClosureChain
    (Run : List (Call F) → _root_.Address → RoleTable → Ixon.Env → (Nat → Ixon.Env) → Prop)
    (calls : List (Call F)) : Prop :=
  ∀ bAddr t E₀ Rs, Run calls bAddr t E₀ Rs →
    ∀ g, 6 ≤ g → g < 80 →
      ∃ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs

/-- Group step for group `g` (`6 ≤ g < 80`), receiving `OrdinaryGroupClosure` directly and
threading `OrdinaryBnd` (with `UniformEnvInv` / `Decl.Uniform.Inv`). -/
def OrdinaryGroupStep
    (Run : List (Call F) → _root_.Address → RoleTable → Ixon.Env → (Nat → Ixon.Env) → Prop)
    (calls : List (Call F)) : Prop :=
  ∀ bAddr t E₀ Rs, Run calls bAddr t E₀ Rs → AllBound t →
    ∀ g, 6 ≤ g → g < 80 →
      ∀ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs →
        ∀ env, OrdinaryBnd.{u} t (· < g) (Rs g) env →
          ∃ env', (∀ ci ∈ env.consts, ci ∈ env'.consts) ∧
            OrdinaryBnd.{u} t (· < g + 1) (Rs (g + 1)) env'

/-- Iterates `OrdinaryGroupStep` from group `6` to group `80`. -/
theorem ordinary_fold_groups
    {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env}
    {Rs : Nat → Ixon.Env} {env₆ : Env .anon}
    (hbase : OrdinaryBnd.{u} t (· < 6) (Rs 6) env₆)
    (hclos : ∀ g, 6 ≤ g → g < 80 → ∃ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs)
    (hstep : ∀ g, 6 ≤ g → g < 80 →
      ∀ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs →
        ∀ env, OrdinaryBnd.{u} t (· < g) (Rs g) env →
          ∃ env', (∀ ci ∈ env.consts, ci ∈ env'.consts) ∧
            OrdinaryBnd.{u} t (· < g + 1) (Rs (g + 1)) env') :
    ∀ g, 6 ≤ g → g ≤ 80 → ∃ env : Env .anon,
      (∀ ci ∈ env₆.consts, ci ∈ env.consts) ∧ OrdinaryBnd.{u} t (· < g) (Rs g) env := by
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => exact fun _ => ⟨env₆, fun _ h => h, hbase⟩
  | succ g hg ih =>
    intro hg80
    obtain ⟨env, hext, hb⟩ := ih (by omega)
    obtain ⟨recs, hcl⟩ := hclos g hg (by omega)
    obtain ⟨env', hext', hb'⟩ := hstep g hg (by omega) recs hcl env hb
    exact ⟨env', fun ci h => hext' ci (hext ci h), hb'⟩

/-- Transfers `OrdinaryBnd` on groups `0..79` to `TableWitness.{u} OrdinaryFacts.{u}` on all
groups (`fun _ => True`). -/
theorem ordinaryWitness_of_bnd {t : RoleTable} {R : Ixon.Env} {env : Env .anon}
    (h : OrdinaryBnd.{u} t (· < 80) R env) :
    TableWitness.{u} OrdinaryFacts.{u} t (fun _ => True) R env := by
  have hlen : Ix.SpecDigest.groups.length = 80 := by decide
  have h' : TableWitness.{u} OrdinaryFacts.{u} t (fun g => g < Ix.SpecDigest.groups.length) R env := by
    rw [hlen]; exact h
  exact h'.of_all_groups
    (fun hf => ⟨hf.envInv, hf.whole, fun _ _ _ => trivial, hf.levelsParams, hf.storedFams, hf.allStored⟩)

/-- **The model-free binding half (`BindingSpecOn.{u} OrdinaryFacts.{u}`)**: folds groups
`0..5` (basis) and `6..79` (using `OrdinaryGroupClosure`) over `OrdinaryBnd`. -/
theorem ordinary_binding_skeleton
    {Run : List (Call F) → _root_.Address → RoleTable → Ixon.Env → (Nat → Ixon.Env) → Prop}
    {calls : List (Call F)} {d : Digest}
    (hclaim : OrdinaryBindingExport Run calls d)
    (hbase : OrdinaryBasisBase.{u} Run calls)
    (hclos : OrdinaryClosureChain Run calls)
    (hstep : OrdinaryGroupStep.{u} Run calls) :
    BindingSpecOn.{u} OrdinaryFacts.{u} calls d := by
  intro bytes spec a hde hdig V
  rcases hclaim bytes spec a hde hdig V with
    hcol | ⟨tb, t, htb, hadmt, hall, E₀, Rs, hload, hsubC, hsubB, hrun⟩
  · exact Or.inl hcol
  · obtain ⟨env₆, hb6⟩ := hbase a t E₀ Rs hrun hall
    obtain ⟨env, -, hb⟩ := ordinary_fold_groups hb6 (hclos a t E₀ Rs hrun)
      (hstep a t E₀ Rs hrun hall) 80 (by omega) (Nat.le_refl 80)
    have hload80 : LoadedBy calls (Rs 80) :=
      ⟨fun x lc hx => hload.1 x lc (hsubC x lc hx), fun x b hx => hload.2 x b (hsubB x b hx)⟩
    exact Or.inr ⟨tb, t, Rs 80, env, htb, hadmt, hall, hload80, ordinaryWitness_of_bnd hb⟩

/-! ## Section 6: Joining both halves into `ComposedSpec` and `CircuitComposed` -/

/-- **Model-free `ComposedSpec`**: joins the binding half (`ordinary_binding_skeleton`) and
the typing half (`ordinary_typing_skeleton`) at `OrdinaryFacts.{u}` via `binding_discharge`. -/
theorem ordinary_composed_skeleton
    {Run : List (Call F) → _root_.Address → RoleTable → Ixon.Env → (Nat → Ixon.Env) → Prop}
    {callsA callsB : List (Call F)} {dA dB : Digest}
    (hclaimB : OrdinaryBindingExport Run callsB dB)
    (hbase : OrdinaryBasisBase.{u} Run callsB)
    (hclos : OrdinaryClosureChain Run callsB)
    (hstepB : OrdinaryGroupStep.{u} Run callsB)
    (hExportA : OrdinaryExport callsA dA)
    (hstepsA : OrdinaryTypingSteps.{u} callsA) :
    ComposedSpec.{u} callsA callsB dA dB :=
  binding_discharge
    (ordinary_binding_skeleton hclaimB hbase hclos hstepB)
    (ordinary_typing_skeleton hExportA hstepsA)

/-- **Model-free `ComposedSpec`** over `OrdinaryTypingStepsFull`. -/
theorem ordinary_composed_skeleton_full
    {Run : List (Call F) → _root_.Address → RoleTable → Ixon.Env → (Nat → Ixon.Env) → Prop}
    {callsA callsB : List (Call F)} {dA dB : Digest}
    (hclaimB : OrdinaryBindingExport Run callsB dB)
    (hbase : OrdinaryBasisBase.{u} Run callsB)
    (hclos : OrdinaryClosureChain Run callsB)
    (hstepB : OrdinaryGroupStep.{u} Run callsB)
    (hExportA : OrdinaryExportWithCalls callsA dA)
    (hbndA : Bounded callsA) (hobsA : CallObservedIn callsA)
    (hstepsA : OrdinaryTypingStepsFull.{u} callsA) :
    ComposedSpec.{u} callsA callsB dA dB :=
  binding_discharge
    (ordinary_binding_skeleton hclaimB hbase hclos hstepB)
    (ordinary_typing_skeleton_full hExportA hbndA hobsA hstepsA)

/-- **Model-free, channel-7-free `IxVM.Consistency.CircuitComposed.{u}`** over
`Decl.Uniform.Inv` (`UniformEnvInv` / `OrdinaryFacts`) with `OrdinaryTypingStepsFull`
(passing `Bounded`, `CallObservedIn`, seed `TopWalkCallIn`, `OrdinaryFacts`, and `StoresAgree R E₀`). -/
theorem ordinary_circuitComposed_full
    {Run : List (Call F) → _root_.Address → RoleTable → Ixon.Env → (Nat → Ixon.Env) → Prop}
    (bindingClaimExport : SourceSoundBounded (OrdinaryBindingExport Run))
    (basisGroups : ∀ calls, OrdinaryBasisBase.{u} Run calls)
    (groupClosures : ∀ calls, OrdinaryClosureChain Run calls)
    (groupSteps : ∀ calls, OrdinaryGroupStep.{u} Run calls)
    (typingSteps : ∀ calls, OrdinaryTypingStepsFull.{u} calls) :
    CircuitComposed.{u} := by
  unfold CircuitComposed
  refine circuitSound_of_bounded circuitToSource ?_
  intro dB valueB heapB callsB evB hbB
  show CircuitSound fun callsA dA => ComposedSpec.{u} callsA callsB dA dB
  refine circuitSound_of_bounded circuitToSource ?_
  intro dA valueA heapA callsA evA hbA
  show ComposedSpec.{u} callsA callsB dA dB
  exact ordinary_composed_skeleton_full
    (bindingClaimExport dB valueB heapB callsB evB hbB)
    (basisGroups callsB)
    (groupClosures callsB)
    (groupSteps callsB)
    (ordinaryExportWithCalls_source dA valueA heapA callsA evA hbA)
    hbA (fun _ hcl => evA.call_observed hcl)
    (typingSteps callsA)

/-- **Model-free, channel-7-free `IxVM.Consistency.CircuitComposed.{u}`** over
`Decl.Uniform.Inv` (`UniformEnvInv` / `OrdinaryFacts`), joined through `circuitToSource`.

The typing claim export (`FamilyGraph.ordinaryExport_source`) is discharged unconditionally;
the remaining explicit hypotheses are the narrow binding-side and typing-side step interfaces. -/
theorem ordinary_circuitComposed
    {Run : List (Call F) → _root_.Address → RoleTable → Ixon.Env → (Nat → Ixon.Env) → Prop}
    (bindingClaimExport : SourceSoundBounded (OrdinaryBindingExport Run))
    (basisGroups : ∀ calls, OrdinaryBasisBase.{u} Run calls)
    (groupClosures : ∀ calls, OrdinaryClosureChain Run calls)
    (groupSteps : ∀ calls, OrdinaryGroupStep.{u} Run calls)
    (typingSteps : ∀ calls, OrdinaryTypingSteps.{u} calls) :
    CircuitComposed.{u} :=
  ordinary_circuitComposed_full bindingClaimExport basisGroups groupClosures groupSteps
    (fun calls _ _ b t seeds E₀ lim Top rank hOrd hG _ _ R envT hS _ _ => by
      obtain ⟨rank', fam, twin, hG', hFG, hUnit, hFam, hTwin, hTwinStored⟩ :=
        typingSteps calls b t seeds E₀ lim Top rank hOrd hG R envT hS
      exact ⟨Top, rank', fam, twin, fun _ h => h, hG', hFG, hUnit, hFam, hTwin, hTwinStored⟩)

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.UniformEnvInv.model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformInv_preserve_of_plainStep [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformInv_preserve_of_ordinaryFamilyStep [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformInv_preserve_of_ordinaryTwinStep [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_typing_skeleton_core [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_typing_skeleton_full [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_typing_skeleton [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_fold_groups [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_binding_skeleton [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_composed_skeleton_full [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_composed_skeleton [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_circuitComposed_full [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_circuitComposed [propext, Classical.choice, Quot.sound]
