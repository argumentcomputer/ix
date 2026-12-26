import IxVM_A_Refinement.Assembly.FoldClauseSteps
import IxVM_A_Refinement.Assembly.NativeBlockLoads
import IxVM_A_Refinement.Assembly.NativeBlockNewFacts
import IxVM_A_Refinement.Assembly.NativeBlockStage
import IxVM_A_Refinement.Assembly.NativeBlockInv
import IxVM_A_Refinement.Assembly.TypingRecLateStored
import IxVM_A_Refinement.Assembly.ModeledStructRecScan
import IxVM_A_Refinement.Assembly.FamilyArm
import IxVM_A_Refinement.Assembly.PointUseSites
import IxVM_A_Refinement.Assembly.PointRecord
import IxVM_A_Refinement.Assembly.TypingBasisProj
import IxVM_A_Refinement.StatementRel.LoadedReadsCanonInd
import IxVM_A_Refinement.StatementRel.LoadedReadsCanonCtor
import IxVM_A_Refinement.StatementRel.LoadedReadsCanonRec

/-! # Store, load, companion, and fold-clause steps for modeled inductive and recursor blocks

Provides the model-independent half of both checked-route modeled steps:

1. **Shared invariants**:
   - `etaStable_append_noEta`: η stability across any extension whose new inductives have `caps.eta = false`.
   - `auxRootSynced_append_base_or_proj`: root synchronization when every new constant sits at a base
     key or at `projTableName T` for a base key `T` stored in the new environment.
   - `ModeledRecCompanionFacts`, `coreCompanions_append_recs`, `coreCompanions_append_noRec`:
     preservation of `Decl.CoreCompanions` across appended blocks with or without new recursors.
   - `canonRules_k_false`, `multi_not_zero_core`.
2. **Modeled inductive blocks** (`.indInfo` with `caps.eta = false`, `.ctorInfo`, and optional
   `off = 1` never-zero `.projInfo` tables):
   - `ModeledBlockProjEntry`, `ModeledBlockLoadCtx`, `ModeledBlockLoadCtx.newLoads`: proves all
     14 fields of `NewLoads` at `appCtx C new` directly from `ModeledAt`, `modeled_proj_eligible`,
     `ModeledUnitFree`, `ModeledStructRecScan`, and canonical loads.
   - `FoldClauseWith.modeledBlockStep`: keeps `FoldClauseWith` at the same registry `Reg` from the
     model extension, `StoreInv`, `StrongEnvProps`, `LvClauses`, and `NewLoads`.
3. **Modeled recursor blocks** (`.recInfo` constants only, `rc.k = false`):
   - `ModeledRecMemberLoaded`, `ModeledRecsLoadCtx`, `ModeledRecsLoadCtx.newLoads`: proves all
     14 fields of `NewLoads` (13 vacuous + `getCI` via `get_ci_rprj_canon` and `ciRep_recr_rules`).
   - `FoldClauseWith.modeledRecsStep`: keeps `FoldClauseWith` at the same registry `Reg` from the
     model extension, `StoreInv`, `RecShape`, `LvClauses`, `ModeledRecCompanionFacts`, and `NewLoads`.
-/

universe u

set_option linter.unusedVariables false

namespace IxVM.Refinement.Typing

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Consistency
open Ix.Kernel (ConstantInfo ConstantVal IndCaps Key RecRule ProjTable Env EnvExt)
open Ix.Kernel.Semantics (NativeFam)
open Ix.Kernel.Model (EnvModelN StoreArR)
open Ix.Kernel.Model.Uniform (EnvModelNU)

/-! ## Section 1: Shared list, environment, and companion helpers -/

theorem lforall₂_and_mem_ms {α β : Type} {R : α → β → Prop} {Q : β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ b ∈ l', Q b) →
      List.Forall₂ (fun a b => R a b ∧ Q b) l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons hr ht, hQ =>
    .cons ⟨hr, hQ _ (List.mem_cons.mpr (Or.inl rfl))⟩
      (lforall₂_and_mem_ms ht fun b hb => hQ b (List.mem_cons.mpr (Or.inr hb)))

theorem lforall₂_mono_ms {α β : Type} {R S : α → β → Prop} (H : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → List.Forall₂ S l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons hr hs => .cons (H _ _ hr) (lforall₂_mono_ms H hs)

/-- Every rule emitted by `LoadedReads.canonRules` with `kFlag = false` carries `k = false`. -/
theorem canonRules_k_false {src : Ixon.Constant} {ps : List Ix.Kernel.LevelParam} {cParams : Nat} :
    ∀ {root : F} {rus : List Ixon.RecursorRule} {rules₀ rls : List (RecRule .anon)},
      LoadedReads.canonRules src ps false cParams root rus rules₀ = some rls →
      ∀ rl ∈ rls, rl.k = false
  | _, [], [], rls, h => by
    simp only [LoadedReads.canonRules, Option.some.injEq] at h
    subst h
    intro _ hm
    exact nomatch hm
  | _, [], _ :: _, _, h => by simp [LoadedReads.canonRules] at h
  | _, _ :: _, [], _, h => by simp [LoadedReads.canonRules] at h
  | root, ru :: rus, rl₀ :: rules₀, rls, h => by
    simp only [LoadedReads.canonRules, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rhs', _, rest, hrest, rfl⟩ := h
    intro rl hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · rfl
    · exact canonRules_k_false hrest rl hm'

/-- At a block of two or more inductives no good run answers `block_is_multi = 0`. -/
theorem multi_not_zero_core {C : Core.Ctx} (core : Core.ScopedCoreFacts (Core.Ctx.stored C))
    {B : _root_.Address} (hm : MultiAt C.E B) {bq : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {bb : Bytes.Address}
    (ev : ObsFn Core.W "KernelModeled::block_is_multi" [bq] h (.field 0) h' cs)
    (hnc : ¬ View.HashedCollision { env := C.E } [] cs) (hbd : Bounded cs)
    (hrep : Bytes.RepAddressRef Core.addrTy h bb bq) (hB : Core.ixAddr bb = B) : False := by
  obtain ⟨cb, ms, hrec, hms, h2⟩ := hm
  have hspec := Core.Registry.spec _ (Core.scoped_steps _ core) _ _ _ _ _ _ ev
    (.callees .block_is_multi) rfl
  have h1 := ((hspec bq bb rfl ⟨hnc, hbd, fun _ _ => trivial⟩ hrep).2 cb
    (by rw [hB]; exact hrec)).2 ⟨ms, hms, h2⟩
  exact absurd (Value.field.inj h1) (by decide)

/-- η stability is preserved across any extension `env → ⟨new ++ env.consts⟩` in which every
newly added inductive has `caps.eta = false`. -/
theorem etaStable_append_noEta {env : Env .anon} {new : List (ConstantInfo .anon)}
    (hS : Decl.EtaStable env) (hC : Decl.EtaCtorStored env)
    (hext : EnvExt env ⟨new ++ env.consts⟩)
    (hnoEta : ∀ ci ∈ new, ∀ cv caps, ci = .indInfo cv caps → caps.eta = false) :
    Decl.EtaStable ⟨new ++ env.consts⟩ := by
  intro T kc cvT cvc caps nP nF hT heta hkc hCt env' hext'
  have hT₀ : env.find? T = some (.indInfo cvT caps) := by
    rcases find?_append_cases new hT with hm | ho
    · rw [hnoEta _ hm cvT caps rfl] at heta
      exact nomatch heta
    · exact ho
  have hkc₀ : env.find? kc = some (.ctorInfo cvc nP nF) := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hC T cvT caps kc hT₀ heta hkc)
    exact hx.trans ((hext.find hx).symm.trans hCt)
  exact hS T kc cvT cvc caps nP nF hT₀ heta hkc hkc₀ env' (hext.trans hext')

/-- `NewSat env ⟨new ++ env.consts⟩ Q` whenever every `ci ∈ new` satisfies `Q`. -/
theorem newSat_append {env : Env .anon} {new : List (ConstantInfo .anon)}
    {Q : ConstantInfo .anon → Prop} (hQ : ∀ ci ∈ new, Q ci) :
    Ix.Kernel.Model.NewSat env ⟨new ++ env.consts⟩ Q := by
  intro k ci hf
  rcases find?_append_cases new hf with hm | ho
  · exact Or.inr (hQ ci hm)
  · exact Or.inl ho

/-- `AuxRootSynced` is preserved when every new constant sits either at a base key or at
`projTableName T` for a base key `T` stored in the new environment. -/
theorem auxRootSynced_append_base_or_proj {env : Env .anon} {new : List (ConstantInfo .anon)}
    (haux : Decl.AuxRootSynced env) (hext : EnvExt env ⟨new ++ env.consts⟩)
    (hroots : ∀ ci ∈ new,
      Decl.isBaseKey ci.name = true ∨
      ∃ T, ci.name = Ix.Kernel.projTableName T ∧ Decl.isBaseKey T = true ∧
        ∃ ciT, (⟨new ++ env.consts⟩ : Env .anon).find? T = some ciT) :
    Decl.AuxRootSynced ⟨new ++ env.consts⟩ := by
  intro k hsome
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hsome
  rcases find?_append_cases new hf with hm | ho
  · have hkn : ci.name = k := Core.WhnfAux.name_of_find hf
    rcases hroots ci hm with hbase | ⟨T, hT, hTbase, ciT, hfindT⟩
    · rw [← hkn, Decl.base_of_isBaseKey hbase, hkn, hf]
      rfl
    · have hkbase : k.base = T := by
        rw [← hkn, hT]
        exact Decl.base_of_isBaseKey hTbase
      rw [hkbase, hfindT]
      rfl
  · have h0 := haux k (by rw [ho]; rfl)
    obtain ⟨ci₀, hfind₀⟩ := Option.isSome_iff_exists.mp h0
    rw [hext.find hfind₀]
    rfl

/-- What each newly stored recursor owes `Decl.CoreCompanions` at the new environment:
major-premise record, distinct constructor-projection rules, plain rule major shape, and either
constructor-head alignment or `RecNotKAt`. -/
structure ModeledRecCompanionFacts (c : Core.Ctx) (cv : ConstantVal .anon) (mI rP : Nat)
    (rls : List (RecRule .anon)) : Prop where
  major : ∀ (p : _root_.Address) (us : List Core.KLevel), rls ≠ [] →
    (Core.piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
    ∃ cm, Ix.Cert.recordAt c.E p = some cm
  rules : (rls.map (·.ctor)).Nodup ∧
    ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj)
      (us : List Core.KLevel),
      (Core.piDomAt mI cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
      Ix.Cert.recordAt c.E p = some cm → cm.info = .iPrj ip →
      ∀ j rl, rls[j]? = some rl → rl.ctor = c.κ (Core.cprjAddr ip.block ip.idx.toNat j)
  plain : ∀ (rl : RecRule .anon) (cvj : ConstantVal .anon) (nP nF : Nat), rl ∈ rls →
    rl.fire = .plain → c.env.find? rl.ctor = some (.ctorInfo cvj nP nF) →
    ∃ D T, Core.piDomAt mI cv.type = some D ∧
      D.getAppFn = .const T (cvj.levelParams.map .param) ∧
      D.getAppArgs.take nP = (List.range nP).map (fun i => .bvar (mI - 1 - i)) ∧
      D.getAppArgs.drop nP = (List.range (mI - rP)).map fun i => .bvar (mI - rP - 1 - i)
  headOrNotK :
    (∀ rl cvj nP nF T us, rl ∈ rls →
      c.env.find? rl.ctor = some (.ctorInfo cvj nP nF) →
      (Core.piDomAt mI cv.type).map (·.getAppFn) = some (.const T us) →
      ∃ tus, (Ix.Kernel.Expr.piResult cvj.type).getAppFn = .const T tus) ∨
    Core.RecNotKAt c.E cv.name

/-- Preservation of `Decl.CoreCompanions` across `env → ⟨new ++ env.consts⟩`, given
`ModeledRecCompanionFacts` for every `.recInfo` in `new`. -/
theorem coreCompanions_append_recs {c : Core.Ctx} (h : Decl.CoreCompanions c)
    (hstore : Ix.Kernel.Open.StoreInv c.env) {new : List (ConstantInfo .anon)}
    (hext : EnvExt c.env ⟨new ++ c.env.consts⟩)
    (hrec : ∀ cv mI rP rls, ConstantInfo.recInfo cv mI rP rls ∈ new →
      ModeledRecCompanionFacts ⟨c.E, ⟨new ++ c.env.consts⟩, c.t, c.lim⟩ cv mI rP rls) :
    Decl.CoreCompanions ⟨c.E, ⟨new ++ c.env.consts⟩, c.t, c.lim⟩ := by
  have oldRuleCtor : ∀ {k : Key .anon} {cv : ConstantVal .anon} {mI rP : Nat}
      {rls : List (RecRule .anon)} {rl : RecRule .anon}
      {cvj : ConstantVal .anon} {nP nF : Nat},
      c.env.find? k = some (.recInfo cv mI rP rls) → rl ∈ rls →
      (⟨new ++ c.env.consts⟩ : Env .anon).find? rl.ctor = some (.ctorInfo cvj nP nF) →
      c.env.find? rl.ctor = some (.ctorInfo cvj nP nF) := by
    intro k cv mI rP rls rl cvj nP nF hk hrl hc
    obtain ⟨-, cvj', nF', hc'⟩ := hstore.recRules_fire hk hrl
    exact hc'.trans ((hext.find hc').symm.trans hc)
  exact
    { natLit := fun h1 h2 h3 => hext.natLitSupported_mono (h.natLit h1 h2 h3)
      strLit := fun h1 => hext.strLitSupported_mono (h.strLit h1)
      natOps := fun r hr hm => hext.natOpStored_mono (h.natOps r hr hm)
      natAdd := fun h1 => hext.opt_mono (p := Ix.Kernel.Rules.natAddTyOk) (h.natAdd h1) rfl
      eqStored := fun h1 =>
        let ⟨ci', hci'⟩ := h.eqStored h1
        ⟨ci', hext.find hci'⟩
      primEqn := fun h1 => (h.primEqn h1).weaken hext
      quotBasis := fun h1 ci' hm => hext.find (h.quotBasis h1 ci' hm)
      recMajorRecord := by
        intro k cv mI rP rls p us hf hne hdom
        rcases find?_append_cases new hf with hm | hf'
        · exact (hrec cv mI rP rls hm).major p us hne hdom
        · exact h.recMajorRecord k cv mI rP rls p us hf' hne hdom
      recRulesNodupAndProj := by
        intro k cv mI rP rls hf
        rcases find?_append_cases new hf with hm | hf'
        · exact (hrec cv mI rP rls hm).rules
        · exact h.recRulesNodupAndProj k cv mI rP rls hf'
      recPlain := by
        intro k cv mI rP rls rl cvj nP nF hf hrl hfire hc
        rcases find?_append_cases new hf with hm | hf'
        · exact (hrec cv mI rP rls hm).plain rl cvj nP nF hrl hfire hc
        · exact h.recPlain k cv mI rP rls rl cvj nP nF hf' hrl hfire (oldRuleCtor hf' hrl hc)
      ruleCtorHead := by
        intro k cv mI rP rls hf
        have hkn : cv.name = k := Ix.Kernel.Semantics.Env.find?_name hf
        rcases find?_append_cases new hf with hm | hf'
        · exact (hrec cv mI rP rls hm).headOrNotK.imp id (fun hnk => hkn ▸ hnk)
        · exact (h.ruleCtorHead k cv mI rP rls hf').imp
            (fun hh rl cvj nP nF T us hrl hc hdom =>
              hh rl cvj nP nF T us hrl (oldRuleCtor hf' hrl hc) hdom)
            id }

/-- Preservation of `Decl.CoreCompanions` when `new` adds no `.recInfo`. -/
theorem coreCompanions_append_noRec {c : Core.Ctx} (h : Decl.CoreCompanions c)
    (hstore : Ix.Kernel.Open.StoreInv c.env) {new : List (ConstantInfo .anon)}
    (hext : EnvExt c.env ⟨new ++ c.env.consts⟩)
    (hnoRec : ∀ ci ∈ new, ∀ cv mI rP rls, ci ≠ .recInfo cv mI rP rls) :
    Decl.CoreCompanions ⟨c.E, ⟨new ++ c.env.consts⟩, c.t, c.lim⟩ :=
  coreCompanions_append_recs h hstore hext fun cv mI rP rls hm =>
    (hnoRec _ hm cv mI rP rls rfl).elim

/-! ## Section 2: Modeled inductive block load contract (`ModeledBlockLoadCtx`) -/

/-- Installed projection-table data for one eligible member `pos` of a modeled inductive block `B`. -/
structure ModeledBlockProjEntry (t : Ix.Kernel.RoleTable) (env₂ : Env .anon)
    (B : _root_.Address) (ms : Array Ixon.MutConst) (pos : Nat) : Prop where
  data : ∃ (ind : Ixon.Inductive) (ct : Ixon.Constructor)
      (cvC : ConstantVal .anon) (tbl : ProjTable .anon),
      ms[pos]? = some (.indc ind) ∧
      ind.ctors[0]? = some ct ∧
      ind.indices.toNat = 0 ∧
      ind.ctors.size = 1 ∧
      ct.params.toNat = ind.params.toNat ∧
      0 < ct.fields.toNat ∧
      env₂.find? (Core.keyOf t (Core.cprjAddr B pos 0)) =
        some (.ctorInfo cvC ind.params.toNat ct.fields.toNat) ∧
      env₂.find? (Ix.Kernel.projTableName (Core.keyOf t (Core.iprjAddr B pos))) =
        some (.projInfo tbl) ∧
      tbl.structName = Core.keyOf t (Core.iprjAddr B pos) ∧
      tbl.ctor = Core.keyOf t (Core.cprjAddr B pos 0) ∧
      tbl.numParams = ind.params.toNat ∧
      tbl.numFields = ct.fields.toNat ∧
      tbl.levelParams = cvC.levelParams ∧
      tbl.structSort.isNeverZero = true ∧
      (∀ f, f < ct.fields.toNat →
        env₂.findProj? tbl.structName f = some (tbl.entry f) ∧
        Ix.Kernel.TowerHead env₂ (tbl.entry f)) ∧
      Ix.Kernel.structProjBodies tbl.structName ind.params.toNat ct.fields.toNat cvC.type =
        some tbl.bodies ∧
      (∃ sorts : List Core.KLevel, sorts.length = ct.fields.toNat ∧
        tbl.guards = Ix.Kernel.structProjGuards cvC.type ind.params.toNat ct.fields.toNat sorts) ∧
      (∃ bs body, cvC.type.stripPis (ind.params.toNat + ct.fields.toNat) = some (bs, body) ∧
        ∀ bm ∈ bs, bm.2.pw = Ix.Kernel.Level.zeronessOf tbl.structSort) ∧
      Ix.Kernel.Expr.ctorTeleOk cvC.type (ind.params.toNat + ct.fields.toNat) = true

/-- Load-contract inputs for a checked modeled inductive block `cb` (members `ms`) at `A`
installing `new` (only `.indInfo`, `.ctorInfo`, and optional never-zero `.projInfo` tables). -/
structure ModeledBlockLoadCtx (C : Core.Ctx) (new : List (ConstantInfo .anon))
    (A : _root_.Address) (cb : Ixon.Constant) (ms : Array Ixon.MutConst) : Prop where
  wf : C.t.wf = true
  check : C.t.check = .ok ()
  decoded : Ingress.EnvDecoded C.E
  held : HashedBlockProjectionsHeld C.E
  muts : cb.info = .muts ms
  ms_u64 : ms.size < UInt64.size
  indcs : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind
  members : ∀ i m, ms[i]? = some m →
    recordOf C.E (IxVM.V05.memberAddr A i m) = some (memberProjection A i m)
  ctors : ∀ i ind j, ms[i]? = some (.indc ind) → j < ind.ctors.size →
    recordOf C.E (IxVM.V05.ctorAddr A i j) = some (constructorProjection A i j)
  record : recordOf C.E A = some cb
  route : ModeledAt C.E A
  routeTrue : Route.blockRoute C.E A = some true
  newName : ∀ cn ∈ new,
    (∃ x, ConstAddrOf A cb x ∧ cn.name = Core.keyOf C.t x) ∨
    (∃ tbl, cn = .projInfo tbl ∧ ∃ pos < ms.size,
      tbl.structName = Core.keyOf C.t (Core.iprjAddr A pos) ∧
      tbl.structSort.isNeverZero = true)
  found : ∀ x, ConstAddrOf A cb x →
    ∃ ci, (appCtx C new).env.find? (Core.keyOf C.t x) = some ci
  ctorAt : ∀ i ind, ms[i]? = some (.indc ind) → Core.HashedBlockAt C.E A →
    ∀ (j : Nat) (cv : ConstantVal .anon) (nP nF : Nat),
      (appCtx C new).env.find? ((appCtx C new).stored.κ (Core.cprjAddr A i j)) =
        some (.ctorInfo cv nP nF) →
      ConstantInfo.ctorInfo cv nP nF ∈ new
  projEligible : ∀ {pos : Nat} {b₂ : Bytes.Address} {bp₂ : SourceValue F}
      {h₂ h₂' : Heap F} {cs₂ : List (Call F)},
    pos < ms.size →
    Bytes.RepAddressRef Core.addrTy h₂ b₂ bp₂ → Core.ixAddr b₂ = A →
    ¬ View.HashedCollision { env := C.E } [] cs₂ → Bounded cs₂ →
    ObsFn Core.W "KernelModeled::modeled_proj_eligible"
      [bp₂, .field (pos : F)] h₂ (.field 1) h₂' cs₂ →
    ModeledBlockProjEntry C.t (appCtx C new).env A ms pos
  unitFree : ∀ ind, ms = #[.indc ind] → ind.indices.toNat = 0 → ind.ctors.size = 1 →
    ∀ ct, ind.ctors[0]? = some ct → ct.fields.toNat ≠ 0
  ctorCounts : ∀ ind ct, ms = #[.indc ind] → ind.ctors[0]? = some ct → ∀ ci,
    (appCtx C new).env.find? (Core.keyOf C.t (Core.cprjAddr A 0 0)) = some ci →
    ∃ cv, ci = .ctorInfo cv ct.params.toNat ct.fields.toNat
  ctorTrees : ∀ ind, ms = #[.indc ind] → ∀ j < ind.ctors.size,
    ∃ (ct : Ixon.Constructor) (T Bd : Route.ScanTree),
      ind.ctors[j]? = some ct ∧ ct.params.toNat = ind.params.toNat ∧
      Route.ExprTree cb.refs.toList
        (Ingress.blockRecurAddrs A (#[.indc ind] : Array Ixon.MutConst).toList)
        cb.sharing.toList 4294967295 ct.typ T ∧
      T.peel (ct.params.toNat + ct.fields.toNat) = some Bd ∧ (∃ a, Bd.head = .const a) ∧
      Bd.args.length = ct.params.toNat + ind.indices.toNat ∧
      ∀ k < ct.params.toNat, Bd.args[k]? = some .atom
  core : Core.ScopedCoreFacts (Core.Ctx.stored C)
  used : Decl.UsedRefsStored C.t (appCtx C new).env cb
  indForm : ∀ i ind, i < UInt64.size → ms[i]? = some (.indc ind) →
    ∃ (ty₀ ty' : Ix.Kernel.Expr .anon) (caps : IndCaps .anon),
      (exprReader C.t (fun x => C.E.blobs.get? x) cb id (blockSelf C.t A ms)).read ind.typ =
        .ok ty₀ ∧
      ty₀.looseBVarsBounded 0 = true ∧
      ty₀.allLevelParamsDefined (List.range ind.lvls.toNat) = true ∧
      LoadedReads.canonAnn cb (List.range ind.lvls.toNat)
        ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ ty₀ = some ty' ∧
      (appCtx C new).env.find? (Core.keyOf C.t (Core.iprjAddr A i)) =
        some (.indInfo ⟨Core.keyOf C.t (Core.iprjAddr A i), List.range ind.lvls.toNat, ty'⟩ caps)
  ctorForm : ∀ i ind j ct, i < UInt64.size → j < UInt64.size → ms[i]? = some (.indc ind) →
    ind.ctors[j]? = some ct → ct.cidx.toNat = j ∧
    ∃ (ty₀ ty' : Ix.Kernel.Expr .anon),
      (exprReader C.t (fun x => C.E.blobs.get? x) cb id (blockSelf C.t A ms)).read ct.typ =
        .ok ty₀ ∧
      ty₀.looseBVarsBounded 0 = true ∧
      ty₀.allLevelParamsDefined (List.range ct.lvls.toNat) = true ∧
      LoadedReads.canonAnn cb (List.range ct.lvls.toNat)
        (((Ingress.mutsRootOffset ms.toList i : Nat) : F) + 1 + ((j : Nat) : F)) ct.typ ty₀ =
        some ty' ∧
      (appCtx C new).env.find? (Core.keyOf C.t (Core.cprjAddr A i j)) =
        some (.ctorInfo ⟨Core.keyOf C.t (Core.cprjAddr A i j), List.range ct.lvls.toNat, ty'⟩
          ct.params.toNat ct.fields.toNat)

section BlockLoad

variable {C : Core.Ctx} {new : List (ConstantInfo .anon)} {A : _root_.Address}
  {cb : Ixon.Constant} {ms : Array Ixon.MutConst}

private theorem ModeledBlockLoadCtx.recordOf_at (hL : ModeledBlockLoadCtx C new A cb ms)
    {x : _root_.Address} (hx : ConstAddrOf A cb x) :
    ∃ cm, recordOf C.E x = some cm ∧
      ((∃ i ind, ms[i]? = some (.indc ind) ∧ x = Core.iprjAddr A i ∧
          cm.info = .iPrj ⟨i.toUInt64, A⟩) ∨
        (∃ i ind j, ms[i]? = some (.indc ind) ∧ j < ind.ctors.size ∧ x = Core.cprjAddr A i j ∧
          cm.info = .cPrj ⟨i.toUInt64, j.toUInt64, A⟩)) := by
  rcases hx with ⟨-, hs⟩ | ⟨ms', i, m, hinfo', hget, hxm | ⟨ind, j, hind, hj, hxc⟩⟩
  · exact (standalone_not_block hs ⟨ms, hL.muts⟩).elim
  · have e : ms' = ms := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.muts)
    rw [e] at hget
    obtain ⟨ind, rfl⟩ := hL.indcs m (by simpa using Array.mem_of_getElem? hget)
    exact ⟨_, hxm ▸ hL.members i _ hget, Or.inl ⟨i, ind, hget, hxm, rfl⟩⟩
  · have e : ms' = ms := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.muts)
    rw [e, hind] at hget
    exact ⟨_, hxc ▸ hL.ctors i ind j hget hj, Or.inr ⟨i, ind, j, hget, hj, hxc, rfl⟩⟩

private theorem ModeledBlockLoadCtx.kappa_eq (hL : ModeledBlockLoadCtx C new A cb ms)
    {y x : _root_.Address} (hk : (appCtx C new).stored.κ y = Core.keyOf C.t x) : y = x := by
  have h1 : (appCtx C new).stored.κ y = Core.keyOf C.t y :=
    (appCtx C new).stored.key_eq (a := y) (by rw [hk]; exact Core.Resolved.ne)
  exact Core.keyOf_inj hL.wf (h1.symm.trans hk)

private theorem ModeledBlockLoadCtx.member_name (hL : ModeledBlockLoadCtx C new A cb ms)
    {cn : ConstantInfo .anon} (hm : cn ∈ new) (hnp : ∀ tbl, cn ≠ .projInfo tbl) :
    ∃ x, ConstAddrOf A cb x ∧ cn.name = Core.keyOf C.t x := by
  rcases hL.newName cn hm with h | ⟨tbl, he, -⟩
  · exact h
  · exact (hnp tbl he).elim

private theorem ModeledBlockLoadCtx.iprj_block_idx (hL : ModeledBlockLoadCtx C new A cb ms)
    {b : _root_.Address} (hbh : Core.HashedBlockAt C.E b) {i : Nat} {x : _root_.Address}
    (hx : ConstAddrOf A cb x) (hy : Core.iprjAddr b i = x) :
    b = A ∧ ∃ (i' : Nat) (ind : Ixon.Inductive), ms[i']? = some (.indc ind) ∧
      i.toUInt64 = i'.toUInt64 := by
  obtain ⟨cm, hrec, hk⟩ := hL.recordOf_at hx
  have hrec' : Ix.Cert.recordAt C.E (Core.iprjAddr b i) = some cm := by
    rw [hy]
    exact recordAt_of_recordOf hL.decoded hrec
  have hinfo := (hL.held b hbh).1 i cm hrec'
  rcases hk with ⟨i', ind, hget, -, h'⟩ | ⟨_, _, _, -, -, -, h'⟩
  · rw [h'] at hinfo
    have hp := Ixon.ConstantInfo.iPrj.inj hinfo
    exact ⟨(congrArg Ixon.InductiveProj.block hp).symm, i', ind, hget,
      (congrArg Ixon.InductiveProj.idx hp).symm⟩
  · rw [h'] at hinfo
    exact nomatch hinfo

private theorem ModeledBlockLoadCtx.cprj_block (hL : ModeledBlockLoadCtx C new A cb ms)
    {b : _root_.Address} (hbh : Core.HashedBlockAt C.E b) {i j : Nat} {x : _root_.Address}
    (hx : ConstAddrOf A cb x) (hy : Core.cprjAddr b i j = x) :
    b = A ∧ ∃ (i' : Nat) (ind : Ixon.Inductive), ms[i']? = some (.indc ind) ∧
      i.toUInt64 = i'.toUInt64 := by
  obtain ⟨cm, hrec, hk⟩ := hL.recordOf_at hx
  have hrec' : Ix.Cert.recordAt C.E (Core.cprjAddr b i j) = some cm := by
    rw [hy]
    exact recordAt_of_recordOf hL.decoded hrec
  have hinfo := (hL.held b hbh).2 i j cm hrec'
  rcases hk with ⟨_, _, -, -, h'⟩ | ⟨i', ind, j', hget, -, -, h'⟩
  · rw [h'] at hinfo
    exact nomatch hinfo
  · rw [h'] at hinfo
    have hp := Ixon.ConstantInfo.cPrj.inj hinfo
    exact ⟨(congrArg Ixon.ConstructorProj.block hp).symm, i', ind, hget,
      (congrArg Ixon.ConstructorProj.idx hp).symm⟩

private theorem ModeledBlockLoadCtx.famNew_block (hL : ModeledBlockLoadCtx C new A cb ms)
    {b : _root_.Address} (hbh : Core.HashedBlockAt C.E b) {i : Nat}
    (hfam : FamNew (appCtx C new).stored new b i) : b = A := by
  rcases hfam with ⟨cv, caps, hf, hm⟩ | ⟨j, cv, nP, nF, hf, hm⟩
  · obtain ⟨x, hx, hname⟩ := hL.member_name hm (fun _ h => nomatch h)
    have hn : cv.name = (appCtx C new).stored.κ (Core.iprjAddr b i) := Core.WhnfAux.name_of_find hf
    exact (hL.iprj_block_idx hbh hx (hL.kappa_eq (hn.symm.trans hname))).1
  · obtain ⟨x, hx, hname⟩ := hL.member_name hm (fun _ h => nomatch h)
    have hn : cv.name = (appCtx C new).stored.κ (Core.cprjAddr b i j) :=
      Core.WhnfAux.name_of_find hf
    exact (hL.cprj_block hbh hx (hL.kappa_eq (hn.symm.trans hname))).1

private theorem ModeledBlockLoadCtx.block_eq (hL : ModeledBlockLoadCtx C new A cb ms)
    {cs : List (Call F)} (hnc : ¬ View.HashedCollision { env := C.E } [] cs)
    {blkBytes : ByteArray} (hh : Hashed cs blkBytes) (ha : IxVM.V05.blake3 blkBytes = A)
    {cb' : Ixon.Constant} (hex : IxVM.V05.Ixon.deConstantExact blkBytes = .ok cb') : cb' = cb := by
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hL.record
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc blkBytes hh ha
  rw [hbB, hdecB] at hex
  exact (Except.ok.inj hex).symm

private theorem ModeledBlockLoadCtx.blockStored (hL : ModeledBlockLoadCtx C new A cb ms) :
    LoadedReads.BlockStored C.t (appCtx C new).env A ms := by
  intro y hy
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
  obtain ⟨m, hm, hye⟩ := LoadedReads.blockRecurAddrs_get hk
  exact hL.found y (Or.inr ⟨ms, k, m, hL.muts, hm, Or.inl hye⟩)

private theorem ModeledBlockLoadCtx.one_of_few (hL : ModeledBlockLoadCtx C new A cb ms)
    (hfew : Core.FewInductives (appCtx C new) A) {i' : Nat} {ind : Ixon.Inductive}
    (hget : ms[i']? = some (.indc ind)) : ms = #[.indc ind] := by
  have hle := hfew cb ms (recordAt_of_recordOf hL.decoded hL.record) hL.muts
  have hf : ms.toList.filter Core.isIndc = ms.toList := by
    apply List.filter_eq_self.mpr
    intro m hm
    obtain ⟨ind', rfl⟩ := hL.indcs m hm
    rfl
  rw [hf, Array.length_toList] at hle
  have hlt : i' < ms.size := (Array.getElem?_eq_some_iff.mp hget).1
  obtain ⟨m, hm⟩ := Claim.array_of_size_one ms (by omega)
  subst hm
  have hi : i' = 0 := by have h1 : i' < 1 := hlt; omega
  subst hi
  have e : m = .indc ind := by simpa using hget
  rw [e]

private theorem ModeledBlockLoadCtx.member_of_load (hL : ModeledBlockLoadCtx C new A cb ms)
    {ap ptr : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {a b : Bytes.Address}
    {nl ty np ni nc u blk : SourceValue F} {i : F}
    (ev : ObsFn Core.W "Ingress::get_ci" [ap] h ptr h' cs) (good : Core.Good (appCtx C new) cs)
    (ha : Bytes.RepAddressRef Core.addrTy h a ap)
    (hld : loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
      [nl, ty, np, ni, nc, u, blk, .field i]))
    (hb : Bytes.RepAddressRef Core.addrTy h' b blk)
    (hnew : (∃ cvT caps, (appCtx C new).env.find? ((appCtx C new).stored.κ (Core.ixAddr a)) =
        some (.indInfo cvT caps) ∧ ConstantInfo.indInfo cvT caps ∈ new) ∨
      (∃ cvC nPc nF, (appCtx C new).env.find? ((appCtx C new).stored.κ
        (Core.cprjAddr (Core.ixAddr b) (ZMod.val i) 0)) = some (.ctorInfo cvC nPc nF) ∧
        ConstantInfo.ctorInfo cvC nPc nF ∈ new))
    (hfew : Core.FewInductives (appCtx C new) (Core.ixAddr b)) :
    Core.ixAddr b = A ∧ ZMod.val i = 0 ∧
      ∃ ind, ms = #[.indc ind] ∧ Core.ixAddr a = Core.iprjAddr A 0 := by
  have hx := get_ci_induct_addr ev good.2 ha hld hb
  have hbh := Ingress.hashedBlockAt_of_get_ci_induct good ev ha hld hb
  obtain ⟨hbA, i', ind, hget, hidx⟩ : Core.ixAddr b = A ∧ ∃ (i' : Nat) (ind : Ixon.Inductive),
      ms[i']? = some (.indc ind) ∧ (ZMod.val i).toUInt64 = i'.toUInt64 := by
    rcases hnew with ⟨cvT, caps, hfT, hm⟩ | ⟨cvC, nPc, nF, hfC, hm⟩
    · obtain ⟨x, hx', hname⟩ := hL.member_name hm (fun _ h => nomatch h)
      have hn : cvT.name = (appCtx C new).stored.κ (Core.ixAddr a) := Core.WhnfAux.name_of_find hfT
      exact hL.iprj_block_idx hbh hx' (hx.symm.trans (hL.kappa_eq (hn.symm.trans hname)))
    · obtain ⟨x, hx', hname⟩ := hL.member_name hm (fun _ h => nomatch h)
      have hn : cvC.name =
          (appCtx C new).stored.κ (Core.cprjAddr (Core.ixAddr b) (ZMod.val i) 0) :=
        Core.WhnfAux.name_of_find hfC
      exact hL.cprj_block hbh hx' (hL.kappa_eq (hn.symm.trans hname))
  rw [hbA] at hfew
  have hms := hL.one_of_few hfew hget
  have hi0 : i' = 0 := by
    rw [hms] at hget
    have h1 : i' < 1 := (Array.getElem?_eq_some_iff.mp hget).1
    omega
  subst hi0
  have hval : ZMod.val i = 0 := toUInt64_zero_of_lt (val_lt_uint64 i) hidx
  exact ⟨hbA, hval, ind, hms, by rw [hx, hbA, hval]⟩

private theorem ModeledBlockLoadCtx.member_counts (hL : ModeledBlockLoadCtx C new A cb ms)
    {ind : Ixon.Inductive} (hms : ms = #[.indc ind])
    {ap ptr : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {a : Bytes.Address}
    {nl ty u blk : SourceValue F} {p m n i : F}
    (ev : ObsFn Core.W "Ingress::get_ci" [ap] h ptr h' cs) (good : Core.Good (appCtx C new) cs)
    (ha : Bytes.RepAddressRef Core.addrTy h a ap)
    (hld : loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
      [nl, ty, .field p, .field m, .field n, u, blk, .field i]))
    (hxa : Core.ixAddr a = Core.iprjAddr A 0) :
    ZMod.val m = ind.indices.toNat ∧ ZMod.val n = ind.ctors.size := by
  subst hms
  obtain ⟨tyPtr, blkPtr, hld₀, -, hi56, hc56⟩ := former_get_ci_value (E := C.E) good.1 good.2 ha
    ev (by rw [hxa]; exact hL.members 0 (.indc ind) rfl) hL.record hL.muts
  rw [hld₀] at hld
  have hv := Except.ok.inj hld
  injection hv with _ _ hargs
  injection hargs with _ hargs; injection hargs with _ hargs
  injection hargs with _ hargs; injection hargs with hni hargs
  injection hargs with hnc _
  exact ⟨field_count_eq hi56 hni, field_count_eq hc56 hnc⟩

private theorem ModeledBlockLoadCtx.proj_allowed_at_elim (hL : ModeledBlockLoadCtx C new A cb ms)
    {bp : SourceValue F} {i : F} {h h' : Heap F} {cs : List (Call F)} {b : Bytes.Address}
    (ev : ObsFn Core.W "KernelModeled::proj_allowed_at" [bp, .field i] h (.field 1) h' cs)
    (good : Core.Good (appCtx C new) cs) (hb : Bytes.RepAddressRef Core.addrTy h b bp)
    (hbA : Core.ixAddr b = A) (hi_lt : ZMod.val i < ms.size) :
    ModeledBlockProjEntry C.t (appCtx C new).env A ms (ZMod.val i) := by
  cases Obs.«KernelModeled::proj_allowed_at».obs ev with
  | n0 m_r cs_r ev_mod _ _ hc =>
    have hg' : Core.Good (appCtx C new) cs_r := good.sub fun cl hcl => by simp [hc, hcl]
    exact absurd (show NativeAt C.E A from ⟨bp, h, m_r, cs_r, b, ev_mod, hg'.1, hg'.2, hb, hbA⟩)
      hL.route
  | other _ m_r _ cs_e ev_mod _ ev_elig hc =>
    have hg_e : Core.Good (appCtx C new) cs_e := good.sub fun cl hcl => by simp [hc, hcl]
    have hb_m : Bytes.RepAddressRef Core.addrTy m_r b bp :=
      Bytes.repAddressRef_heapMono₂ Core.addrTy ev_mod.heap_extends hb
    exact hL.projEligible hi_lt hb_m hbA hg_e.1 hg_e.2 (by rwa [ZMod.natCast_zmod_val])

private theorem ModeledBlockLoadCtx.cprj_addr_eq_zero (hL : ModeledBlockLoadCtx C new A cb ms)
    (hbh : Core.HashedBlockAt C.E A) {pos j : Nat} {ind : Ixon.Inductive}
    {cvC : ConstantVal .anon} {nP nF : Nat}
    (hpos : pos < ms.size) (hmem : ms[pos]? = some (.indc ind)) (hnc1 : ind.ctors.size = 1)
    (hf : (appCtx C new).env.find? ((appCtx C new).stored.κ (Core.cprjAddr A pos j)) =
      some (.ctorInfo cvC nP nF)) :
    Core.cprjAddr A pos j = Core.cprjAddr A pos 0 := by
  have hm := hL.ctorAt pos ind hmem hbh j cvC nP nF hf
  obtain ⟨x, hx, hname⟩ := hL.member_name hm (fun _ h => nomatch h)
  have hn : cvC.name = (appCtx C new).stored.κ (Core.cprjAddr A pos j) :=
    Core.WhnfAux.name_of_find hf
  have hxy : Core.cprjAddr A pos j = x := hL.kappa_eq (hn.symm.trans hname)
  obtain ⟨cm, hrec, hk⟩ := hL.recordOf_at hx
  have hinfo := (hL.held A hbh).2 pos j cm (by rw [hxy]; exact recordAt_of_recordOf hL.decoded hrec)
  rcases hk with ⟨_, _, -, -, h'⟩ | ⟨i', ind', j', hget', hj', hxeq, h'⟩
  · rw [h'] at hinfo; exact nomatch hinfo
  · rw [h'] at hinfo
    have hp := Ixon.ConstantInfo.cPrj.inj hinfo
    have hidx : pos.toUInt64 = i'.toUInt64 := (congrArg Ixon.ConstructorProj.idx hp).symm
    have hi'_lt : i' < ms.size := (Array.getElem?_eq_some_iff.mp hget').1
    have hpi : pos = i' := by
      have h1 := toNat_toUInt64_of_lt (Nat.lt_trans hpos hL.ms_u64)
      have h2 := toNat_toUInt64_of_lt (Nat.lt_trans hi'_lt hL.ms_u64)
      rw [← h1, ← h2, hidx]
    subst hpi
    have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hget'.symm.trans hmem))
    subst hind_eq
    have hj0 : j' = 0 := by omega
    subst hj0
    exact hxy.trans hxeq

private theorem ModeledBlockLoadCtx.table_at_eligible (hL : ModeledBlockLoadCtx C new A cb ms)
    {b : Bytes.Address} {i : F} {j : Nat} {cvC : ConstantVal .anon} {nP nF : Nat}
    (hbA : Core.ixAddr b = A) (hbh : Core.HashedBlockAt C.E A)
    (hi_lt : ZMod.val i < ms.size)
    (hentry : ModeledBlockProjEntry C.t (appCtx C new).env A ms (ZMod.val i))
    (hctor : (appCtx C new).env.find? ((appCtx C new).stored.κ
      (Core.cprjAddr (Core.ixAddr b) (ZMod.val i) j)) = some (.ctorInfo cvC nP nF)) :
    ∃ tbl : ProjTable .anon,
      (appCtx C new).env.find? (Ix.Kernel.projTableName
        ((appCtx C new).stored.κ (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)))) =
        some (.projInfo tbl) ∧
      tbl.structName = (appCtx C new).stored.κ (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) ∧
      tbl.ctor = (appCtx C new).stored.κ (Core.cprjAddr (Core.ixAddr b) (ZMod.val i) j) ∧
      tbl.numParams = nP ∧ tbl.numFields = nF ∧ tbl.levelParams = cvC.levelParams ∧
      (∀ cb' xs ind', Ix.Cert.recordAt C.E (Core.ixAddr b) = some cb' → cb'.info = .muts xs →
        xs[ZMod.val i]? = some (.indc ind') → nP = ind'.params.toNat) ∧
      (∀ f, f < nF → (appCtx C new).env.findProj? tbl.structName f = some (tbl.entry f) ∧
        Ix.Kernel.TowerHead (appCtx C new).env (tbl.entry f)) ∧
      Ix.Kernel.structProjBodies tbl.structName nP nF cvC.type = some tbl.bodies ∧
      (∃ sorts : List Core.KLevel, sorts.length = nF ∧
        tbl.guards = Ix.Kernel.structProjGuards cvC.type nP nF sorts) ∧
      ∃ bs body, cvC.type.stripPis (nP + nF) = some (bs, body) ∧
        ∀ bm ∈ bs, bm.2.pw = Ix.Kernel.Level.zeronessOf tbl.structSort := by
  obtain ⟨ind, ct, cvC', tbl, hms, hct, -, hnc1, -, -, hfindC, hfindTbl, hsn, hctorT,
    hnP, hnF, hlps, -, hfp, hbodies, hguards, hpw, -⟩ := hentry.data
  rw [hbA] at hctor ⊢
  have hc0 := hL.cprj_addr_eq_zero hbh hi_lt hms hnc1 hctor
  rw [hc0] at hctor ⊢
  have hκC : (appCtx C new).stored.κ (Core.cprjAddr A (ZMod.val i) 0) =
      Core.keyOf C.t (Core.cprjAddr A (ZMod.val i) 0) :=
    Core.Ctx.stored_key_of_find (c := appCtx C new) hfindC
  have hfindT_ex : ∃ ci, (appCtx C new).env.find? (Core.keyOf C.t (Core.iprjAddr A (ZMod.val i))) =
      some ci :=
    hL.found _ (Or.inr ⟨ms, ZMod.val i, .indc ind, hL.muts, hms, Or.inl rfl⟩)
  have hκT : (appCtx C new).stored.κ (Core.iprjAddr A (ZMod.val i)) =
      Core.keyOf C.t (Core.iprjAddr A (ZMod.val i)) :=
    Core.Ctx.stored_key_of_find (c := appCtx C new) hfindT_ex.choose_spec
  rw [hκC] at hctor ⊢
  rw [hκT]
  have hce := Option.some.inj (hctor.symm.trans hfindC)
  injection hce with hcv hnp hnf
  subst hcv hnp hnf
  refine ⟨tbl, hfindTbl, hsn, hctorT, hnP, hnF, hlps, ?_, hfp, hbodies, hguards, hpw⟩
  intro cb' xs ind' hcb' hxs hget'
  have e1 : cb' = cb := Option.some.inj (hcb'.symm.trans (recordAt_of_recordOf hL.decoded hL.record))
  subst e1
  have e2 : xs = ms := Ixon.ConstantInfo.muts.inj (hxs.symm.trans hL.muts)
  subst e2
  have e3 : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hget'.symm.trans hms))
  subst e3
  rfl

private theorem ModeledBlockLoadCtx.getCI_iprj (hL : ModeledBlockLoadCtx C new A cb ms)
    {addr ptr : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {a : Bytes.Address}
    (ev : ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs) (good : Core.Good (appCtx C new) cs)
    (ha : Bytes.RepAddressRef Core.addrTy h a addr) {i : Nat} {ind : Ixon.Inductive}
    (hget : ms[i]? = some (.indc ind)) (hx : Core.ixAddr a = IxVM.V05.memberAddr A i (.indc ind)) :
    ∃ ci, (appCtx C new).env.find? ((appCtx C new).stored.κ (Core.ixAddr a)) = some ci ∧
      Core.CIPtrRep (appCtx C new).stored.κ h' ptr ci := by
  have hrec : recordOf C.E (Core.ixAddr a) = some (memberProjection A i (.indc ind)) := by
    rw [hx]; exact hL.members i _ hget
  have hinfo : (memberProjection A i (.indc ind)).info = .iPrj ⟨i.toUInt64, A⟩ := rfl
  obtain ⟨rawBytes, c', hh, haddr, hex, -, hres⟩ := Ingress.get_ci_block_trace_spec good.2 ha ev
  obtain ⟨lc, hgetc, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hgetc good.1 rawBytes hh haddr
  have hc : c' = memberProjection A i (.indc ind) := by
    rw [hb, hdec] at hex; exact (Except.ok.inj hex).symm
  have hinfo' : c'.info = .iPrj ⟨i.toUInt64, A⟩ := (congrArg Ixon.Constant.info hc).trans hinfo
  unfold Ingress.GetCIBlockTraceResult at hres
  rw [hinfo'] at hres
  obtain ⟨hidx, blkBytes, cb', ms', ind', _, _, _, _, hhB, haB, hexB, hcb', hms', -⟩ := hres
  rw [hL.block_eq good.1 hhB haB hexB] at hcb'
  have e2 : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hL.muts)
  rw [e2] at hms'
  have hi64 : i.toUInt64.toNat < UInt64.size := Nat.lt_trans hidx (by decide)
  have hm' : ms[i.toUInt64.toNat]? = some (.indc ind') := by
    rw [← Array.getElem?_toList]; exact hms'
  obtain ⟨ty₀, ty', caps, hty, hlbb, hdef, hcan, hfind⟩ := hL.indForm _ ind' hi64 hm'
  obtain ⟨haddr', ty'', hcT, -, -, hrepS⟩ := LoadedReads.get_ci_iprj_canon hL.check good.1 good.2
    ha ev hrec hinfo hL.record hL.muts hm' hty hlbb hdef
  have e3 : ty'' = ty' := Option.some.inj (hcT.symm.trans hcan)
  have hxa : Core.ixAddr a = Core.iprjAddr A i.toUInt64.toNat := haddr'
  have hrep := hrepS (appCtx C new).env C.lim hL.used hL.blockStored caps
  rw [e3, hxa] at hrep
  rw [hxa, Core.Ctx.stored_key_of_find (c := appCtx C new) hfind]
  exact ⟨_, hfind, hrep⟩

private theorem ModeledBlockLoadCtx.getCI_cprj (hL : ModeledBlockLoadCtx C new A cb ms)
    {addr ptr : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {a : Bytes.Address}
    (ev : ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs) (good : Core.Good (appCtx C new) cs)
    (ha : Bytes.RepAddressRef Core.addrTy h a addr) {i j : Nat} {ind : Ixon.Inductive}
    (hget : ms[i]? = some (.indc ind)) (hj : j < ind.ctors.size)
    (hx : Core.ixAddr a = IxVM.V05.ctorAddr A i j) :
    ∃ ci, (appCtx C new).env.find? ((appCtx C new).stored.κ (Core.ixAddr a)) = some ci ∧
      Core.CIPtrRep (appCtx C new).stored.κ h' ptr ci := by
  have hrec : recordOf C.E (Core.ixAddr a) = some (constructorProjection A i j) := by
    rw [hx]; exact hL.ctors i ind j hget hj
  have hinfo : (constructorProjection A i j).info = .cPrj ⟨i.toUInt64, j.toUInt64, A⟩ := rfl
  obtain ⟨rawBytes, c', hh, haddr, hex, -, hres⟩ := Ingress.get_ci_block_trace_spec good.2 ha ev
  obtain ⟨lc, hgetc, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hgetc good.1 rawBytes hh haddr
  have hc : c' = constructorProjection A i j := by
    rw [hb, hdec] at hex; exact (Except.ok.inj hex).symm
  have hinfo' : c'.info = .cPrj ⟨i.toUInt64, j.toUInt64, A⟩ :=
    (congrArg Ixon.Constant.info hc).trans hinfo
  unfold Ingress.GetCIBlockTraceResult at hres
  rw [hinfo'] at hres
  obtain ⟨hidx, hcidx, blkBytes, cb', ms', ind', ct', _, _, _, _, hhB, haB, hexB, hcb', hms',
    hcts, -⟩ := hres
  rw [hL.block_eq good.1 hhB haB hexB] at hcb'
  have e2 : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hL.muts)
  rw [e2] at hms'
  have hi64 : i.toUInt64.toNat < UInt64.size := Nat.lt_trans hidx (by decide)
  have hj64 : j.toUInt64.toNat < UInt64.size := Nat.lt_trans hcidx (by decide)
  have hm' : ms[i.toUInt64.toNat]? = some (.indc ind') := by
    rw [← Array.getElem?_toList]; exact hms'
  have hct : ind'.ctors[j.toUInt64.toNat]? = some ct' := by
    rw [← Array.getElem?_toList]; exact hcts
  obtain ⟨hcj, ty₀, ty', hty, hlbb, hdef, hcan, hfind⟩ :=
    hL.ctorForm _ ind' _ ct' hi64 hj64 hm' hct
  obtain ⟨haddr', ty'', hcT, -, -, hrepS⟩ := LoadedReads.get_ci_cprj_canon hL.check good.1 good.2
    ha ev hrec hinfo hL.record hL.muts hm' hct hcj hty hlbb hdef
  have e3 : ty'' = ty' := Option.some.inj (hcT.symm.trans hcan)
  have hxa : Core.ixAddr a = Core.cprjAddr A i.toUInt64.toNat j.toUInt64.toNat := haddr'
  have hself : ∃ ci, (appCtx C new).env.find? (Core.keyOf C.t (Core.ixAddr a)) = some ci := by
    rw [hxa]; exact ⟨_, hfind⟩
  have hrep := hrepS (appCtx C new).env C.lim hL.used hL.blockStored hself
  rw [e3, hxa] at hrep
  rw [hxa, Core.Ctx.stored_key_of_find (c := appCtx C new) hfind]
  exact ⟨_, hfind, hrep⟩

/-- **All 14 `NewLoads` fields for a checked modeled inductive block.** -/
theorem ModeledBlockLoadCtx.newLoads (hL : ModeledBlockLoadCtx C new A cb ms) :
    NewLoads (appCtx C new).stored new where
  getCI := by
    intro addr ptr h h' cs a ev good ha hn
    obtain ⟨cn, hcn, hname⟩ := hn
    rcases hL.newName cn hcn with ⟨x, hx, hx'⟩ | ⟨tbl, rfl, -⟩
    · have hax : Core.ixAddr a = x := Core.keyOf_inj hL.wf (hname.symm.trans hx')
      rcases hx with ⟨-, hs⟩ | ⟨ms', i, m, hinfo', hget, hxm | ⟨ind, j, hind, hj, hxc⟩⟩
      · exact (standalone_not_block hs ⟨ms, hL.muts⟩).elim
      · have e : ms' = ms := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.muts)
        rw [e] at hget
        obtain ⟨ind, rfl⟩ := hL.indcs m (by simpa using Array.mem_of_getElem? hget)
        exact hL.getCI_iprj ev good ha hget (hax.trans hxm)
      · have e : ms' = ms := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.muts)
        rw [e, hind] at hget
        exact hL.getCI_cprj ev good ha hget hj (hax.trans hxc)
    · exact (keyOf_nonAux C.t (Core.ixAddr a) tbl.structName .projTable hname.symm).elim
  getCprj := by
    intro bp ptr i j h h' cs b ev hfam good hb
    have hbh := Ingress.hashedBlockAt_of_get_ci_cprj good hb ev
    have hbA := hL.famNew_block hbh hfam
    subst hbA
    obtain ⟨-, -, -, blkBytes, cb', ms', ind, ct, _, _, hhB, haB, hexB, -, hcb', hms', hct',
      -, -, -⟩ := Ingress.get_ci_cprj_spec good.2 hb ev
    have e1 : cb' = cb := hL.block_eq good.1 hhB haB hexB
    subst e1
    have e2 : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hL.muts)
    subst e2
    have hmem : ms'[ZMod.val i]? = some (.indc ind) := by rw [← Array.getElem?_toList]; exact hms'
    have hct : ind.ctors[ZMod.val j]? = some ct := by rw [← Array.getElem?_toList]; exact hct'
    obtain ⟨hcidx, ty₀, ty', hty, hlbb, hdef, hcan, hfind⟩ :=
      hL.ctorForm (ZMod.val i) ind (ZMod.val j) ct (val_lt_uint64 i) (val_lt_uint64 j) hmem hct
    obtain ⟨ty'', hcT, -, -, hrepS⟩ := LoadedReads.get_ci_cprj_load_canon hL.check good.1 good.2
      hb ev hL.record hL.muts hmem hct hcidx hty hlbb hdef
    have e3 : ty'' = ty' := Option.some.inj (hcT.symm.trans hcan)
    subst e3
    have hrep := hrepS (appCtx C new).env C.lim hL.used hL.blockStored ⟨_, hfind⟩
    refine ⟨⟨_, hrep⟩, ?_⟩
    intro cv nP nF hf
    rw [Core.Ctx.stored_key_of_find (c := appCtx C new) hfind] at hf
    rw [Option.some.inj (hf.symm.trans hfind)]
    exact hrep
  getIprj := by
    intro bp ptr i h h' cs b ev hfam good hb
    have hbh := Ingress.hashedBlockAt_of_get_ci_iprj good hb ev
    have hbA := hL.famNew_block hbh hfam
    subst hbA
    obtain ⟨-, -, blkBytes, cb', ms', ind, _, _, hhB, haB, hexB, -, hcb', hms', -, -, -⟩ :=
      Ingress.get_ci_iprj_spec good.2 hb ev
    have e1 : cb' = cb := hL.block_eq good.1 hhB haB hexB
    subst e1
    have e2 : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hL.muts)
    subst e2
    have hmem : ms'[ZMod.val i]? = some (.indc ind) := by rw [← Array.getElem?_toList]; exact hms'
    obtain ⟨ty₀, ty', caps, hty, hlbb, hdef, hcan, hfind⟩ :=
      hL.indForm (ZMod.val i) ind (val_lt_uint64 i) hmem
    obtain ⟨ty'', hcT, -, -, hrepS⟩ := LoadedReads.get_ci_iprj_load_canon hL.check good.1 good.2
      hb ev hL.record hL.muts hmem hty hlbb hdef
    have e3 : ty'' = ty' := Option.some.inj (hcT.symm.trans hcan)
    subst e3
    refine ⟨_, ?_, hrepS (appCtx C new).env C.lim hL.used hL.blockStored caps⟩
    rw [Core.Ctx.stored_key_of_find (c := appCtx C new) hfind]
    exact hfind
  inductRecord := by
    intro addr ptr h h' cs a nl ty np ni nc u blk idx ev hn good ha hld
    obtain ⟨cn, hcn, hname⟩ := hn
    rcases hL.newName cn hcn with ⟨x, hx, hx'⟩ | ⟨tbl, rfl, -⟩
    · have hax : Core.ixAddr a = x := Core.keyOf_inj hL.wf (hname.symm.trans hx')
      obtain ⟨cm, hrec, -⟩ := hL.recordOf_at hx
      rw [← hax] at hrec
      obtain ⟨b, i, hrecA, hb, hidx, hinfo⟩ :=
        get_ci_induct_record hL.decoded good.1 good.2 ev ha hld hrec
      exact ⟨cm, b, i, hrecA, hb, hidx, hinfo⟩
    · exact (keyOf_nonAux C.t (Core.ixAddr a) tbl.structName .projTable hname.symm).elim
  projTables := by
    intro bp ip ptr h h' cs b i ev good hb hip hfam hperm
    subst hip
    have hbh := Ingress.hashedBlockAt_of_proj_ctor good ev hb rfl
    have hbA := hL.famNew_block hbh hfam
    subst hbA
    obtain ⟨v_a, m_a, cs_a, cs_c, ev_a, heq_a, ev_c, hc_c⟩ := Obs.«KernelModeled::proj_ctor».obs ev
    subst heq_a
    have good_a : Core.Good (appCtx C new) cs_a := good.sub fun cl hcl => by rw [hc_c]; simp [hcl]
    have good_c : Core.Good (appCtx C new) cs_c := good.sub fun cl hcl => by rw [hc_c]; simp [hcl]
    have hb_a : Bytes.RepAddressRef Core.addrTy m_a b bp :=
      Bytes.repAddressRef_heapMono₂ Core.addrTy ev_a.heap_extends hb
    obtain ⟨-, -, -, blkBytes, cb', ms', ind, ct, _, _, hhB, haB, hexB, -, hcb', hms', hct',
      -, -, -⟩ := Ingress.get_ci_cprj_spec good_c.2 hb_a ev_c
    have e1 : cb' = cb := hL.block_eq good_c.1 hhB haB hexB
    subst e1
    have e2 : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hL.muts)
    subst e2
    have hmem : ms'[ZMod.val i]? = some (.indc ind) := by rw [← Array.getElem?_toList]; exact hms'
    have hct : ind.ctors[0]? = some ct := by
      rw [← Array.getElem?_toList]; simpa [ZMod.val_zero] using hct'
    have hi_lt : ZMod.val i < ms'.size := (Array.getElem?_eq_some_iff.mp hmem).1
    obtain ⟨hcidx, ty₀, ty', hty, hlbb, hdef, hcan, hfind⟩ :=
      hL.ctorForm (ZMod.val i) ind 0 ct (val_lt_uint64 i)
        (by rw [show UInt64.size = 18446744073709551616 from rfl]; omega) hmem hct
    obtain ⟨ty'', hcT, -, -, hrepS⟩ := LoadedReads.get_ci_cprj_load_canon hL.check good_c.1 good_c.2
      hb_a ev_c hL.record hL.muts hmem (by simpa [ZMod.val_zero] using hct)
      (by simpa [ZMod.val_zero] using hcidx) hty hlbb hdef
    have e3 : ty'' = ty' := Option.some.inj (hcT.symm.trans hcan)
    subst e3
    have hrep := hrepS (appCtx C new).env C.lim hL.used hL.blockStored
      ⟨_, by simpa [ZMod.val_zero] using hfind⟩
    have hκ0 := Core.Ctx.stored_key_of_find (c := appCtx C new) hfind
    refine ⟨⟨_, by rw [hκ0]; exact hfind, by simpa [ZMod.val_zero] using hrep⟩, ?_⟩
    have hentry := hL.proj_allowed_at_elim ev_a good_a hb rfl hi_lt
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j cvC nP nF hctor _
    exact hL.table_at_eligible rfl hbh hi_lt hentry hctor
  projTablesAt := by
    intro bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i ev good hb ev1 good1 hs hld hb2
      j cvC nP nF hf hm hpos
    have hbh := Ingress.hashedBlockAt_of_get_ci_induct good1 ev1 hs hld hb2
    obtain ⟨x, hx, hname⟩ := hL.member_name hm (fun _ h => nomatch h)
    have hn : cvC.name =
        (appCtx C new).stored.κ (Core.cprjAddr (Core.ixAddr b) (ZMod.val i) j) :=
      Core.WhnfAux.name_of_find hf
    obtain ⟨hbA, i', ind, hget, hidx⟩ := hL.cprj_block hbh hx (hL.kappa_eq (hn.symm.trans hname))
    have hi'_lt : i' < ms.size := (Array.getElem?_eq_some_iff.mp hget).1
    have hi_eq : ZMod.val i = i' := by
      have h1 := toNat_toUInt64_of_lt (val_lt_uint64 i)
      have h2 := toNat_toUInt64_of_lt (Nat.lt_trans hi'_lt hL.ms_u64)
      rw [← h1, ← h2, hidx]
    have hi_lt : ZMod.val i < ms.size := hi_eq ▸ hi'_lt
    have hbhA : Core.HashedBlockAt C.E A := hbA ▸ hbh
    have hentry := hL.proj_allowed_at_elim ev good hb hbA hi_lt
    exact hL.table_at_eligible hbA hbhA hi_lt hentry hf
  unitLike := by
    intro ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld hb hfT hfew hfC hm
    exfalso
    obtain ⟨hbA, hval, ind, hms, hxa⟩ := hL.member_of_load ev good ha hld hb
      (hm.imp (fun hm => ⟨cvT, caps, hfT, hm⟩) (fun hm => ⟨cvC, nPc, 0, hfC, hm⟩)) hfew
    obtain ⟨hidx, hsz⟩ := hL.member_counts hms ev good ha hld hxa
    rw [ZMod.val_zero] at hidx
    rw [ZMod.val_one] at hsz
    obtain ⟨ct, hct⟩ : ∃ ct, ind.ctors[0]? = some ct := by
      obtain ⟨x, hx⟩ := Claim.array_of_size_one ind.ctors hsz.symm
      exact ⟨x, by simp [hx]⟩
    have hx0 : ConstAddrOf A cb (Core.cprjAddr A 0 0) :=
      Or.inr ⟨ms, 0, .indc ind, hL.muts, by subst hms; rfl, Or.inr ⟨ind, 0, rfl, by omega, rfl⟩⟩
    obtain ⟨ci₀, hf₀⟩ := hL.found _ hx0
    have hκ := Core.Ctx.stored_key_of_find (c := appCtx C new) hf₀
    rw [hbA, hval, hκ] at hfC
    obtain ⟨cv, hcv⟩ := hL.ctorCounts ind ct hms hct _ hfC
    injection hcv with _ _ hnf
    exact hL.unitFree ind hms hidx.symm hsz.symm ct hct hnf.symm
  unitLikeRaw := by
    intro ap ptr h h' cs a nl ty u blk p i b cvT caps ev good ha hld hb hfT hm hfew hz hnr
    exfalso
    obtain ⟨hbA, hval, ind, hms, hxa⟩ := hL.member_of_load ev good ha hld hb
      (Or.inl ⟨cvT, caps, hfT, hm⟩) hfew
    obtain ⟨hidx, hsz⟩ := hL.member_counts hms ev good ha hld hxa
    rw [ZMod.val_zero] at hidx
    rw [ZMod.val_one] at hsz
    obtain ⟨ct, hct⟩ : ∃ ct, ind.ctors[0]? = some ct := by
      obtain ⟨x, hx⟩ := Claim.array_of_size_one ind.ctors hsz.symm
      exact ⟨x, by simp [hx]⟩
    obtain ⟨-, -, -, blkBytes, cb', ms', ind', ct', _, v', hh, haddr, hexB, -, hcb', hms',
      hct', -, hldv, hraw⟩ := Ingress.get_ci_cprj_spec hz.good.2 hz.blockRep hz.observed
    obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hL.record
    have hbB : blkBytes = lcB.rawBytes :=
      Core.load_escape hgetB hz.good.1 blkBytes hh (haddr.trans hbA)
    have e1 : cb' = cb := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
    subst cb'
    have e2 : ms' = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans (hms ▸ hL.muts))
    subst ms'
    rw [hval] at hms'
    have e3 : ind' = ind := by
      have e : (#[Ixon.MutConst.indc ind] : Array Ixon.MutConst).toList[0]? = some (.indc ind) :=
        rfl
      exact Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans e))
    subst ind'
    rw [ZMod.val_zero] at hct'
    have e4 : ct' = ct := by
      have e : ind.ctors.toList[0]? = some ct := by rw [Array.getElem?_toList]; exact hct
      exact Option.some.inj (hct'.symm.trans e)
    subst ct'
    obtain ⟨nl', ty', blk', idx', cidx', np', u', hz0⟩ := hz.zeroFields
    rw [hldv] at hz0
    obtain ⟨-, -, -, hf56, -, _, _, _, -, -, hvC, -⟩ := hraw
    rw [hvC] at hz0
    have hv := Except.ok.inj hz0
    injection hv with _ _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with hnf _
    have hf0 : ct.fields.toNat = 0 := by
      have e := field_count_eq hf56 hnf
      rw [ZMod.val_zero] at e
      exact e.symm
    exact hL.unitFree ind hms hidx.symm hsz.symm ct hct hf0
  eta := by
    intro ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1 hfC hcn hpos
      ev good hb hld hfT hmod hsort hnz hrec hsa hnew
    exfalso
    have hbh := Ingress.hashedBlockAt_of_get_ci_iprj good hb ev
    have hbA : Core.ixAddr b = A := by
      rcases hnew with hm | hm
      · obtain ⟨x, hx, hname⟩ := hL.member_name hm (fun _ h => nomatch h)
        exact (hL.cprj_block hbh hx (hL.kappa_eq (hcn.symm.trans hname))).1
      · obtain ⟨x, hx, hname⟩ := hL.member_name hm (fun _ h => nomatch h)
        have hn : cvT.name =
            (appCtx C new).stored.κ (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) :=
          Core.WhnfAux.name_of_find hfT
        exact (hL.iprj_block_idx hbh hx (hL.kappa_eq (hn.symm.trans hname))).1
    obtain ⟨bq, h3, h4, cs3, ev3, good3, hb3⟩ := hmod
    have hnat : NativeAt C.E (Core.ixAddr b) :=
      ⟨bq, h3, h4, cs3, b, ev3, good3.1, good3.2, hb3, rfl⟩
    rw [hbA] at hnat
    exact hL.route hnat
  etaIota := by
    intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev good hpa hld hb hT hC
      hmulti hrec hpi hnz hm
    exfalso
    have hfew : Core.FewInductives (appCtx C new) (Core.ixAddr b) := by
      intro cst ms' hrecB hms'
      obtain ⟨bq, h3, h4, cs3, evM, goodM, hbq⟩ := hmulti
      by_contra hlt
      exact multi_not_zero_core hL.core ⟨cst, ms', hrecB, hms', by omega⟩ evM goodM.1 goodM.2
        hbq rfl
    obtain ⟨hbA, hval, ind, hms, hxa⟩ := hL.member_of_load ev good hpa hld hb
      (hm.imp (fun hm => ⟨cvT, caps, hT, hm⟩) (fun hm => ⟨cvc, cnP, cnF, hC, hm⟩)) hfew
    obtain ⟨hidx, hsz⟩ := hL.member_counts hms ev good hpa hld hxa
    rw [ZMod.val_zero] at hidx
    rw [ZMod.val_one] at hsz
    have hmuts : cb.info = .muts #[.indc ind] := by rw [← hms]; exact hL.muts
    have hproj : recordOf C.E (Core.iprjAddr A 0) = some (memberProjection A 0 (.indc ind)) :=
      hL.members 0 (.indc ind) (by subst hms; rfl)
    obtain ⟨sp, v, h5, h6, cs5, evR, hne, goodR, hpR⟩ := hrec
    exact struct_is_rec_one hL.core hL.decoded hL.record hmuts hproj hL.routeTrue hidx.symm
      hsz.symm (hL.ctorTrees ind hms 0 (by omega)) evR hne ⟨goodR.1, goodR.2⟩ hpR hxa
  inductBlock := by
    intro addr ptr h h' cs a b nl ty np ni nc u blk i ev hn good ha hld hb
    obtain ⟨cn, hcn, hname⟩ := hn
    rcases hL.newName cn hcn with ⟨x, hx, hx'⟩ | ⟨tbl, rfl, -⟩
    · have hax : Core.ixAddr a = x := Core.keyOf_inj hL.wf (hname.symm.trans hx')
      have hia := get_ci_induct_addr ev good.2 ha hld hb
      have hbh := Ingress.hashedBlockAt_of_get_ci_induct good ev ha hld hb
      have hbA : Core.ixAddr b = A := (hL.iprj_block_idx hbh hx (hia.symm.trans hax)).1
      obtain ⟨rawBytes, blkBytes, cm, cb', xs, ind, b', i', -, -, -, -, hhb, hab, hdeb, -, hb',
        hidx, -, -, hcb', hxs⟩ := Ingress.inductRecord_raw_of_get_ci ev good.2 ha hld
      have hbb : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb' hb
      rw [hbb] at hab
      have hii : i' = i := by injection hidx with e; exact e.symm
      rw [hii] at hxs
      obtain ⟨lc, hget, hdec₀⟩ := LoadedReads.recordOf_inv hL.record
      rw [← hbA] at hget
      have hbytes : blkBytes = lc.rawBytes := Core.load_escape hget good.1 blkBytes hhb hab
      rw [hbytes, hdec₀] at hdeb
      have e : cb' = cb := (Except.ok.inj hdeb).symm
      rw [e] at hcb'
      refine ⟨cb, xs, ind, ?_, hcb', hxs⟩
      rw [hbA]
      exact recordAt_of_recordOf hL.decoded hL.record
    · exact (keyOf_nonAux C.t (Core.ixAddr a) tbl.structName .projTable hname.symm).elim
  projCtorTele := by
    intro bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hfC hfT hm
    subst hip
    have hbh := Ingress.hashedBlockAt_of_proj_ctor good ev hb rfl
    obtain ⟨hbA, hi_lt⟩ : Core.ixAddr b = A ∧ ZMod.val i < ms.size := by
      rcases hm with hm | hm
      · obtain ⟨x, hx, hname⟩ := hL.member_name hm (fun _ h => nomatch h)
        have hn : cvC.name =
            (appCtx C new).stored.κ (Core.cprjAddr (Core.ixAddr b) (ZMod.val i) j) :=
          Core.WhnfAux.name_of_find hfC
        obtain ⟨hbA, i', ind, hget, hidx⟩ :=
          hL.cprj_block hbh hx (hL.kappa_eq (hn.symm.trans hname))
        have hi'_lt : i' < ms.size := (Array.getElem?_eq_some_iff.mp hget).1
        have hi_eq : ZMod.val i = i' := by
          have h1 := toNat_toUInt64_of_lt (val_lt_uint64 i)
          have h2 := toNat_toUInt64_of_lt (Nat.lt_trans hi'_lt hL.ms_u64)
          rw [← h1, ← h2, hidx]
        exact ⟨hbA, hi_eq ▸ hi'_lt⟩
      · rcases hL.newName (.projInfo tbl) hm with ⟨x, -, hx'⟩ | ⟨tbl', heq, pos, hpos, hsn, -⟩
        · exact (keyOf_nonAux C.t x tbl.structName .projTable hx'.symm).elim
        · injection heq with htbleq
          subst htbleq
          have hn : (ConstantInfo.projInfo tbl).name = Ix.Kernel.projTableName
              ((appCtx C new).stored.κ (Core.iprjAddr (Core.ixAddr b) (ZMod.val i))) :=
            Core.WhnfAux.name_of_find hfT
          have hκ : (appCtx C new).stored.κ (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) =
              Core.keyOf C.t (Core.iprjAddr A pos) :=
            (Ix.Kernel.projTableName_inj hn).symm.trans hsn
          have haddr : Core.iprjAddr (Core.ixAddr b) (ZMod.val i) = Core.iprjAddr A pos :=
            hL.kappa_eq hκ
          obtain ⟨ind, hget⟩ := hL.indcs (ms[pos]'hpos) (by simp)
          have hget' : ms[pos]? = some (.indc ind) := by
            rw [Array.getElem?_eq_getElem hpos, hget]
          have hx : ConstAddrOf A cb (Core.iprjAddr A pos) :=
            Or.inr ⟨ms, pos, .indc ind, hL.muts, hget', Or.inl rfl⟩
          obtain ⟨hbA, i', ind2, hget2, hidx⟩ := hL.iprj_block_idx hbh hx haddr
          have hi'_lt : i' < ms.size := (Array.getElem?_eq_some_iff.mp hget2).1
          have hi_eq : ZMod.val i = i' := by
            have h1 := toNat_toUInt64_of_lt (val_lt_uint64 i)
            have h2 := toNat_toUInt64_of_lt (Nat.lt_trans hi'_lt hL.ms_u64)
            rw [← h1, ← h2, hidx]
          exact ⟨hbA, hi_eq ▸ hi'_lt⟩
    obtain ⟨v_a, m_a, cs_a, cs_c, ev_a, heq_a, -, hc_c⟩ := Obs.«KernelModeled::proj_ctor».obs ev
    subst heq_a
    have good_a : Core.Good (appCtx C new) cs_a := good.sub fun cl hcl => by simp [hc_c, hcl]
    have hentry := hL.proj_allowed_at_elim ev_a good_a hb hbA hi_lt
    obtain ⟨ind, ct, cvC', _, hms, -, -, hnc1, -, -, hfindC, -, -, -, -, -, -, -, -, -, -, -,
      htele⟩ := hentry.data
    have hbhA : Core.HashedBlockAt C.E A := hbA ▸ hbh
    rw [hbA] at hfC
    have hc0 := hL.cprj_addr_eq_zero hbhA hi_lt hms hnc1 hfC
    rw [hc0, Core.Ctx.stored_key_of_find (c := appCtx C new) hfindC] at hfC
    have hce := Option.some.inj (hfC.symm.trans hfindC)
    injection hce with hcv hnp hnf
    subst hcv hnp hnf
    exact htele
  projFire := by
    intro k tbl hm hf hsort
    exfalso
    rcases hL.newName (.projInfo tbl) hm with ⟨x, -, hx'⟩ | ⟨tbl', heq, -, -, -, hnz⟩
    · exact keyOf_nonAux C.t x tbl.structName .projTable hx'.symm
    · injection heq with htbleq
      subst htbleq
      have hne := IxVM.Refinement.KernelLevels.isNeverZero_eval_ne_zero hnz (fun _ => 0)
      have heq := Ix.Kernel.Level.isEquiv_sound hsort (fun _ => 0)
      exact hne heq
  ctorIndRes := by
    intro b i j cv nP nF hbh hf hm
    obtain ⟨x, hx, hname⟩ := hL.member_name hm (fun _ h => nomatch h)
    have hn : cv.name = (appCtx C new).stored.κ (Core.cprjAddr b i j) :=
      Core.WhnfAux.name_of_find hf
    obtain ⟨hbA, i', ind, hget, hidx⟩ := hL.cprj_block hbh hx (hL.kappa_eq (hn.symm.trans hname))
    have he : Core.iprjAddr b i = Core.iprjAddr A i' := by
      rw [hbA]; unfold Core.iprjAddr; rw [hidx]
    rw [he]
    have hx' : ConstAddrOf A cb (Core.iprjAddr A i') :=
      Or.inr ⟨ms, i', .indc ind, hL.muts, hget, Or.inl rfl⟩
    obtain ⟨ci, hfi⟩ := hL.found _ hx'
    rw [Core.Ctx.stored_key_of_find (c := appCtx C new) hfi]
    exact Core.Resolved.ne

end BlockLoad

/-! ## Section 3: Fold-clause preservation for a modeled inductive block -/

/-- **A checked modeled inductive block keeps `FoldClauseWith` at the same registry `Reg`.**
`new` consists solely of `.indInfo` (with `caps.eta = false`), `.ctorInfo` at `ConstAddrOf A cb`,
and optional `.projInfo` tables at `projTableName (keyOf t (iprjAddr A pos))`. -/
theorem FoldClauseWith.modeledBlockStep {L : Env .anon → NativeFam .anon → Prop}
    (hL : LinkLaws L) {t : Ix.Kernel.RoleTable} {E : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop} {new : List (ConstantInfo .anon)}
    {A : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hC : FoldClauseWith.{u} L t E lim env Reg)
    (hext : EnvExt env ⟨new ++ env.consts⟩)
    (hmodel : ∀ (V : Type u) [Ix.Kernel.SetTheory V], EnvModelNU V .verified ⟨new ++ env.consts⟩ Reg)
    (hstore : Ix.Kernel.Open.StoreInv ⟨new ++ env.consts⟩)
    (hstrong : Decl.StrongEnvProps ⟨new ++ env.consts⟩)
    (hlv : LvClauses ⟨new ++ env.consts⟩)
    (hnewKind : ∀ cn ∈ new,
      ((∃ cv caps, cn = .indInfo cv caps ∧ caps.eta = false) ∧
        ∃ x, ConstAddrOf A cb x ∧ cn.name = Core.keyOf t x) ∨
      ((∃ cv nP nF, cn = .ctorInfo cv nP nF) ∧
        ∃ x, ConstAddrOf A cb x ∧ cn.name = Core.keyOf t x) ∨
      (∃ tbl, cn = .projInfo tbl ∧ ∃ pos < ms.size,
        tbl.structName = Core.keyOf t (Core.iprjAddr A pos) ∧
        ∃ ciT, (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.iprjAddr A pos)) =
          some ciT))
    (hsz : ∀ x, ConstAddrOf A cb x → x.hash.size = 32)
    (hmod : ∀ x, ConstAddrOf A cb x → ∀ (cm : Ixon.Constant) (ip : Ixon.InductiveProj),
      Ix.Cert.recordAt E x = some cm → cm.info = .iPrj ip → ¬ NativeAt E ip.block)
    (hmodCtor : ∀ x, ConstAddrOf A cb x → ∀ (cm : Ixon.Constant) (cp : Ixon.ConstructorProj),
      Ix.Cert.recordAt E x = some cm → cm.info = .cPrj cp → ¬ NativeAt E cp.block)
    (hind₂ : IndBlockFacts t E ⟨new ++ env.consts⟩)
    (hloads : NewLoads (appCtx ⟨E, env, t, lim⟩ new).stored new) :
    FoldClauseWith.{u} L t E lim ⟨new ++ env.consts⟩ Reg := by
  have hnoThm : ∀ cn ∈ new, Ix.Kernel.Model.NotThm cn := by
    intro cn hcn cv v he
    rcases hnewKind cn hcn with ⟨⟨_, _, h1, _⟩, -⟩ | ⟨⟨_, _, _, h1⟩, -⟩ | ⟨_, h1, -⟩ <;>
      rw [h1] at he <;> cases he
  have hnoDefn : ∀ cn ∈ new, Decl.NotBaseDefn cn := by
    intro cn hcn _ cv v hint he
    rcases hnewKind cn hcn with ⟨⟨_, _, h1, _⟩, -⟩ | ⟨⟨_, _, _, h1⟩, -⟩ | ⟨_, h1, -⟩ <;>
      rw [h1] at he <;> cases he
  have hnoRec : ∀ cn ∈ new, ∀ cv mI rP rls, cn ≠ .recInfo cv mI rP rls := by
    intro cn hcn cv mI rP rls he
    rcases hnewKind cn hcn with ⟨⟨_, _, h1, _⟩, -⟩ | ⟨⟨_, _, _, h1⟩, -⟩ | ⟨_, h1, -⟩ <;>
      rw [h1] at he <;> cases he
  have hnoEta : ∀ cn ∈ new, Decl.NoEtaInd cn := by
    intro cn hcn cv caps he
    rcases hnewKind cn hcn with ⟨⟨cv', caps', h1, heta⟩, -⟩ | ⟨⟨_, _, _, h1⟩, -⟩ | ⟨_, h1, -⟩
    · rw [h1] at he
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj he
      exact heta
    · rw [h1] at he; cases he
    · rw [h1] at he; cases he
  have heta := Decl.etaShape_step_noEta hext hC.etaCtorStored hC.etaShape (newSat_append hnoEta)
  have hES := etaStable_append_noEta hC.etaStable hC.etaCtorStored hext hnoEta
  have hnres : ∀ cn ∈ new, cn.name ≠ Core.unresolvedKey := by
    intro cn hcn
    rcases hnewKind cn hcn with ⟨-, x, -, hk⟩ | ⟨-, x, -, hk⟩ | ⟨tbl, rfl, pos, -, hsn, -⟩
    · rw [hk]; exact Core.Resolved.ne
    · rw [hk]; exact Core.Resolved.ne
    · show Ix.Kernel.projTableName tbl.structName ≠ Core.unresolvedKey
      rw [hsn]
      exact projTableName_keyOf_ne_unresolvedKey t _
  have haux₂ : Decl.AuxRootSynced ⟨new ++ env.consts⟩ :=
    auxRootSynced_append_base_or_proj hC.auxRoot hext fun cn hcn => by
      rcases hnewKind cn hcn with ⟨-, x, -, hk⟩ | ⟨-, x, -, hk⟩ | ⟨tbl, rfl, pos, -, hsn, hfind⟩
      · exact Or.inl (hk ▸ Decl.isBaseKey_keyOf t x)
      · exact Or.inl (hk ▸ Decl.isBaseKey_keyOf t x)
      · exact Or.inr ⟨Core.keyOf t (Core.iprjAddr A pos), by show Ix.Kernel.projTableName tbl.structName = _; rw [hsn],
          Decl.isBaseKey_keyOf t _, hfind⟩
  have hkeys₂ : HashKeyed t ⟨new ++ env.consts⟩ :=
    HashKeyed.append hC.tableWf hC.hashKeyed fun cn hcn => by
      rcases hnewKind cn hcn with ⟨-, x, hx, hk⟩ | ⟨-, x, hx, hk⟩ | ⟨tbl, rfl, -⟩
      · exact Or.inl ⟨x, hk, hsz x hx⟩
      · exact Or.inl ⟨x, hk, hsz x hx⟩
      · exact Or.inr fun y he => keyOf_nonAux t y tbl.structName .projTable he.symm
  exact
    { model := hmodel
      store := hstore
      recShape := Ix.Kernel.Model.recShape_step_noRec hC.store hC.recShape hext.find
        (newSat_append hnoRec)
      thmTyped := Ix.Kernel.Model.thmTyped_step_noThm hext hC.thmTyped (newSat_append hnoThm)
      defnTyped := Decl.defnTyped_step_noBaseDefn hext hC.defnTyped (newSat_append hnoDefn)
      etaTowers := Ix.Kernel.Model.etaTowers_step_noEta hext hC.etaTowers
        (newSat_append fun cn hcn cv caps he heta' => by
          rw [hnoEta cn hcn cv caps he] at heta'; cases heta')
      thmLevels := hlv.1
      storeArR := hlv.2
      strong := hstrong
      fams := fun f hf => (hC.fams f hf).ext hL hext
      complete := by
        intro P cm ip cv caps hf hr hcm hinfo hnat
        cases hold : env.find? (keyOf t P) with
        | some ci =>
          have h₂ := hext.find hold
          rw [hf] at h₂
          obtain rfl := Option.some.inj h₂
          exact hC.complete P cm ip cv caps hold hr hcm hinfo hnat
        | none =>
          exfalso
          rcases find?_append_cases new hf with hm | ho
          · rcases hnewKind _ hm with ⟨-, x, hx, hk⟩ | ⟨⟨_, _, _, h1⟩, -⟩ | ⟨_, h1, -⟩
            · have hP : P = x :=
                Core.keyOf_inj hC.tableWf ((Core.WhnfAux.name_of_find hf).symm.trans hk)
              subst hP
              exact hmod P hx cm ip hcm hinfo hnat
            · cases h1
            · cases h1
          · rw [hold] at ho; cases ho
      completeCtor := by
        intro C cm cp cv nP nF hf hr hcm hinfo hnat
        cases hold : env.find? (keyOf t C) with
        | some ci =>
          have h₂ := hext.find hold
          rw [hf] at h₂
          obtain rfl := Option.some.inj h₂
          exact hC.completeCtor C cm cp cv nP nF hold hr hcm hinfo hnat
        | none =>
          exfalso
          rcases find?_append_cases new hf with hm | ho
          · rcases hnewKind _ hm with ⟨⟨_, _, h1, _⟩, -⟩ | ⟨-, x, hx, hk⟩ | ⟨_, h1, -⟩
            · cases h1
            · have hCeq : C = x :=
                Core.keyOf_inj hC.tableWf ((Core.WhnfAux.name_of_find hf).symm.trans hk)
              subst hCeq
              exact hmodCtor C hx cm cp hcm hinfo hnat
            · cases h1
          · rw [hold] at ho; cases ho
      indBlocks := hind₂
      hashKeyed := hkeys₂
      auxRoot := haux₂
      etaCtorStored := heta.1
      etaShape := heta.2
      etaStable := hES
      unresolved := unresolved_append hC.unresolved hnres
      tableWf := hC.tableWf
      companions := coreCompanions_append_noRec (c := ⟨E, env, t, lim⟩) hC.companions hC.store
        hext hnoRec
      loads := storedLoads_append (c := ⟨E, env, t, lim⟩) hC.loads hext hnres hC.etaStable hloads }

/-! ## Section 4: Modeled recursor block load contract (`ModeledRecsLoadCtx`) -/

/-- Canonical loaded form of one recursor member of a modeled recursor block `crb` (members `rs`,
at `rb`): level count, scope, `rc.k = false`, canonical annotated type, and rules agreeing with
canonical rules on field counts and right-hand sides. -/
structure ModeledRecMemberLoaded (cb : Ixon.Constant) (ms : Array Ixon.MutConst)
    (p : Ixon.RecursorProj) (rc : Ixon.Recursor) (ps : List Ix.Kernel.LevelParam)
    (ty₀ : Core.KExpr) (rules₀ : List (RecRule .anon))
    (cv' : ConstantVal .anon) (rules' : List (RecRule .anon)) : Prop where
  lvls : ps.length = rc.lvls.toNat
  tyBounded : ty₀.looseBVarsBounded 0 = true
  tyLevels : ty₀.allLevelParamsDefined ps = true
  rulesScoped : ∀ rl ∈ rules₀,
    rl.rhs.looseBVarsBounded 0 = true ∧ rl.rhs.allLevelParamsDefined ps = true
  kFalse : rc.k = false
  ty : LoadedReads.canonAnn cb ps ((Ingress.mutsRootOffset ms.toList p.idx.toNat : Nat) : F)
    rc.typ ty₀ = some cv'.type
  rules : ∃ rls,
    LoadedReads.canonRules cb ps rc.k rc.params.toNat
      (((Ingress.mutsRootOffset ms.toList p.idx.toNat : Nat) : F) + 1) rc.rules.toList rules₀ =
      some rls ∧
    List.Forall₂ (fun rl rl' : RecRule .anon => rl'.nfields = rl.nfields ∧ rl'.rhs = rl.rhs)
      rls rules'

/-- Load-contract inputs for a checked modeled recursor block `crb` (members `rs`) at `rb`
installing `new` (only `.recInfo` constants at the block's recursor-projection keys). -/
structure ModeledRecsLoadCtx (C : Core.Ctx) (new : List (ConstantInfo .anon))
    (rb : _root_.Address) (crb : Ixon.Constant) (rs : Array Ixon.MutConst) : Prop where
  wf : C.t.wf = true
  check : C.t.check = .ok ()
  decoded : Ingress.EnvDecoded C.E
  rmuts : crb.info = .muts rs
  recrs : ∀ m ∈ rs.toList, ∃ r, m = .recr r
  rmembers : ∀ i m, rs[i]? = some m →
    recordOf C.E (IxVM.V05.memberAddr rb i m) = some (memberProjection rb i m)
  rrecord : recordOf C.E rb = some crb
  newRec : ∀ cn ∈ new,
    (∃ cv mI rP rls, cn = .recInfo cv mI rP rls) ∧
    ∃ x, ConstAddrOf rb crb x ∧ cn.name = Core.keyOf C.t x
  found : ∀ x, ConstAddrOf rb crb x →
    ∃ ci, (appCtx C new).env.find? (Core.keyOf C.t x) = some ci
  usedRecs : Decl.UsedRefsStored C.t (appCtx C new).env crb
  recForm : ∀ (p : Ixon.RecursorProj) (rc : Ixon.Recursor), p.block = rb →
    rs[p.idx.toNat]? = some (.recr rc) →
    ∃ (ps : List Ix.Kernel.LevelParam) (ty₀ : Core.KExpr)
      (rules₀ : List (RecRule .anon)) (cv' : ConstantVal .anon)
      (rules' : List (RecRule .anon)),
      ps.Perm (List.range ps.length) ∧
      (exprReader C.t (fun x => C.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam ps)
        (blockSelf C.t rb rs)).read rc.typ = .ok ty₀ ∧
      List.Forall₂ (fun (ru : Ixon.RecursorRule) (rl₀ : RecRule .anon) =>
        rl₀.nfields = ru.fields.toNat ∧
        (exprReader C.t (fun x => C.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam ps)
          (blockSelf C.t rb rs)).read ru.rhs = .ok rl₀.rhs) rc.rules.toList rules₀ ∧
      ModeledRecMemberLoaded crb rs p rc ps ty₀ rules₀ cv' rules' ∧
      (appCtx C new).env.find? (Core.keyOf C.t (Core.rprjAddr rb p.idx.toNat)) =
        some (.recInfo ⟨Core.keyOf C.t (Core.rprjAddr rb p.idx.toNat), ps, cv'.type⟩
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat + rc.indices.toNat)
          (rc.params.toNat + rc.motives.toNat + rc.minors.toNat) rules')

section RecsLoad

variable {C : Core.Ctx} {new : List (ConstantInfo .anon)} {rb : _root_.Address}
  {crb : Ixon.Constant} {rs : Array Ixon.MutConst}

private theorem ModeledRecsLoadCtx.rblockStored (hL : ModeledRecsLoadCtx C new rb crb rs) :
    LoadedReads.BlockStored C.t (appCtx C new).env rb rs := by
  intro y hy
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
  obtain ⟨m, hm, hye⟩ := LoadedReads.blockRecurAddrs_get hk
  exact hL.found y (Or.inr ⟨rs, k, m, hL.rmuts, hm, Or.inl hye⟩)

private theorem ModeledRecsLoadCtx.noInd (hL : ModeledRecsLoadCtx C new rb crb rs)
    {cv : ConstantVal .anon} {caps : IndCaps .anon} (h : ConstantInfo.indInfo cv caps ∈ new) :
    False := by
  obtain ⟨⟨_, _, _, _, he⟩, -⟩ := hL.newRec _ h
  cases he

private theorem ModeledRecsLoadCtx.noCtor (hL : ModeledRecsLoadCtx C new rb crb rs)
    {cv : ConstantVal .anon} {nP nF : Nat} (h : ConstantInfo.ctorInfo cv nP nF ∈ new) :
    False := by
  obtain ⟨⟨_, _, _, _, he⟩, -⟩ := hL.newRec _ h
  cases he

private theorem ModeledRecsLoadCtx.noProj (hL : ModeledRecsLoadCtx C new rb crb rs)
    {tbl : ProjTable .anon} (h : ConstantInfo.projInfo tbl ∈ new) : False := by
  obtain ⟨⟨_, _, _, _, he⟩, -⟩ := hL.newRec _ h
  cases he

private theorem ModeledRecsLoadCtx.noFamNew (hL : ModeledRecsLoadCtx C new rb crb rs)
    {b : _root_.Address} {i : Nat} (h : FamNew (appCtx C new).stored new b i) : False := by
  rcases h with ⟨_, _, _, hm⟩ | ⟨_, _, _, _, _, hm⟩
  · exact hL.noInd hm
  · exact hL.noCtor hm

private theorem ModeledRecsLoadCtx.getCI_rprj (hL : ModeledRecsLoadCtx C new rb crb rs)
    {addr ptr : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {a : Bytes.Address}
    (ev : ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs) (good : Core.Good (appCtx C new) cs)
    (ha : Bytes.RepAddressRef Core.addrTy h a addr) {i : Nat} {r : Ixon.Recursor}
    (hget : rs[i]? = some (.recr r)) (hx : Core.ixAddr a = IxVM.V05.memberAddr rb i (.recr r)) :
    ∃ ci, (appCtx C new).env.find? ((appCtx C new).stored.κ (Core.ixAddr a)) = some ci ∧
      Core.CIPtrRep (appCtx C new).stored.κ h' ptr ci := by
  have hrec : recordOf C.E (Core.ixAddr a) = some (memberProjection rb i (.recr r)) := by
    rw [hx]; exact hL.rmembers i _ hget
  have hinfo : (memberProjection rb i (.recr r)).info = .rPrj ⟨i.toUInt64, rb⟩ := rfl
  obtain ⟨rawBytes, c', hh, haddr, hex, -, hres⟩ := Ingress.get_ci_block_trace_spec good.2 ha ev
  obtain ⟨lc, hgetc, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hgetc good.1 rawBytes hh haddr
  have hc : c' = memberProjection rb i (.recr r) := by
    rw [hb, hdec] at hex; exact (Except.ok.inj hex).symm
  have hinfo' : c'.info = .rPrj ⟨i.toUInt64, rb⟩ := (congrArg Ixon.Constant.info hc).trans hinfo
  unfold Ingress.GetCIBlockTraceResult at hres
  rw [hinfo'] at hres
  obtain ⟨-, blkBytes, cb', rs', rc', _, _, _, hhB, haB, hexB, hcb', hms', -⟩ := hres
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hL.rrecord
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB good.1 blkBytes hhB haB
  rw [hbB, hdecB] at hexB
  have e1 : cb' = crb := (Except.ok.inj hexB).symm
  rw [e1] at hcb'
  have e2 : rs' = rs := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hL.rmuts)
  rw [e2] at hms'
  have hm' : rs[i.toUInt64.toNat]? = some (.recr rc') := by
    rw [← Array.getElem?_toList]; exact hms'
  obtain ⟨ps, ty₀, rules₀, cv', rules', hperm, hty, hrules₀, hML, hfind⟩ :=
    hL.recForm ⟨i.toUInt64, rb⟩ rc' rfl hm'
  have hrules : List.Forall₂ (fun (ru : Ixon.RecursorRule) (rl₀ : RecRule .anon) =>
      rl₀.nfields = ru.fields.toNat ∧
      (exprReader C.t (fun x => C.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam ps)
        (blockSelf C.t rb rs)).read ru.rhs = .ok rl₀.rhs ∧
      rl₀.rhs.looseBVarsBounded 0 = true ∧ rl₀.rhs.allLevelParamsDefined ps = true)
      rc'.rules.toList rules₀ :=
    lforall₂_mono_ms (fun ru rl₀ h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩)
      (lforall₂_and_mem_ms hrules₀ hML.rulesScoped)
  have hkOne : rc'.k = true → rc'.rules.size = 1 := fun hk => by
    rw [hML.kFalse] at hk; cases hk
  obtain ⟨haddr', ty', rls, hcT, hcR, -, -, -, hrepS⟩ := LoadedReads.get_ci_rprj_canon hL.check
    good.1 good.2 ha ev hrec hinfo hL.rrecord hL.rmuts hm' hML.lvls hperm hty hML.tyBounded
    hML.tyLevels hrules hkOne
  obtain ⟨rls₂, hcR₂, hagree⟩ := hML.rules
  have e4 : rls = rls₂ := Option.some.inj (hcR.symm.trans hcR₂)
  rw [← e4] at hagree
  have e3 : ty' = cv'.type := Option.some.inj (hcT.symm.trans hML.ty)
  obtain ⟨v, hld, hv⟩ := hrepS (appCtx C new).env C.lim hL.usedRecs hL.rblockStored
  have hkImply : ∀ rl rl', rls = [rl] → rules' = [rl'] → rl.k = true →
      rl'.k = true ∧ rl'.ctorParams = rl.ctorParams := by
    intro rl rl' hrls _ hrlk
    rw [hML.kFalse] at hcR
    have hfalse := canonRules_k_false hcR rl (hrls ▸ List.mem_cons_self)
    rw [hfalse] at hrlk
    cases hrlk
  have hv' := ciRep_recr_rules hv hagree hkImply
  have hxa : Core.ixAddr a = Core.rprjAddr rb i.toUInt64.toNat := haddr'
  rw [e3, hxa] at hv'
  rw [hxa, Core.Ctx.stored_key_of_find (c := appCtx C new) hfind]
  exact ⟨_, hfind, ⟨v, hld, hv'⟩⟩

/-- **All 14 `NewLoads` fields for a checked modeled recursor block** (13 vacuous + `getCI`). -/
theorem ModeledRecsLoadCtx.newLoads (hL : ModeledRecsLoadCtx C new rb crb rs) :
    NewLoads (appCtx C new).stored new where
  getCI := by
    intro addr ptr h h' cs a ev good ha hn
    obtain ⟨cn, hcn, hname⟩ := hn
    obtain ⟨-, x, hx, hx'⟩ := hL.newRec cn hcn
    have hax : Core.ixAddr a = x := Core.keyOf_inj hL.wf (hname.symm.trans hx')
    rcases hx with ⟨-, hs⟩ | ⟨rs', i, m, hinfo', hget, hxm | ⟨ind, j, hind, -, -⟩⟩
    · exact (standalone_not_block hs ⟨rs, hL.rmuts⟩).elim
    · have e : rs' = rs := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.rmuts)
      rw [e] at hget
      obtain ⟨r, rfl⟩ := hL.recrs m (by simpa using Array.mem_of_getElem? hget)
      exact hL.getCI_rprj ev good ha hget (hax.trans hxm)
    · have e : rs' = rs := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.rmuts)
      rw [e] at hget
      obtain ⟨r, hr⟩ := hL.recrs m (by simpa using Array.mem_of_getElem? hget)
      rw [hind] at hr; exact nomatch hr
  getCprj := fun _ _ _ _ _ _ _ _ _ hfam => (hL.noFamNew hfam).elim
  getIprj := fun _ _ _ _ _ _ _ _ hfam => (hL.noFamNew hfam).elim
  inductRecord := by
    intro addr ptr h h' cs a nl ty np ni nc u blk idx ev hn good ha hld
    exfalso
    obtain ⟨cn, hcn, hname⟩ := hn
    obtain ⟨-, x, hx, hx'⟩ := hL.newRec cn hcn
    have hax : Core.ixAddr a = x := Core.keyOf_inj hL.wf (hname.symm.trans hx')
    rcases hx with ⟨-, hs⟩ | ⟨rs', i, m, hinfo', hget, hxm | ⟨ind, j, hind, -, -⟩⟩
    · exact standalone_not_block hs ⟨rs, hL.rmuts⟩
    · have e : rs' = rs := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.rmuts)
      rw [e] at hget
      obtain ⟨r, rfl⟩ := hL.recrs m (by simpa using Array.mem_of_getElem? hget)
      have hrec : recordOf C.E (Core.ixAddr a) = some (memberProjection rb i (.recr r)) := by
        rw [hax, hxm]; exact hL.rmembers i _ hget
      obtain ⟨b, idx', -, -, -, hinfo⟩ :=
        get_ci_induct_record hL.decoded good.1 good.2 ev ha hld hrec
      cases hinfo
    · have e : rs' = rs := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.rmuts)
      rw [e] at hget
      obtain ⟨r, hr⟩ := hL.recrs m (by simpa using Array.mem_of_getElem? hget)
      rw [hind] at hr; exact nomatch hr
  projTables := fun _ _ _ _ _ _ _ _ _ _ _ _ hfam => (hL.noFamNew hfam).elim
  projTablesAt := by
    intro bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i ev good hb ev1 good1 hs hld hb2
      j cvC nP nF hf hm _
    exact (hL.noCtor hm).elim
  unitLike := by
    intro ap ptr h h' cs a nl ty u blk p i b cvT caps cvC nPc ev good ha hld hb hfT hfew hfC hm
    exact (hm.elim hL.noInd hL.noCtor).elim
  unitLikeRaw := by
    intro ap ptr h h' cs a nl ty u blk p i b cvT caps ev good ha hld hb hfT hm _ _ _
    exact (hL.noInd hm).elim
  eta := by
    intro ac b sa i j cvc cvT caps cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1 hfC hcn hpos
      ev good hb hld hfT hmod hsort hnz hrec hsa hm
    exact (hm.elim hL.noCtor hL.noInd).elim
  etaIota := by
    intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps cnP cnF us l ev good hpa hld hb hT hC
      hmulti hrec hpi hnz hm
    exact (hm.elim hL.noInd hL.noCtor).elim
  inductBlock := by
    intro addr ptr h h' cs a b nl ty np ni nc u blk i ev hn good ha hld hb
    exfalso
    obtain ⟨cn, hcn, hname⟩ := hn
    obtain ⟨-, x, hx, hx'⟩ := hL.newRec cn hcn
    have hax : Core.ixAddr a = x := Core.keyOf_inj hL.wf (hname.symm.trans hx')
    rcases hx with ⟨-, hs⟩ | ⟨rs', i', m, hinfo', hget, hxm | ⟨ind, j, hind, -, -⟩⟩
    · exact standalone_not_block hs ⟨rs, hL.rmuts⟩
    · have e : rs' = rs := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.rmuts)
      rw [e] at hget
      obtain ⟨r, rfl⟩ := hL.recrs m (by simpa using Array.mem_of_getElem? hget)
      have hrec : recordOf C.E (Core.ixAddr a) = some (memberProjection rb i' (.recr r)) := by
        rw [hax, hxm]; exact hL.rmembers i' _ hget
      obtain ⟨b', idx', -, -, -, hinfo⟩ :=
        get_ci_induct_record hL.decoded good.1 good.2 ev ha hld hrec
      cases hinfo
    · have e : rs' = rs := Ixon.ConstantInfo.muts.inj (hinfo'.symm.trans hL.rmuts)
      rw [e] at hget
      obtain ⟨r, hr⟩ := hL.recrs m (by simpa using Array.mem_of_getElem? hget)
      rw [hind] at hr; exact nomatch hr
  projCtorTele := by
    intro bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hfC hfT hm
    exact (hm.elim hL.noCtor hL.noProj).elim
  projFire := fun _ _ hm => (hL.noProj hm).elim
  ctorIndRes := fun _ _ _ _ _ _ _ _ hm => (hL.noCtor hm).elim

end RecsLoad

/-! ## Section 5: Fold-clause preservation for a modeled recursor block -/

/-- **A checked modeled recursor block keeps `FoldClauseWith` at the same registry `Reg`.**
`new` consists solely of `.recInfo` constants at `ConstAddrOf rb crb`. -/
theorem FoldClauseWith.modeledRecsStep {L : Env .anon → NativeFam .anon → Prop}
    (hL : LinkLaws L) {t : Ix.Kernel.RoleTable} {E : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop} {new : List (ConstantInfo .anon)}
    {rb : _root_.Address} {crb : Ixon.Constant}
    (hC : FoldClauseWith.{u} L t E lim env Reg)
    (hext : EnvExt env ⟨new ++ env.consts⟩)
    (hmodel : ∀ (V : Type u) [Ix.Kernel.SetTheory V], EnvModelNU V .verified ⟨new ++ env.consts⟩ Reg)
    (hstore : Ix.Kernel.Open.StoreInv ⟨new ++ env.consts⟩)
    (hrecShape : Ix.Kernel.Model.RecShape ⟨new ++ env.consts⟩)
    (hlv : LvClauses ⟨new ++ env.consts⟩)
    (hnewRec : ∀ cn ∈ new,
      (∃ cv mI rP rls, cn = .recInfo cv mI rP rls) ∧
      ∃ x, ConstAddrOf rb crb x ∧ cn.name = Core.keyOf t x)
    (hsz : ∀ x, ConstAddrOf rb crb x → x.hash.size = 32)
    (hrecs : ∀ cv mI rP rls, ConstantInfo.recInfo cv mI rP rls ∈ new →
      ModeledRecCompanionFacts ⟨E, ⟨new ++ env.consts⟩, t, lim⟩ cv mI rP rls)
    (hloads : NewLoads (appCtx ⟨E, env, t, lim⟩ new).stored new) :
    FoldClauseWith.{u} L t E lim ⟨new ++ env.consts⟩ Reg := by
  have hnoInd : ∀ cn ∈ new, ∀ cv caps, cn ≠ .indInfo cv caps := fun cn hcn _ _ he => by
    obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hnewRec cn hcn; rw [h1] at he; cases he
  have hnoCtor : ∀ cn ∈ new, ∀ cv nP nF, cn ≠ .ctorInfo cv nP nF := fun cn hcn _ _ _ he => by
    obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hnewRec cn hcn; rw [h1] at he; cases he
  have hnoThm : ∀ cn ∈ new, Ix.Kernel.Model.NotThm cn := fun cn hcn _ _ he => by
    obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hnewRec cn hcn; rw [h1] at he; cases he
  have hnoDefn : ∀ cn ∈ new, Decl.NotBaseDefn cn := fun cn hcn _ _ _ _ he => by
    obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hnewRec cn hcn; rw [h1] at he; cases he
  have hnoProj : ∀ cn ∈ new, Ix.Kernel.Model.NotProj cn := fun cn hcn _ he => by
    obtain ⟨⟨_, _, _, _, h1⟩, -⟩ := hnewRec cn hcn; rw [h1] at he; cases he
  have hnoEta : ∀ cn ∈ new, Decl.NoEtaInd cn := fun cn hcn cv caps he =>
    (hnoInd cn hcn cv caps he).elim
  have heta := Decl.etaShape_step_noEta hext hC.etaCtorStored hC.etaShape (newSat_append hnoEta)
  have hES := etaStable_append_noEta hC.etaStable hC.etaCtorStored hext hnoEta
  have hnres : ∀ cn ∈ new, cn.name ≠ Core.unresolvedKey := fun cn hcn => by
    obtain ⟨-, x, -, hk⟩ := hnewRec cn hcn
    rw [hk]; exact Core.Resolved.ne
  have haux₂ : Decl.AuxRootSynced ⟨new ++ env.consts⟩ :=
    auxRootSynced_append_base_or_proj hC.auxRoot hext fun cn hcn => by
      obtain ⟨-, x, -, hk⟩ := hnewRec cn hcn
      exact Or.inl (hk ▸ Decl.isBaseKey_keyOf t x)
  have hkeys₂ : HashKeyed t ⟨new ++ env.consts⟩ :=
    HashKeyed.append hC.tableWf hC.hashKeyed fun cn hcn => by
      obtain ⟨-, x, hx, hk⟩ := hnewRec cn hcn
      exact Or.inl ⟨x, hk, hsz x hx⟩
  exact
    { model := hmodel
      store := hstore
      recShape := hrecShape
      thmTyped := Ix.Kernel.Model.thmTyped_step_noThm hext hC.thmTyped (newSat_append hnoThm)
      defnTyped := Decl.defnTyped_step_noBaseDefn hext hC.defnTyped (newSat_append hnoDefn)
      etaTowers := Ix.Kernel.Model.etaTowers_step_noEta hext hC.etaTowers
        (newSat_append fun cn hcn cv caps he _ => (hnoInd cn hcn cv caps he).elim)
      thmLevels := hlv.1
      storeArR := hlv.2
      strong := Decl.strongEnvProps_step_noProj hext.find hC.strong (newSat_append hnoProj)
      fams := fun f hf => (hC.fams f hf).ext hL hext
      complete := by
        intro P cm ip cv caps hf hr hcm hinfo hnat
        rcases find?_append_cases new hf with hm | ho
        · exact (hnoInd _ hm cv caps rfl).elim
        · exact hC.complete P cm ip cv caps ho hr hcm hinfo hnat
      completeCtor := by
        intro C cm cp cv nP nF hf hr hcm hinfo hnat
        rcases find?_append_cases new hf with hm | ho
        · exact (hnoCtor _ hm cv nP nF rfl).elim
        · exact hC.completeCtor C cm cp cv nP nF ho hr hcm hinfo hnat
      indBlocks := hC.indBlocks.step_noIndCtor hext
        (fun k cv caps hf hold => by
          rcases find?_append_cases new hf with hm | ho
          · exact hnoInd _ hm cv caps rfl
          · rw [hold] at ho; cases ho)
        (fun k cv nP nF hf hold => by
          rcases find?_append_cases new hf with hm | ho
          · exact hnoCtor _ hm cv nP nF rfl
          · rw [hold] at ho; cases ho)
      hashKeyed := hkeys₂
      auxRoot := haux₂
      etaCtorStored := heta.1
      etaShape := heta.2
      etaStable := hES
      unresolved := unresolved_append hC.unresolved hnres
      tableWf := hC.tableWf
      companions := coreCompanions_append_recs (c := ⟨E, env, t, lim⟩) hC.companions hC.store
        hext hrecs
      loads := storedLoads_append (c := ⟨E, env, t, lim⟩) hC.loads hext hnres hC.etaStable hloads }

end IxVM.Refinement.Typing
