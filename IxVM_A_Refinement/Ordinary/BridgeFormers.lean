import IxVM_A_Refinement.Ordinary.ExtractFormers

/-! # Bridging `check_originals` and `peers_agree` to `BlockIndsRunJ` and `checkBlockIdxSorts`

Combines `ExtractFormers.formerCores_of_check_originals`, `ExtractFormers.peers_agree_spec`,
and `ExtractFormers.blockIndsRunJ_and_idxSorts_of_formerCores` into an **unconditional**
theorem (`blockIndsRunJ_and_idxSorts_of_check_originals_and_peers`) producing sound
`OracleTables` (`T`) together with `BlockIndsRunJ (oracleOps T) rulesJ`, `EnvExt`, and
`checkBlockIdxSorts` — for all `nP : Nat` and all universe levels, with no bridge hypotheses
and no fuel cap. -/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevel)
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 60000

/-! ## Section 1: Parameter-agreement helpers -/

/-- For `nP ≤ 1`, `Decl.StructDomsShared` unconditionally implies `ParamsAgree`. -/
theorem paramsAgree_of_structDomsShared_le_one {env : Env .anon} {nP : Nat}
    {ty0 ty : Expr .anon} (hle : nP ≤ 1)
    (hshared : Decl.StructDomsShared env ty0 ty nP) :
    ParamsAgree env nP ty0 ty := by
  match nP, hle with
  | 0, _ => exact paramsAgree_zero env ty0 ty
  | 1, _ => exact paramsAgree_of_structDomsShared_one hshared

private theorem forall₂_getElem_bf {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), R (xs[i]'hx) (ys[i]'hy)
  | [], [], .nil, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | _ :: _, _ :: _, .cons h _, 0, _, _ => h
  | _ :: _, _ :: _, .cons _ htail, i + 1, hx, hy =>
    forall₂_getElem_bf htail i (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem forall₂_map_left_bf {α β γ : Type} {f : α → β} {R : β → γ → Prop} :
    ∀ {xs : List α} {zs : List γ},
      List.Forall₂ (fun x z => R (f x) z) xs zs →
      List.Forall₂ R (xs.map f) zs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h t => .cons h (forall₂_map_left_bf t)

/-! ## Section 2: Canonical former binder alignment & unconditional `BlockIndsRunJ` + `checkBlockIdxSorts` bridge -/

/-- Every member's annotated former type in `cvTas` equals the canonical binder annotation
from the block record `(src, ms)` at its root offset. -/
def FormerCanonAligned (src : Ixon.Constant) (ms : Array Ixon.MutConst)
    (data : List Declared.Member) (cvTas : List (ConstantVal .anon)) : Prop :=
  ∀ j (hj : j < data.length) (hcv : j < cvTas.length) (ind : Ixon.Inductive),
    ms[j]? = some (.indc ind) →
    canonBinderAnn src ind.lvls.toNat
      ((Ingress.mutsRootOffset ms.toList j : Nat) : F) ind.typ (data[j]'hj).type =
      some (cvTas[j]'hcv).type

/-- Store-level former canonical binder alignment at block address `B`. -/
def FormerCanonAlignedAt (E₀ : Ixon.Env) (B : _root_.Address)
    (data : List Declared.Member) (cvTas : List (ConstantVal .anon)) : Prop :=
  ∀ src ms, Ix.Cert.recordAt E₀ B = some src → src.info = .muts ms →
    FormerCanonAligned src ms data cvTas

/-- **Unconditional Stage 1 + Stage 6 bridge**: combine `KernelModeled::check_originals` and
`KernelModeled::peers_agree` at a store-consistent `ScopedCtx` to establish
`BlockIndsRunJ rulesJ`, `FormerCanonAligned`, `EnvExt`, and `checkBlockIdxSorts` for all
parameter counts `p₀.nP : Nat` and all universe levels. -/
theorem blockIndsRunJ_and_idxSorts_of_check_originals_and_peers
    {c : ScopedCtx} [c.TableKeyed]
    {calls csOrig csPeers : List (Call F)}
    {h₀ h₀' h₁ h₁' : Heap F} {b : ByteAddr}
    {rc₀ block originals np₀ nl₀ outOrig : SV}
    {rc₁ typeAddrs nl₁ lvl0 outPeers : SV} {ℓ0 : KLevel}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {inds : List Ixon.Inductive} {xs : List ByteAddr}
    {m0 : Declared.Member} {dataRest : List Declared.Member}
    {blob : _root_.Address → Option ByteArray}
    {p₀ : BlockParts .anon} {isRec : Bool}
    (ht : c.t.check = .ok ())
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hrc₀ : Core.RCRep c.t c.lim h₀ rc₀)
    (hrc₁ : Core.RCRep c.t c.lim h₁ rc₁)
    (hlvl0 : RepKLevel h₁ ℓ0 lvl0)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (order : ms.toList = inds.map .indc)
    (projected : ∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩))
    (base : AddressRef h₀ b block)
    (repXs₀ : RepList addrListEnum AddressRef h₀ xs originals)
    (repXs₁ : RepList addrListEnum AddressRef h₁ xs typeAddrs)
    (xsLen : xs.length = ms.size)
    (xsNames : xs.map ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m)))
    (insideOrig : ∀ cl ∈ csOrig, cl ∈ calls)
    (runOrig : ObsFn Obs.W "KernelModeled::check_originals"
      [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig)
    (insidePeers : ∀ cl ∈ csPeers, cl ∈ calls)
    (runPeers : ObsFn Obs.W "KernelModeled::peers_agree"
      [rc₁, typeAddrs, nl₁, lvl0] h₁ outPeers h₁' csPeers)
    (hpMembers : p₀.members = (m0 :: dataRest).map Declared.Member.shape)
    (hlps : ∀ m ∈ dataRest, m.raw.lvls = m0.raw.lvls)
    (hdecl : ∀ j (hj : j < (m0 :: dataRest).length),
      ∃ ind, inds[j]? = some ind ∧
        p₀.nP = ind.params.toNat ∧
        (m0 :: dataRest)[j].key = Core.keyOf c.t (memberAddr (ixAddr b) j (.indc ind)) ∧
        (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
        (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ =
          .ok (m0 :: dataRest)[j].type)
    (hfresh : ∀ m ∈ (m0 :: dataRest), c.env.find? m.key = none)
    (hres : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false) :
    ∃ (T : OracleTables) (tyA0 : Expr .anon) (s0 : Level)
      (annsRest : List (Expr .anon × Level)),
      OracleSound T ∧
      FormerCore c.env p₀.nP m0.shape tyA0 s0 ∧
      List.Forall₂ (fun ms a => FormerCore c.env p₀.nP ms a.1 a.2)
        (dataRest.map Declared.Member.shape) annsRest ∧
      (∀ a ∈ annsRest,
        ParamsAgreeJ c.env p₀.nP tyA0 a.1 ∧
        (∀ φ : LevelParam → Nat, Level.eval φ a.2 = Level.eval φ s0)) ∧
      let cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2))
        (dataRest.map Declared.Member.shape) annsRest
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 c.env
      FormerCanonAligned src ms (m0 :: dataRest) cvTas ∧
      BlockIndsRunJ rulesJ c.env p₀ isRec env₁ cvTas p₁ ∧
      EnvExt c.env env₁ ∧
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length := by
  let data := m0 :: dataRest
  obtain ⟨anns, hanns, hcanons⟩ := formerCores_of_check_originals ht hstore hef hlf hgood hrc₀
    hbd unique cover hash owner decoded shape small order projected base repXs₀ xsLen xsNames
    insideOrig runOrig hdecl hfresh hres
  cases hanns with
  | cons h0Pair hrestPairs =>
    rename_i a0 annsRest
    obtain ⟨tyA0, s0⟩ := a0
    obtain ⟨h0Core, h0Ann⟩ := h0Pair
    obtain ⟨ind0, h0Ind, _, _, h0Raw, _⟩ := hdecl 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0Raw
    have h0Idx : m0.shape.nIdx = ind0.indices.toNat := by
      simp [Declared.Member.shape, h0Raw, Ix.Kernel.Reader.indRecordOf]
    obtain ⟨bs0, h0Strip⟩ := h0Core.tele
    obtain ⟨bs0A, h0StripA⟩ := stripPis_sort_of_annot (p₀.nP + m0.shape.nIdx) h0Core.ann h0Strip
    obtain ⟨tbs0, tbody0, _, hst0P, _⟩ := stripPis_split p₀.nP m0.shape.nIdx h0StripA
    rw [h0Idx] at h0Strip
    have hcanon0 : canonBinderAnn src ind0.lvls.toNat
        ((Ingress.mutsRootOffset ms.toList 0 : Nat) : F) ind0.typ m0.type = some tyA0 :=
      hcanons 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) h0Ind
    have hdeclPeers : ∀ j (hj : j < data.length),
        ∃ ind, inds[j]? = some ind ∧
          p₀.nP = ind.params.toNat ∧
          (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ =
            .ok data[j].type ∧
          data[j].type.looseBVarsBounded 0 = true ∧
          data[j].type.allLevelParamsDefined (List.range ind.lvls.toNat) = true := by
      intro j hj
      obtain ⟨ind, hInd, hnp, _, hRaw, hRead⟩ := hdecl j hj
      have hjCore : ∃ a : Expr .anon × Level, FormerCore c.env p₀.nP data[j].shape a.1 a.2 := by
        cases j with
        | zero => exact ⟨(tyA0, s0), h0Core⟩
        | succ k =>
          have hkD : k < dataRest.length := Nat.lt_of_succ_lt_succ hj
          have hkA : k < annsRest.length := hrestPairs.length_eq ▸ hkD
          exact ⟨annsRest[k]'hkA, (forall₂_getElem_bf hrestPairs k hkD hkA).1⟩
      obtain ⟨a, hCore⟩ := hjCore
      have hLpsEq : data[j].shape.cvT.levelParams = List.range ind.lvls.toNat := by
        simp [data, Declared.Member.shape, Declared.Member.cv, hRaw, Ix.Kernel.Reader.indRecordOf]
      exact ⟨ind, hInd, hnp, hRead, hCore.bounded, hLpsEq ▸ hCore.lpsRaw⟩
    have hpeers := peers_agree_spec ht hef hlf hgood hrc₁ hlvl0 hbd unique cover hash owner
      decoded shape small order projected repXs₁ xsLen xsNames insidePeers runPeers
      (m0 := m0) (ind0 := ind0) (bs0 := bs0) (s0 := s0) rfl h0Ind h0Strip hdeclPeers
    have hrestCores : List.Forall₂ (fun ms a => FormerCore c.env p₀.nP ms a.1 a.2)
        (dataRest.map Declared.Member.shape) annsRest :=
      forall₂_map_left_bf (hrestPairs.imp fun _ _ h => h.1)
    have hlpsShapes : ∀ ms ∈ dataRest.map Declared.Member.shape,
        ms.cvT.levelParams = m0.shape.cvT.levelParams := by
      intro ms hms
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
      simp [Declared.Member.shape, Declared.Member.cv, hlps m hm]
    have hagree : ∀ a ∈ annsRest,
        ParamsAgreeJ c.env p₀.nP tyA0 a.1 ∧
        (∀ φ : LevelParam → Nat, Level.eval φ a.2 = Level.eval φ s0) := by
      intro a ha
      obtain ⟨k, hkA, rfl⟩ := List.mem_iff_getElem.mp ha
      have hkD : k < dataRest.length := hrestPairs.length_eq.symm ▸ hkA
      have hk1 : k + 1 < data.length := Nat.succ_lt_succ hkD
      obtain ⟨hCoreK, hAnnK⟩ := forall₂_getElem_bf hrestPairs k hkD hkA
      obtain ⟨indK, hIndK, _, _, hRawK, _⟩ := hdecl (k + 1) hk1
      simp only [List.getElem_cons_succ] at hRawK
      have hIdxK : dataRest[k].shape.nIdx = indK.indices.toNat := by
        simp [Declared.Member.shape, hRawK, Ix.Kernel.Reader.indRecordOf]
      obtain ⟨bsK, hStripK⟩ := hCoreK.tele
      obtain ⟨bsKA, hStripKA⟩ := stripPis_sort_of_annot (p₀.nP + dataRest[k].shape.nIdx) hCoreK.ann hStripK
      obtain ⟨cbsK, cbodyK, _, hstKP, _⟩ := stripPis_split p₀.nP dataRest[k].shape.nIdx hStripKA
      rw [hIdxK] at hStripK
      obtain ⟨hlvK, hpaK⟩ := hpeers (k + 1) hk1 hIndK hStripK
      refine ⟨?_, hlvK⟩
      by_cases hnp0 : p₀.nP = 0
      · rw [hnp0]
        exact paramsAgreeJ_zero c.env tyA0 annsRest[k].1
      · have hnpPos : 0 < p₀.nP := Nat.pos_of_ne_zero hnp0
        obtain ⟨tyA0', tyAk', _, _, hcan0', hcanK', hshared⟩ := hpaK hnpPos (Nat.zero_lt_succ k)
        have heq0 : tyA0' = tyA0 := Option.some.inj (hcan0'.symm.trans hcanon0)
        have hcanonK : canonBinderAnn src indK.lvls.toNat
            ((Ingress.mutsRootOffset ms.toList (k + 1) : Nat) : F) indK.typ dataRest[k].type =
            some annsRest[k].1 :=
          hcanons (k + 1) hk1 (Nat.succ_lt_succ hkA) hIndK
        have heqK : tyAk' = annsRest[k].1 := Option.some.inj (hcanK'.symm.trans hcanonK)
        subst heq0 heqK
        exact paramsAgreeJ_of_structDomsShared hshared ⟨tbs0, tbody0, hst0P⟩ ⟨cbsK, cbodyK, hstKP⟩
          (Decl.annotates_hasFvar_false hAnnK hCoreK.noFvar)
    have _ := hlps
    obtain ⟨T, hT, hinds, hext, isorts, hisorts, hisLen⟩ :=
      blockIndsRunJ_and_idxSorts_of_formerCores (isRec := isRec)
        (by simpa [List.map_cons] using hpMembers) h0Core hrestCores hagree
    let cvTa0' : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
    let cvsRest' := List.zipWith (fun (msh : MemberShape .anon) (a : Expr .anon × Level) =>
        ({ msh.cvT with type := a.1 }, a.2))
      (dataRest.map Declared.Member.shape) annsRest
    let cvTas' : List (ConstantVal .anon) := cvTa0' :: cvsRest'.map (·.1)
    have haligned : FormerCanonAligned src ms (m0 :: dataRest) cvTas' := by
      intro j hj hcv ind_j hmsJ
      have hindJ : inds[j]? = some ind_j := by
        rw [← Array.getElem?_toList, order, List.getElem?_map] at hmsJ
        cases hi : inds[j]? with
        | none => rw [hi] at hmsJ; exact nomatch hmsJ
        | some ind' =>
          rw [hi] at hmsJ
          simp only [Option.map_some, Option.some.injEq, Ixon.MutConst.indc.injEq] at hmsJ
          subst hmsJ; rfl
      cases j with
      | zero =>
        have h0Eq : ind_j = ind0 := Option.some.inj (hindJ.symm.trans h0Ind)
        subst h0Eq
        exact hcanon0
      | succ i =>
        have hiD : i < dataRest.length := Nat.lt_of_succ_lt_succ hj
        have hiA : i < annsRest.length := hrestPairs.length_eq ▸ hiD
        have hcvTy : (cvTas'[i + 1]'hcv).type = (annsRest[i]'hiA).1 := by
          simp [cvTas', cvsRest']
        rw [hcvTy]
        exact hcanons (i + 1) hj (Nat.succ_lt_succ hiA) hindJ
    exact ⟨T, tyA0, s0, annsRest, hT, h0Core, hrestCores, hagree, haligned, hinds, hext, isorts, hisorts, hisLen⟩

/-! ## Section 3: Legacy `checkBlockInds` combined bridge theorem -/

/-- Combine `KernelModeled::check_originals` and `KernelModeled::peers_agree` at a
store-consistent `ScopedCtx` to construct sound `OracleTables` and run both
`checkBlockInds` and `checkBlockIdxSorts`, parameterized by the two explicit bridges
(`hLvBridge` and `hParamsBridge`) from `peers_agree` to `checkBlockAgree`. -/
theorem checkBlockInds_and_idxSorts_of_check_originals_and_peers
    {c : ScopedCtx} [c.TableKeyed]
    {calls csOrig csPeers : List (Call F)}
    {h₀ h₀' h₁ h₁' : Heap F} {b : ByteAddr}
    {rc₀ block originals np₀ nl₀ outOrig : SV}
    {rc₁ typeAddrs nl₁ lvl0 outPeers : SV} {ℓ0 : KLevel}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {inds : List Ixon.Inductive} {xs : List ByteAddr}
    {m0 : Declared.Member} {dataRest : List Declared.Member}
    {blob : _root_.Address → Option ByteArray}
    {p₀ : BlockParts .anon} {isRec : Bool}
    (ht : c.t.check = .ok ())
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hrc₀ : Core.RCRep c.t c.lim h₀ rc₀)
    (hrc₁ : Core.RCRep c.t c.lim h₁ rc₁)
    (hlvl0 : RepKLevel h₁ ℓ0 lvl0)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (order : ms.toList = inds.map .indc)
    (projected : ∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩))
    (base : AddressRef h₀ b block)
    (repXs₀ : RepList addrListEnum AddressRef h₀ xs originals)
    (repXs₁ : RepList addrListEnum AddressRef h₁ xs typeAddrs)
    (xsLen : xs.length = ms.size)
    (xsNames : xs.map ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m)))
    (insideOrig : ∀ cl ∈ csOrig, cl ∈ calls)
    (runOrig : ObsFn Obs.W "KernelModeled::check_originals"
      [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig)
    (insidePeers : ∀ cl ∈ csPeers, cl ∈ calls)
    (runPeers : ObsFn Obs.W "KernelModeled::peers_agree"
      [rc₁, typeAddrs, nl₁, lvl0] h₁ outPeers h₁' csPeers)
    (hpMembers : p₀.members = (m0 :: dataRest).map Declared.Member.shape)
    (hlps : ∀ m ∈ dataRest, m.raw.lvls = m0.raw.lvls)
    (hdecl : ∀ j (hj : j < (m0 :: dataRest).length),
      ∃ ind, inds[j]? = some ind ∧
        p₀.nP = ind.params.toNat ∧
        (m0 :: dataRest)[j].key = Core.keyOf c.t (memberAddr (ixAddr b) j (.indc ind)) ∧
        (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
        (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ =
          .ok (m0 :: dataRest)[j].type)
    (hfresh : ∀ m ∈ (m0 :: dataRest), c.env.find? m.key = none)
    (hres : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false)
    (hLvBridge : ∀ (j : Nat) (hj : j < (m0 :: dataRest).length)
      (ind0 ind : Ixon.Inductive) (bs0 bs : List (Expr .anon × BinderMeta)) (s0 s : Level),
      0 < j →
      inds[0]? = some ind0 →
      inds[j]? = some ind →
      m0.type.stripPis (p₀.nP + ind0.indices.toNat) = some (bs0, .sort s0) →
      (m0 :: dataRest)[j].type.stripPis (p₀.nP + ind.indices.toNat) = some (bs, .sort s) →
      Core.LvEq s s0 →
      Level.isEquiv s s0 = some true)
    (hParamsBridge : ∀ (j : Nat) (hj : j < (m0 :: dataRest).length)
      (tyA0 tyAj : Expr .anon),
      0 < p₀.nP → 0 < j →
      Annotates tyA0 m0.type →
      Annotates tyAj (m0 :: dataRest)[j].type →
      (∃ tyA0' tyAj',
        Annotates tyA0' m0.type ∧
        Annotates tyAj' (m0 :: dataRest)[j].type ∧
        Decl.StructDomsShared c.env tyA0' tyAj' p₀.nP) →
      ParamsAgree c.env p₀.nP tyA0 tyAj) :
    ∃ (T : OracleTables) (tyA0 : Expr .anon) (s0 : Level)
      (annsRest : List (Expr .anon × Level)),
      OracleSound T ∧
      FormerOk T c.env p₀.nP m0.shape tyA0 s0 ∧
      List.Forall₂ (fun ms a => FormerOk T c.env p₀.nP ms a.1 a.2)
        (dataRest.map Declared.Member.shape) annsRest ∧
      (∀ a ∈ annsRest,
        ParamsAgree c.env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true) ∧
      let cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2))
        (dataRest.map Declared.Member.shape) annsRest
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 c.env
      checkBlockInds (oracleOps T) c.env p₀ isRec = .ok (env₁, cvTas, p₁) ∧
      EnvExt c.env env₁ ∧
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length := by
  let data := m0 :: dataRest
  obtain ⟨anns, hanns, hcan⟩ := formerCores_of_check_originals ht hstore hef hlf hgood hrc₀
    hbd unique cover hash owner decoded shape small order projected base repXs₀ xsLen xsNames
    insideOrig runOrig hdecl hfresh hres
  clear hcan
  cases hanns with
  | cons h0Pair hrestPairs =>
    rename_i a0 annsRest
    obtain ⟨tyA0, s0⟩ := a0
    obtain ⟨h0Core, h0Ann⟩ := h0Pair
    have hlenAll : data.length = (annsRest.length + 1) := by
      have := hrestPairs.length_eq
      simp [data, this]
    -- Extract member 0's `ind0` and `stripPis` witness for `peers_agree_spec`
    obtain ⟨ind0, h0Ind, _, _, h0Raw, _⟩ := hdecl 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at h0Raw
    have h0Idx : m0.shape.nIdx = ind0.indices.toNat := by
      simp [Declared.Member.shape, h0Raw, Ix.Kernel.Reader.indRecordOf]
    obtain ⟨bs0, h0Strip⟩ := h0Core.tele
    rw [h0Idx] at h0Strip
    have hdeclPeers : ∀ j (hj : j < data.length),
        ∃ ind, inds[j]? = some ind ∧
          p₀.nP = ind.params.toNat ∧
          (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ =
            .ok data[j].type ∧
          data[j].type.looseBVarsBounded 0 = true ∧
          data[j].type.allLevelParamsDefined (List.range ind.lvls.toNat) = true := by
      intro j hj
      obtain ⟨ind, hInd, hnp, _, hRaw, hRead⟩ := hdecl j hj
      have hjCore : ∃ a : Expr .anon × Level, FormerCore c.env p₀.nP data[j].shape a.1 a.2 := by
        cases j with
        | zero => exact ⟨(tyA0, s0), h0Core⟩
        | succ k =>
          have hkD : k < dataRest.length := Nat.lt_of_succ_lt_succ hj
          have hkA : k < annsRest.length := hrestPairs.length_eq ▸ hkD
          exact ⟨annsRest[k]'hkA, (forall₂_getElem_bf hrestPairs k hkD hkA).1⟩
      obtain ⟨a, hCore⟩ := hjCore
      have hLpsEq : data[j].shape.cvT.levelParams = List.range ind.lvls.toNat := by
        simp [data, Declared.Member.shape, Declared.Member.cv, hRaw, Ix.Kernel.Reader.indRecordOf]
      exact ⟨ind, hInd, hnp, hRead, hCore.bounded, hLpsEq ▸ hCore.lpsRaw⟩
    have hpeers := peers_agree_spec ht hef hlf hgood hrc₁ hlvl0 hbd unique cover hash owner
      decoded shape small order projected repXs₁ xsLen xsNames insidePeers runPeers
      (m0 := m0) (ind0 := ind0) (bs0 := bs0) (s0 := s0) rfl h0Ind h0Strip hdeclPeers
    have hrestCores : List.Forall₂ (fun ms a => FormerCore c.env p₀.nP ms a.1 a.2)
        (dataRest.map Declared.Member.shape) annsRest :=
      forall₂_map_left_bf (hrestPairs.imp fun _ _ h => h.1)
    have hlpsShapes : ∀ ms ∈ dataRest.map Declared.Member.shape,
        ms.cvT.levelParams = m0.shape.cvT.levelParams := by
      intro ms hms
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hms
      simp [Declared.Member.shape, Declared.Member.cv, hlps m hm]
    have hagree : ∀ a ∈ annsRest,
        ParamsAgree c.env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true := by
      intro a ha
      obtain ⟨k, hkA, rfl⟩ := List.mem_iff_getElem.mp ha
      have hkD : k < dataRest.length := hrestPairs.length_eq.symm ▸ hkA
      have hk1 : k + 1 < data.length := Nat.succ_lt_succ hkD
      obtain ⟨hCoreK, hAnnK⟩ := forall₂_getElem_bf hrestPairs k hkD hkA
      obtain ⟨indK, hIndK, _, _, hRawK, _⟩ := hdecl (k + 1) hk1
      simp only [List.getElem_cons_succ] at hRawK
      have hIdxK : dataRest[k].shape.nIdx = indK.indices.toNat := by
        simp [Declared.Member.shape, hRawK, Ix.Kernel.Reader.indRecordOf]
      obtain ⟨bsK, hStripK⟩ := hCoreK.tele
      rw [hIdxK] at hStripK
      obtain ⟨hlvK, hpaK⟩ := hpeers (k + 1) hk1 hIndK hStripK
      refine ⟨?_, hLvBridge (k + 1) hk1 ind0 indK bs0 bsK s0 annsRest[k].2
        (Nat.zero_lt_succ k) h0Ind hIndK h0Strip hStripK hlvK⟩
      by_cases hnp0 : p₀.nP = 0
      · rw [hnp0]
        exact paramsAgree_zero c.env tyA0 annsRest[k].1
      · have hnpPos : 0 < p₀.nP := Nat.pos_of_ne_zero hnp0
        have hpaEx : ∃ tyA0' tyAj',
            Annotates tyA0' m0.type ∧
            Annotates tyAj' (m0 :: dataRest)[k + 1].type ∧
            Decl.StructDomsShared c.env tyA0' tyAj' p₀.nP := by
          obtain ⟨tyA0', tyAj', h1, h2, _, _, h3⟩ := hpaK hnpPos (Nat.zero_lt_succ k)
          exact ⟨tyA0', tyAj', h1, h2, h3⟩
        exact hParamsBridge (k + 1) hk1 tyA0 annsRest[k].1 hnpPos (Nat.zero_lt_succ k)
          h0Ann hAnnK hpaEx
    obtain ⟨T, annsRest', hT, h0Ok, hrestOk, hagree', hinds, hext, isorts, hisorts, hisLen⟩ :=
      formers_and_idxSorts_of_formerCores (isRec := isRec)
        (by simpa [List.map_cons] using hpMembers) hlpsShapes h0Core hrestCores hagree
    exact ⟨T, tyA0, s0, annsRest', hT, h0Ok, hrestOk, hagree', hinds, hext, isorts, hisorts, hisLen⟩

/-! ## Section 3: Unconditional corollaries -/

/-- Unconditional 1-member corollary: for a single-member block (`data = [m0]`),
`check_originals` alone suffices — no `peers_agree` call and no bridge hypotheses are needed. -/
theorem checkBlockInds_and_idxSorts_of_single_member
    {c : ScopedCtx} [c.TableKeyed]
    {calls csOrig : List (Call F)}
    {h₀ h₀' : Heap F} {b : ByteAddr}
    {rc₀ block originals np₀ nl₀ outOrig : SV}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {inds : List Ixon.Inductive} {xs : List ByteAddr}
    {m0 : Declared.Member}
    {blob : _root_.Address → Option ByteArray}
    {p₀ : BlockParts .anon} {isRec : Bool}
    (ht : c.t.check = .ok ())
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hrc₀ : Core.RCRep c.t c.lim h₀ rc₀)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (order : ms.toList = inds.map .indc)
    (projected : ∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩))
    (base : AddressRef h₀ b block)
    (repXs₀ : RepList addrListEnum AddressRef h₀ xs originals)
    (xsLen : xs.length = ms.size)
    (xsNames : xs.map ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m)))
    (insideOrig : ∀ cl ∈ csOrig, cl ∈ calls)
    (runOrig : ObsFn Obs.W "KernelModeled::check_originals"
      [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig)
    (hpMembers : p₀.members = [m0.shape])
    (hdecl : ∃ ind, inds[0]? = some ind ∧
      p₀.nP = ind.params.toNat ∧
      m0.key = Core.keyOf c.t (memberAddr (ixAddr b) 0 (.indc ind)) ∧
      m0.raw = Ix.Kernel.Reader.indRecordOf ind ∧
      (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ = .ok m0.type)
    (hfresh : c.env.find? m0.key = none)
    (hres : reservedBasisNames.contains m0.key = false) :
    ∃ (T : OracleTables) (tyA0 : Expr .anon) (s0 : Level),
      OracleSound T ∧
      FormerOk T c.env p₀.nP m0.shape tyA0 s0 ∧
      let cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
      let cvTas := [cvTa0]
      let p₁ := p₀.toBlockShape.withSorts s0 [s0]
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 c.env
      checkBlockInds (oracleOps T) c.env p₀ isRec = .ok (env₁, cvTas, p₁) ∧
      EnvExt c.env env₁ ∧
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length := by
  have hdeclList : ∀ j (hj : j < [m0].length),
      ∃ ind, inds[j]? = some ind ∧
        p₀.nP = ind.params.toNat ∧
        ([m0] : List Declared.Member)[j].key = Core.keyOf c.t (memberAddr (ixAddr b) j (.indc ind)) ∧
        ([m0] : List Declared.Member)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
        (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ =
          .ok ([m0] : List Declared.Member)[j].type := by
    intro j hj
    cases j with
    | zero => exact hdecl
    | succ k => simp at hj
  obtain ⟨anns, hanns, hcan⟩ := formerCores_of_check_originals ht hstore hef hlf hgood hrc₀
    hbd unique cover hash owner decoded shape small order projected base repXs₀ xsLen xsNames
    insideOrig runOrig hdeclList
    (fun m hm => by simp only [List.mem_singleton] at hm; subst hm; exact hfresh)
    (fun m hm => by simp only [List.mem_singleton] at hm; subst hm; exact hres)
  clear hcan
  cases hanns with
  | cons h0Pair hnil =>
    cases hnil
    rename_i a0
    obtain ⟨tyA0, s0⟩ := a0
    obtain ⟨T, annsRest', hT, h0Ok, hrestOk, _, hinds, hext, isorts, hisorts, hisLen⟩ :=
      formers_and_idxSorts_of_formerCores (isRec := isRec) (rest := []) (annsRest := [])
        hpMembers (fun _ h => nomatch h) h0Pair.1 .nil (fun _ h => nomatch h)
    cases hrestOk
    exact ⟨T, tyA0, s0, hT, h0Ok, hinds, hext, isorts, hisorts, hisLen⟩

/-- Zero-parameter corollary: when `p₀.nP = 0`, `ParamsAgree` is discharged unconditionally,
leaving only `hLvBridge`. -/
theorem checkBlockInds_and_idxSorts_of_zero_params
    {c : ScopedCtx} [c.TableKeyed]
    {calls csOrig csPeers : List (Call F)}
    {h₀ h₀' h₁ h₁' : Heap F} {b : ByteAddr}
    {rc₀ block originals np₀ nl₀ outOrig : SV}
    {rc₁ typeAddrs nl₁ lvl0 outPeers : SV} {ℓ0 : KLevel}
    {bytes : ByteArray} {src : Ixon.Constant} {ms : Array Ixon.MutConst}
    {inds : List Ixon.Inductive} {xs : List ByteAddr}
    {m0 : Declared.Member} {dataRest : List Declared.Member}
    {blob : _root_.Address → Option ByteArray}
    {p₀ : BlockParts .anon} {isRec : Bool}
    (hnP : p₀.nP = 0)
    (ht : c.t.check = .ok ())
    (hstore : Ix.Kernel.Open.StoreInv c.env)
    (hef : Core.CoreEnvFacts c.toCtx)
    (hlf : Core.ScopedLoadFacts c)
    (hgood : Core.CoreGood c calls)
    (hrc₀ : Core.RCRep c.t c.lim h₀ rc₀)
    (hrc₁ : Core.RCRep c.t c.lim h₁ rc₁)
    (hlvl0 : RepKLevel h₁ ℓ0 lvl0)
    (hbd : Bounded calls)
    (unique : ¬ HashConflict calls)
    (cover : BlobCoverage calls blob)
    (hash : Hashed calls bytes)
    (owner : _root_.Address.blake3Pure bytes = ixAddr b)
    (decoded : Ixon.deConstantExact bytes = .ok src)
    (shape : src.info = .muts ms)
    (small : ms.size < 2 ^ 39)
    (order : ms.toList = inds.map .indc)
    (projected : ∀ i m, ms[i]? = some m → Hashed calls (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩))
    (base : AddressRef h₀ b block)
    (repXs₀ : RepList addrListEnum AddressRef h₀ xs originals)
    (repXs₁ : RepList addrListEnum AddressRef h₁ xs typeAddrs)
    (xsLen : xs.length = ms.size)
    (xsNames : xs.map ixAddr = (ms.toList.mapIdx fun i m =>
      Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m)))
    (insideOrig : ∀ cl ∈ csOrig, cl ∈ calls)
    (runOrig : ObsFn Obs.W "KernelModeled::check_originals"
      [rc₀, block, originals, np₀, nl₀, .field 0] h₀ outOrig h₀' csOrig)
    (insidePeers : ∀ cl ∈ csPeers, cl ∈ calls)
    (runPeers : ObsFn Obs.W "KernelModeled::peers_agree"
      [rc₁, typeAddrs, nl₁, lvl0] h₁ outPeers h₁' csPeers)
    (hpMembers : p₀.members = (m0 :: dataRest).map Declared.Member.shape)
    (hlps : ∀ m ∈ dataRest, m.raw.lvls = m0.raw.lvls)
    (hdecl : ∀ j (hj : j < (m0 :: dataRest).length),
      ∃ ind, inds[j]? = some ind ∧
        p₀.nP = ind.params.toNat ∧
        (m0 :: dataRest)[j].key = Core.keyOf c.t (memberAddr (ixAddr b) j (.indc ind)) ∧
        (m0 :: dataRest)[j].raw = Ix.Kernel.Reader.indRecordOf ind ∧
        (exprReader c.t blob src id (blockSelf c.t (ixAddr b) ms)).read ind.typ =
          .ok (m0 :: dataRest)[j].type)
    (hfresh : ∀ m ∈ (m0 :: dataRest), c.env.find? m.key = none)
    (hres : ∀ m ∈ (m0 :: dataRest), reservedBasisNames.contains m.key = false)
    (hLvBridge : ∀ (j : Nat) (hj : j < (m0 :: dataRest).length)
      (ind0 ind : Ixon.Inductive) (bs0 bs : List (Expr .anon × BinderMeta)) (s0 s : Level),
      0 < j →
      inds[0]? = some ind0 →
      inds[j]? = some ind →
      m0.type.stripPis (p₀.nP + ind0.indices.toNat) = some (bs0, .sort s0) →
      (m0 :: dataRest)[j].type.stripPis (p₀.nP + ind.indices.toNat) = some (bs, .sort s) →
      Core.LvEq s s0 →
      Level.isEquiv s s0 = some true) :
    ∃ (T : OracleTables) (tyA0 : Expr .anon) (s0 : Level)
      (annsRest : List (Expr .anon × Level)),
      OracleSound T ∧
      FormerOk T c.env p₀.nP m0.shape tyA0 s0 ∧
      List.Forall₂ (fun ms a => FormerOk T c.env p₀.nP ms a.1 a.2)
        (dataRest.map Declared.Member.shape) annsRest ∧
      (∀ a ∈ annsRest,
        ParamsAgree c.env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true) ∧
      let cvTa0 : ConstantVal .anon := { m0.shape.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2))
        (dataRest.map Declared.Member.shape) annsRest
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 c.env
      checkBlockInds (oracleOps T) c.env p₀ isRec = .ok (env₁, cvTas, p₁) ∧
      EnvExt c.env env₁ ∧
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length :=
  checkBlockInds_and_idxSorts_of_check_originals_and_peers ht hstore hef hlf hgood hrc₀ hrc₁
    hlvl0 hbd unique cover hash owner decoded shape small order projected base repXs₀ repXs₁
    xsLen xsNames insideOrig runOrig insidePeers runPeers hpMembers hlps hdecl hfresh hres
    hLvBridge (fun _ _ _ _ hpos => absurd (hnP ▸ hpos) (Nat.not_lt_zero _))

/-- Unconditional `nP ≤ 1` corollary at the `FormerCore` + `StructDomsShared` level:
`ParamsAgree` is discharged directly from `Decl.StructDomsShared`. -/
theorem formers_and_idxSorts_of_formerCores_shared_le_one
    {env : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {ms0 : MemberShape .anon} {rest : List (MemberShape .anon)}
    {tyA0 : Expr .anon} {s0 : Level} {annsRest : List (Expr .anon × Level)}
    (hle : p₀.nP ≤ 1)
    (hmem : p₀.members = ms0 :: rest)
    (hlps : ∀ ms ∈ rest, ms.cvT.levelParams = ms0.cvT.levelParams)
    (h0 : FormerCore env p₀.nP ms0 tyA0 s0)
    (hrest : List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2) rest annsRest)
    (hshared : ∀ a ∈ annsRest,
      Decl.StructDomsShared env tyA0 a.1 p₀.nP ∧ Level.isEquiv a.2 s0 = some true) :
    ∃ (T : OracleTables) (annsRest' : List (Expr .anon × Level)),
      OracleSound T ∧
      FormerOk T env p₀.nP ms0 tyA0 s0 ∧
      List.Forall₂ (fun ms a => FormerOk T env p₀.nP ms a.1 a.2) rest annsRest' ∧
      (∀ a ∈ annsRest',
        ParamsAgree env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true) ∧
      let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest'
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 env
      checkBlockInds (oracleOps T) env p₀ isRec = .ok (env₁, cvTas, p₁) ∧
      EnvExt env env₁ ∧
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length :=
  formers_and_idxSorts_of_formerCores hmem hlps h0 hrest fun a ha =>
    let ⟨hs, hl⟩ := hshared a ha
    ⟨paramsAgree_of_structDomsShared_le_one hle hs, hl⟩

/-- Unconditional same-prefix corollary at the `FormerCore` + `StructDomsShared` level:
when every peer's first `p₀.nP - 1` parameter domains agree syntactically with member 0's,
`ParamsAgree` is discharged directly from `Decl.StructDomsShared`. -/
theorem formers_and_idxSorts_of_formerCores_shared_samePrefix
    {env : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {ms0 : MemberShape .anon} {rest : List (MemberShape .anon)}
    {tyA0 : Expr .anon} {s0 : Level} {annsRest : List (Expr .anon × Level)}
    {tbs : List (Expr .anon × BinderMeta)} {tbody : Expr .anon}
    (hmem : p₀.members = ms0 :: rest)
    (hlps : ∀ ms ∈ rest, ms.cvT.levelParams = ms0.cvT.levelParams)
    (h0 : FormerCore env p₀.nP ms0 tyA0 s0)
    (hst0 : tyA0.stripPis p₀.nP = some (tbs, tbody))
    (hrest : List.Forall₂ (fun ms a => FormerCore env p₀.nP ms a.1 a.2) rest annsRest)
    (hshared : ∀ a ∈ annsRest,
      Decl.StructDomsShared env tyA0 a.1 p₀.nP ∧
      (∃ cbs cbody, a.1.stripPis p₀.nP = some (cbs, cbody) ∧
        ∀ i < p₀.nP - 1, (cbs.getD i default).1 = (tbs.getD i default).1) ∧
      Level.isEquiv a.2 s0 = some true) :
    ∃ (T : OracleTables) (annsRest' : List (Expr .anon × Level)),
      OracleSound T ∧
      FormerOk T env p₀.nP ms0 tyA0 s0 ∧
      List.Forall₂ (fun ms a => FormerOk T env p₀.nP ms a.1 a.2) rest annsRest' ∧
      (∀ a ∈ annsRest',
        ParamsAgree env p₀.nP tyA0 a.1 ∧ Level.isEquiv a.2 s0 = some true) ∧
      let cvTa0 : ConstantVal .anon := { ms0.cvT with type := tyA0 }
      let cvsRest := List.zipWith (fun ms a => ({ ms.cvT with type := a.1 }, a.2)) rest annsRest'
      let cvTas := cvTa0 :: cvsRest.map (·.1)
      let p₁ := p₀.toBlockShape.withSorts s0 (s0 :: cvsRest.map (·.2))
      let p := p₀.complete p₁
      let env₁ := consBlockInds p₁ isRec cvTas 0 env
      checkBlockInds (oracleOps T) env p₀ isRec = .ok (env₁, cvTas, p₁) ∧
      EnvExt env env₁ ∧
      ∃ isorts,
        checkBlockIdxSorts (oracleOps T) env₁ p.toBlockShape (p.members.zip cvTas) = .ok isorts ∧
        isorts.length = p.members.length :=
  formers_and_idxSorts_of_formerCores hmem hlps h0 hrest fun a ha =>
    let ⟨hs, ⟨_, _, hst, hpre⟩, hl⟩ := hshared a ha
    ⟨paramsAgree_of_structDomsShared_samePrefix hs hst0 hst hpre, hl⟩

#guard_kernel_axioms IxVM_A.Ordinary.blockIndsRunJ_and_idxSorts_of_check_originals_and_peers
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.paramsAgree_of_structDomsShared_le_one
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockInds_and_idxSorts_of_check_originals_and_peers
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockInds_and_idxSorts_of_single_member
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockInds_and_idxSorts_of_zero_params
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.formers_and_idxSorts_of_formerCores_shared_le_one
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.formers_and_idxSorts_of_formerCores_shared_samePrefix
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
