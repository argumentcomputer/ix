import IxVM_A_Refinement.Ordinary.PosAugDischarge
import IxVM_A_Refinement.Ordinary.RecsGeneratorEq
import IxVM_A_Refinement.Ordinary.ClassAlignment

/-! # Stage 3 & Stage 4 Glue (`Stage34Glue`)

Closes gaps **G3** and **G5** (and supporting **G4** bridges) from the final ordinary-A audit:

1. **Section 1 (G3a — Block prefix & class ordering from `Declared.ReadsBlock` / `OriginalPrefix` /
   `RecordPins`)**:
   - `readsBlock_motive_prefix_counts`: extracts `p₁.recs.head? = some rc0`,
     `rc0.rP - p₁.nP = motiveKeys.length + nMin`, `p₁.k ≤ motiveKeys.length`,
     `hprefK`, and `hsuffK` from `Declared.ReadsBlock`, `OriginalPrefix`, and `RecordPins`.
2. **Section 2 (G3b — `MotiveSlotAt`, `MinorSlotAt`, `hrecConcl` via `ClassGen` & `resetMeta`)**:
   - `resetMeta` invariance of `openPisAtFvars`, `piBinders`, `piResult`, `getAppFn`, `getAppArgs`,
     `MotiveSlotAt`, `MinorSlotAt`, and `hrecConcl`.
   - `motiveSlotAt_classGen_motiveTy`, `minorSlotAt_classGen_minorTy`, `hrecConcl_classGenRecTy`.
3. **Section 3 (G5a — `caps.ruleK = false` on modeled block members & `checkStoredRecs`)**:
   - `blockCapsAt_ruleK_false_of_k_ne_one`, `blockCapsAt_ruleK_false_of_not_unit_prop`,
     `consBlockInds_find?_at`, `consBlockCtors_find?_of_not_mem`, `consBlockCtors_find?_ctor`,
     `recRuleKOf_false_of_ctor_target`, `kShapeOk_of_member_ctors`, and
     `checkStoredRecs_of_member_ruleK_false`.
-/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel addrTy addrListEnum ixAddr ScopedCtx
  kexprEnum kexprListEnum)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator FieldRow)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 120000

/-! ## Section 1 (G3a): Block prefix & class ordering from `ReadsBlock`, `OriginalPrefix`, `RecordPins` -/

private theorem declaredMembers_length_glue {t : RoleTable} {env : Ixon.Env} {owner : _root_.Address}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst} :
    ∀ {i : Nat} {inds : List Ixon.Inductive} {rows : List (List (Ix.Kernel.Inductives.Gate.CtorRecord .anon))}
      {data : List Member},
      Declared.DeclaredMembers t env owner c ms i inds rows data →
      data.length = inds.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ _ tail => congrArg Nat.succ (declaredMembers_length_glue tail)

private theorem recordRows_length_of_only_recr :
    ∀ {xs : List Ixon.MutConst}, (∀ m ∈ xs, ∃ r, m = .recr r) →
      (recordRows xs).length = xs.length
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨r, rfl⟩ := h x List.mem_cons_self
    exact congrArg Nat.succ (recordRows_length_of_only_recr (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- From `Declared.ReadsBlock`, `OriginalPrefix`, and `RecordPins`:
- `p₁.recs` is nonempty (`p₁.recs.head? = some rc0`),
- `rc0.rP - p₁.nP = motiveKeys.length + nMin` (where `motiveKeys.length = es.length` and `nMin` is
  the total rule count of the physical recursor block),
- `p₁.k ≤ motiveKeys.length`,
- for every `t < p₁.k`, the `t`-th motive key's inductive matches `p₁.memberNames[t]?` (`hprefK`),
- for every `k ∈ motiveKeys.drop p₁.k`, `k.ind ∉ p₁.memberNames` (`hsuffK`),
given the entry-to-key alignment between `entries` (from `OriginalPrefix`) and `motiveKeys`. -/
theorem readsBlock_motive_prefix_counts {calls : List (Call F)} {t : RoleTable} {envIx : Ixon.Env}
    {a b : ByteAddr} {ptr : SV} {data : List Member} {es : List Eliminator}
    {p₁ : BlockShape .anon} {motiveKeys : List (Ix.Kernel.ClassKey .anon)}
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
      (∀ (j : Nat) (entry : SV) (k : Ix.Kernel.ClassKey .anon),
        entries[j]? = some entry → motiveKeys[j]? = some k →
        (∀ p params us a_j, entry = .tuple [p, .field 0, params, us] →
          AddressRef last a_j p → k.ind = Core.keyOf t (ixAddr a_j)) ∧
        (Auxiliary entry → k.ind ∉ p₁.memberNames))) :
    ∃ (rc0 : RecShape .anon) (nMin : Nat),
      p₁.recs.head? = some rc0 ∧
      rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
      p₁.k ≤ motiveKeys.length ∧
      (∀ (j : Nat) (k : Ix.Kernel.ClassKey .anon), j < p₁.k → motiveKeys[j]? = some k →
        p₁.memberNames[j]? = some k.ind) ∧
      (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) := by
  obtain ⟨source, members, first, inds, c, rs, delta, flat, entries, last, rows,
    _, _, hfirst, horder, _, _, hmany, honly, _, _, horig, hentLen, hpins, _, hdecl, hslots, _⟩ := hread
  have hdataLen : data.length = inds.length := declaredMembers_length_glue hdecl
  have hindsLen : inds.length = members.size := by
    have h := congrArg List.length horder
    simpa only [Array.length_toList, List.length_map] using h.symm
  have hkEq : p₁.k = members.size := by
    change p₁.members.length = members.size
    rw [hmembers, List.length_map, hdataLen, hindsLen]
  have hesLen : es.length = rs.size := by
    have h1 := congrArg List.length hslots.1
    rw [List.length_map, recordRows_length_of_only_recr honly, Array.length_toList] at h1
    exact h1
  have hneRecs : 0 < p₁.recs.length := by omega
  have hneEs : 0 < es.length := by omega
  cases hrecs : p₁.recs with
  | nil => simp [hrecs] at hneRecs
  | cons rc0 restRecs =>
    cases hes : es with
    | nil => simp [hes] at hneEs
    | cons e0 restEs =>
      have hrc0Head : p₁.recs.head? = some rc0 := by simp [hrecs]
      have he0Head : es.head? = some e0 := by simp [hes]
      have hrpEq := hrec0Rp rc0 e0 hrc0Head he0Head
      have h0lt : 0 < rs.size := by omega
      obtain ⟨r0, hr0⟩ := honly rs.toList[0] (List.getElem_mem (by simpa using h0lt))
      have hat0 : rs.toList[0]? = some (.recr r0) := by
        rw [List.getElem?_eq_getElem (by simpa using h0lt), hr0]
      obtain ⟨e0', he0', hrecIn0⟩ := hslots.2 0 r0 hat0
      have he0Eq : e0 = e0' := Option.some.inj (by simpa [hes] using he0')
      subst he0Eq
      have hpin0 := hpins.1 0 r0 (by rwa [← Array.getElem?_toList])
      have hraw0 : e0.raw = Ix.Kernel.Reader.recRecordOf r0 := hrecIn0.2.1
      have hm0Pos : 0 < data.length := by
        have hlt0 := (Array.getElem?_eq_some_iff.mp hfirst).1
        omega
      obtain ⟨m0, hm0⟩ : ∃ m0, data[0]? = some m0 :=
        ⟨data[0]'hm0Pos, List.getElem?_eq_getElem hm0Pos⟩
      have hm0Fields : m0.raw.params = first.params.toNat := by
        have hm0Ind : inds[0]? = some (inds[0]'(hdataLen ▸ hm0Pos)) :=
          List.getElem?_eq_getElem (hdataLen ▸ hm0Pos)
        obtain ⟨ty0, xs0, hdm0, _, _⟩ := hdecl.atMember hm0Ind
        have hm0Eq : m0 = Declared.fromRecord t (ixAddr a) 0 (inds[0]'(hdataLen ▸ hm0Pos)) ty0 xs0 := by
          rw [Nat.zero_add] at hdm0
          exact Option.some.inj (hm0.symm.trans hdm0)
        have hmem0 : members[0]? = some (.indc (inds[0]'(hdataLen ▸ hm0Pos))) := by
          rw [← Array.getElem?_toList, horder, List.getElem?_map, hm0Ind]; rfl
        have hfirstEq : inds[0]'(hdataLen ▸ hm0Pos) = first :=
          Ixon.MutConst.indc.inj (Option.some.inj (hmem0.symm.trans hfirst))
        rw [hm0Eq, hfirstEq]
        rfl
      have hnPEq : p₁.nP = first.params.toNat := (hnP m0 hm0).trans hm0Fields
      have hrpSub : rc0.rP - p₁.nP = motiveKeys.length + (rs.toList.map ruleCount).sum := by
        rw [hrpEq, hraw0, hnPEq]
        change (r0.params.toNat + r0.motives.toNat + r0.minors.toNat) - first.params.toNat =
          motiveKeys.length + (rs.toList.map ruleCount).sum
        rw [hpin0.2.2.2.1, hpin0.2.2.1, hpin0.2.2.2.2.2.1]
        omega
      have horig' : OriginalPrefix calls a last p₁.k entries := hkEq ▸ horig
      have hentMot : entries.length = motiveKeys.length := by omega
      have hkm := hkeyMap entries last horig' hentMot
      obtain ⟨originals, auxiliaries, hentSplit, horigLen, horigAt, hauxAll⟩ := horig'
      have hkLe : p₁.k ≤ motiveKeys.length := by
        rw [← hentMot, hentSplit, List.length_append, horigLen]
        omega
      refine ⟨rc0, (rs.toList.map ruleCount).sum, rfl, hrpSub, hkLe, ?_, ?_⟩
      · intro j k hj hk
        have hjOrig : j < originals.length := by omega
        have hjEnt : entries[j]? = some originals[j] := by
          rw [hentSplit, List.getElem?_append_left hjOrig, List.getElem?_eq_getElem hjOrig]
        obtain ⟨p, params, us, a_j, hshape, href, haddr, _⟩ :=
          horigAt j originals[j] (List.getElem?_eq_getElem hjOrig)
        have hkind : k.ind = Core.keyOf t (ixAddr a_j) :=
          (hkm j originals[j] k hjEnt hk).1 p params us a_j hshape href
        have hjInds : j < inds.length := by omega
        have hjData : j < data.length := by omega
        obtain ⟨tyj, xsj, hdmj, _, _⟩ := hdecl.atMember (List.getElem?_eq_getElem hjInds)
        rw [Nat.zero_add] at hdmj
        have hmemName : p₁.memberNames[j]? = some (data[j]'hjData).key := by
          unfold BlockShape.memberNames
          rw [hmembers, List.map_map, List.getElem?_map, List.getElem?_eq_getElem hjData]
          rfl
        have hdjEq : data[j]'hjData = Declared.fromRecord t (ixAddr a) j (inds[j]'hjInds) tyj xsj :=
          Option.some.inj ((List.getElem?_eq_getElem hjData).symm.trans hdmj)
        rw [hmemName, hdjEq, hkind, haddr]
        rfl
      · intro k hk
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hk
        rw [List.getElem?_drop] at hj
        have hjLt : p₁.k + j < entries.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          omega
        have hjAux : j < auxiliaries.length := by
          rw [hentSplit, List.length_append, horigLen] at hjLt
          omega
        have hjEnt : entries[p₁.k + j]? = some (auxiliaries[j]'hjAux) := by
          rw [hentSplit, List.getElem?_append_right (by omega)]
          simp only [horigLen, Nat.add_sub_cancel_left]
          exact List.getElem?_eq_getElem hjAux
        exact (hkm (p₁.k + j) _ k hjEnt hj).2 (hauxAll _ (List.getElem_mem hjAux))

/-! ## Section 2 (G3b): `MotiveSlotAt`, `MinorSlotAt`, `hrecConcl` via `ClassGen` & `resetMeta` -/

theorem Expr.resetMeta_getAppFn :
    ∀ (e : Expr .anon), e.resetMeta.getAppFn = e.getAppFn.resetMeta
  | .app f _ => by simp only [Expr.resetMeta, Expr.getAppFn, Expr.resetMeta_getAppFn f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem Expr.resetMeta_getAppArgs :
    ∀ (e : Expr .anon), e.resetMeta.getAppArgs = e.getAppArgs.map Expr.resetMeta
  | .app f a => by simp only [Expr.resetMeta, Expr.getAppArgs, Expr.resetMeta_getAppArgs f, List.map_append, List.map_cons, List.map_nil]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem Expr.resetMeta_piResult :
    ∀ (e : Expr .anon), e.resetMeta.piResult = e.piResult.resetMeta
  | .forallE _ b _ => by simp only [Expr.resetMeta, Expr.piResult, Expr.resetMeta_piResult b]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem Expr.resetMeta_piBinders_doms :
    ∀ (e : Expr .anon),
      e.resetMeta.piBinders.1.map Prod.fst = e.piBinders.1.map (fun b => b.1.resetMeta)
  | .forallE t b _ => by
    simp only [Expr.resetMeta, Expr.piBinders, List.map_cons, Expr.resetMeta_piBinders_doms b]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem Expr.resetMeta_instantiate1 :
    ∀ (e v : Expr .anon) (k : Nat),
      (e.instantiate1 v k).resetMeta = e.resetMeta.instantiate1 v.resetMeta k
  | .bvar i, v, k => by
    simp only [Expr.instantiate1, Expr.resetMeta]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, v, k => by
    simp [Expr.instantiate1, Expr.resetMeta,
      Expr.resetMeta_instantiate1 f v k, Expr.resetMeta_instantiate1 a v k]
  | .lam t b _, v, k => by
    simp [Expr.instantiate1, Expr.resetMeta,
      Expr.resetMeta_instantiate1 t v k, Expr.resetMeta_instantiate1 b v (k + 1)]
  | .forallE t b _, v, k => by
    simp [Expr.instantiate1, Expr.resetMeta,
      Expr.resetMeta_instantiate1 t v k, Expr.resetMeta_instantiate1 b v (k + 1)]
  | .letE t val b _, v, k => by
    simp [Expr.instantiate1, Expr.resetMeta,
      Expr.resetMeta_instantiate1 t v k, Expr.resetMeta_instantiate1 val v k,
      Expr.resetMeta_instantiate1 b v (k + 1)]
  | .proj _ _ e, v, k => by
    simp [Expr.instantiate1, Expr.resetMeta, Expr.resetMeta_instantiate1 e v k]

/-- `openPisAtFvars` commutes with `Expr.resetMeta`. -/
theorem openPisAtFvars_of_resetMeta_eq :
    ∀ (n d : Nat) {e₁ e₂ : Expr .anon} {fvs₁ : List (Expr .anon)} {rest₁ : Expr .anon},
      e₁.resetMeta = e₂.resetMeta →
      openPisAtFvars n e₁ d = some (fvs₁, rest₁) →
      ∃ fvs₂ rest₂,
        openPisAtFvars n e₂ d = some (fvs₂, rest₂) ∧
        fvs₁.map Expr.resetMeta = fvs₂.map Expr.resetMeta ∧
        rest₁.resetMeta = rest₂.resetMeta
  | 0, _, e₁, e₂, fvs₁, rest₁, hrm, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], e₂, rfl, rfl, hrm⟩
  | n + 1, d, .forallE t₁ b₁ _, .forallE t₂ b₂ _, fvs₁, rest₁, hrm, h => by
    simp only [Expr.resetMeta, Expr.forallE.injEq] at hrm
    simp only [openPisAtFvars] at h
    cases hrec : openPisAtFvars n (b₁.instantiate1 (.fvar d t₁)) (d + 1) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinst : (b₁.instantiate1 (.fvar d t₁)).resetMeta =
          (b₂.instantiate1 (.fvar d t₂)).resetMeta := by
        rw [Expr.resetMeta_instantiate1, Expr.resetMeta_instantiate1, hrm.2.1]
        simp only [Expr.resetMeta, hrm.1]
      obtain ⟨fvs₂, rest₂, hopen₂, hfvsEq, hrestEq⟩ := openPisAtFvars_of_resetMeta_eq n (d + 1) hinst hrec
      refine ⟨.fvar d t₂ :: fvs₂, rest₂, ?_, ?_, hrestEq⟩
      · simp [openPisAtFvars, hopen₂]
      · simp [Expr.resetMeta, hrm.1, hfvsEq]
  | _ + 1, _, .bvar _, _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, h | _ + 1, _, .lit _, _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, _, h => by simp [openPisAtFvars] at h
  | _ + 1, _, .forallE _ _ _, .bvar _, _, _, hrm, _ | _ + 1, _, .forallE _ _ _, .fvar _ _, _, _, hrm, _
  | _ + 1, _, .forallE _ _ _, .sort _, _, _, hrm, _ | _ + 1, _, .forallE _ _ _, .const _ _, _, _, hrm, _
  | _ + 1, _, .forallE _ _ _, .app _ _, _, _, hrm, _ | _ + 1, _, .forallE _ _ _, .lam _ _ _, _, _, hrm, _
  | _ + 1, _, .forallE _ _ _, .letE _ _ _ _, _, _, hrm, _ | _ + 1, _, .forallE _ _ _, .lit _, _, _, hrm, _
  | _ + 1, _, .forallE _ _ _, .proj _ _ _, _, _, hrm, _ => by simp only [Expr.resetMeta] at hrm; cases hrm

theorem MotiveSlotAt.of_resetMeta_eq {nPc : Key .anon → Nat} {dom₁ dom₂ : Expr .anon}
    {k : Ix.Kernel.ClassKey .anon}
    (hrm : dom₁.resetMeta = dom₂.resetMeta)
    (hmot : MotiveSlotAt nPc dom₁ k) :
    ∃ ds₂ : List (Expr .anon),
      ds₂.map Expr.resetMeta = k.ds.map Expr.resetMeta ∧
      MotiveSlotAt nPc dom₂ { k with ds := ds₂ } := by
  obtain ⟨⟨u, hres⟩, mdom₁, bm₁, hlast₁, hfn₁, hds₁⟩ := hmot
  have hres₂ : dom₂.piResult = .sort u := by
    have h := congrArg Expr.piResult hrm
    rw [Expr.resetMeta_piResult, Expr.resetMeta_piResult, hres] at h
    cases hr₂ : dom₂.piResult with
    | sort u₂ =>
      rw [hr₂] at h
      simp only [Expr.resetMeta, Expr.sort.injEq] at h
      subst h; rfl
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ =>
      rw [hr₂] at h; simp [Expr.resetMeta] at h
  have hpb := congrArg (fun e => e.piBinders.1.map Prod.fst) hrm
  rw [Expr.resetMeta_piBinders_doms, Expr.resetMeta_piBinders_doms] at hpb
  have hlastMap := congrArg List.getLast? hpb
  rw [List.getLast?_map, List.getLast?_map, hlast₁, Option.map_some] at hlastMap
  cases hlast₂ : dom₂.piBinders.1.getLast? with
  | none => rw [hlast₂] at hlastMap; simp at hlastMap
  | some p₂ =>
    rw [hlast₂, Option.map_some, Option.some.injEq] at hlastMap
    have hmdomRm : mdom₁.resetMeta = p₂.1.resetMeta := hlastMap
    have hfn₂ : p₂.1.getAppFn = .const k.ind k.lvls := by
      have h := congrArg Expr.getAppFn hmdomRm
      rw [Expr.resetMeta_getAppFn, Expr.resetMeta_getAppFn, hfn₁] at h
      cases hf₂ : p₂.1.getAppFn with
      | const I us =>
        rw [hf₂] at h
        simp only [Expr.resetMeta, Expr.const.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ =>
        rw [hf₂] at h; simp [Expr.resetMeta] at h
    have hargs₂ : (p₂.1.getAppArgs.take (nPc k.ind)).map Expr.resetMeta = k.ds.map Expr.resetMeta := by
      have h := congrArg (fun e => e.getAppArgs.take (nPc k.ind)) hmdomRm
      rw [Expr.resetMeta_getAppArgs, Expr.resetMeta_getAppArgs, ← List.map_take, ← List.map_take, hds₁] at h
      exact h.symm
    exact ⟨p₂.1.getAppArgs.take (nPc k.ind), hargs₂, ⟨u, hres₂⟩, p₂.1, p₂.2, hlast₂, hfn₂, rfl⟩

theorem MinorSlotAt.of_resetMeta_eq {nP : Nat} {motPos : List Nat} {d : Nat}
    {dom₁ dom₂ : Expr .anon}
    (hrm : dom₁.resetMeta = dom₂.resetMeta)
    (hmin : MinorSlotAt nP motPos d dom₁) :
    MinorSlotAt nP motPos d dom₂ := by
  obtain ⟨hnotSort₁, s, hs₁⟩ := hmin
  refine ⟨?_, ?_⟩
  · intro u hres₂
    have h := congrArg Expr.piResult hrm
    rw [Expr.resetMeta_piResult, Expr.resetMeta_piResult, hres₂] at h
    cases hr₁ : dom₁.piResult with
    | sort u₁ =>
      rw [hr₁] at h
      simp only [Expr.resetMeta, Expr.sort.injEq] at h
      exact hnotSort₁ u₁ hr₁
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ =>
      rw [hr₁] at h; simp [Expr.resetMeta] at h
  · unfold classReadMinor at hs₁
    dsimp only at hs₁
    cases hopen₁ : openPisAtFvars dom₁.piBinders.1.length dom₁ d with
    | none => rw [hopen₁] at hs₁; cases hs₁
    | some fc₁ =>
      rw [hopen₁] at hs₁
      simp only [bind, Option.bind] at hs₁
      cases hfn₁ : fc₁.2.getAppFn with
      | fvar p tyP =>
        rw [hfn₁] at hs₁
        dsimp only at hs₁
        cases hmot : classOfMotiveVar nP motPos p with
        | none => rw [hmot] at hs₁; cases hs₁
        | some c =>
          rw [hmot] at hs₁
          dsimp only at hs₁
          cases hlast₁ : fc₁.2.getAppArgs.getLast? with
          | none => rw [hlast₁] at hs₁; cases hs₁
          | some la₁ =>
            rw [hlast₁] at hs₁
            dsimp only at hs₁
            cases hcf₁ : la₁.getAppFn with
            | const C us =>
              have hlenPb : dom₁.piBinders.1.length = dom₂.piBinders.1.length := by
                have h := congrArg (fun e => (e.piBinders.1.map Prod.fst).length) hrm
                rw [Expr.resetMeta_piBinders_doms, Expr.resetMeta_piBinders_doms] at h
                simpa using h
              obtain ⟨fvs₂, concl₂, hopen₂, _, hconclRm⟩ :=
                openPisAtFvars_of_resetMeta_eq dom₁.piBinders.1.length d hrm hopen₁
              have hfn₂ : ∃ tyP₂, concl₂.getAppFn = .fvar p tyP₂ := by
                have h := congrArg Expr.getAppFn hconclRm
                rw [Expr.resetMeta_getAppFn, Expr.resetMeta_getAppFn, hfn₁] at h
                cases hf₂ : concl₂.getAppFn with
                | fvar p₂ tyP₂ =>
                  rw [hf₂] at h
                  simp only [Expr.resetMeta, Expr.fvar.injEq] at h
                  exact ⟨tyP₂, by rw [← h.1]⟩
                | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
                | letE _ _ _ _ | lit _ | proj _ _ _ =>
                  rw [hf₂] at h; simp [Expr.resetMeta] at h
              obtain ⟨tyP₂, hfn₂⟩ := hfn₂
              have hlastMap := congrArg (fun e => e.getAppArgs.getLast?) hconclRm
              rw [Expr.resetMeta_getAppArgs, Expr.resetMeta_getAppArgs,
                List.getLast?_map, List.getLast?_map, hlast₁, Option.map_some] at hlastMap
              cases hlast₂ : concl₂.getAppArgs.getLast? with
              | none => rw [hlast₂] at hlastMap; simp at hlastMap
              | some la₂ =>
                rw [hlast₂, Option.map_some, Option.some.injEq] at hlastMap
                have hcf₂ : la₂.getAppFn = .const C us := by
                  have h := congrArg Expr.getAppFn hlastMap
                  rw [Expr.resetMeta_getAppFn, Expr.resetMeta_getAppFn, hcf₁] at h
                  cases hca : la₂.getAppFn with
                  | const C₂ us₂ =>
                    rw [hca] at h
                    simp only [Expr.resetMeta, Expr.const.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h; rfl
                  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
                  | letE _ _ _ _ | lit _ | proj _ _ _ =>
                    rw [hca] at h; simp [Expr.resetMeta] at h
                exact ⟨_, (classReadMinor_of_shape (hlenPb ▸ hopen₂) hfn₂ hmot hlast₂ hcf₂).choose_spec⟩
            | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ =>
              rw [hcf₁] at hs₁; cases hs₁
      | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hfn₁] at hs₁; cases hs₁

private theorem abstract1_piResult (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat),
      (e.abstract1 id k).piResult = e.piResult.abstract1 id (k + e.piBinders.1.length)
  | .forallE _ b _, k => by
    simp only [Expr.abstract1, Expr.piResult, Expr.piBinders, List.length_cons]
    rw [abstract1_piResult id b (k + 1), show k + 1 + b.piBinders.1.length = k + (b.piBinders.1.length + 1) by omega]
  | .fvar j t, k => by
    simp only [Expr.abstract1, Expr.piBinders, List.length_nil, Nat.add_zero]
    split <;> simp [Expr.piResult, Expr.abstract1, *]
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .app _ _, _
  | .lam _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => by
    simp [Expr.abstract1, Expr.piResult, Expr.piBinders]

private theorem abstract1_piBinders_len (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat),
      (e.abstract1 id k).piBinders.1.length = e.piBinders.1.length
  | .forallE _ b _, k => by
    simp [Expr.abstract1, Expr.piBinders, abstract1_piBinders_len id b (k + 1)]
  | .fvar j t, k => by
    simp only [Expr.abstract1]
    split <;> rfl
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .app _ _, _
  | .lam _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => by
    simp [Expr.abstract1, Expr.piBinders]

private theorem abstract1_piBinders_getLast? (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat) (d : Expr .anon) (bm : BinderMeta),
      e.piBinders.1.getLast? = some (d, bm) →
      (e.abstract1 id k).piBinders.1.getLast? =
        some (d.abstract1 id (k + (e.piBinders.1.length - 1)), bm)
  | .forallE t b bm', k, d, bm, h => by
    simp only [Expr.piBinders] at h ⊢
    cases hb : b.piBinders.1 with
    | nil =>
      rw [hb] at h
      simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb' : (b.abstract1 id (k + 1)).piBinders.1 = [] := by
        have hlen := abstract1_piBinders_len id b (k + 1)
        rw [hb, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero hlen
      simp [Expr.abstract1, hb']
    | cons x xs =>
      rw [hb] at h
      have hlastB : b.piBinders.1.getLast? = some (d, bm) := by
        rw [hb]; simpa using h
      have ih := abstract1_piBinders_getLast? id b (k + 1) d bm hlastB
      have hne : (b.abstract1 id (k + 1)).piBinders.1 ≠ [] := by
        intro hnil
        have hlen := abstract1_piBinders_len id b (k + 1)
        rw [hnil, hb] at hlen; simp at hlen
      simp only [Expr.abstract1, Expr.piBinders]
      rw [List.getLast?_cons_of_ne_nil hne, ih, hb]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [show k + 1 + xs.length = k + (xs.length + 1) by omega]
  | .bvar _, _, _, _, h | .fvar _ _, _, _, _, h | .sort _, _, _, _, h
  | .const _ _, _, _, _, h | .app _ _, _, _, _, h | .lam _ _ _, _, _, _, h
  | .letE _ _ _ _, _, _, _, h | .lit _, _, _, _, h | .proj _ _ _, _, _, _, h => by
    simp [Expr.piBinders] at h

private theorem abstract1_getAppFn (id k : Nat) :
    ∀ (e : Expr .anon), (e.abstract1 id k).getAppFn = (e.getAppFn).abstract1 id k
  | .app f _ => by simp [Expr.abstract1, Expr.getAppFn, abstract1_getAppFn id k f]
  | .fvar j t => by simp only [Expr.abstract1, Expr.getAppFn]; split <;> rfl
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem abstract1_getAppArgs (id k : Nat) :
    ∀ (e : Expr .anon), (e.abstract1 id k).getAppArgs = e.getAppArgs.map (fun x => x.abstract1 id k)
  | .app f a => by simp [Expr.abstract1, Expr.getAppArgs, abstract1_getAppArgs id k f]
  | .fvar j t => by simp only [Expr.abstract1, Expr.getAppArgs]; split <;> rfl
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

/-- Structural predicate: every free variable in `e` has id `< n`. -/
def FvarsLtGlue (n : Nat) : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar j _ => j < n
  | .app f a => FvarsLtGlue n f ∧ FvarsLtGlue n a
  | .lam t b _ => FvarsLtGlue n t ∧ FvarsLtGlue n b
  | .forallE t b _ => FvarsLtGlue n t ∧ FvarsLtGlue n b
  | .letE t v b _ => FvarsLtGlue n t ∧ FvarsLtGlue n v ∧ FvarsLtGlue n b
  | .proj _ _ e => FvarsLtGlue n e

private theorem fvarsLtGlue_mono {m n : Nat} (h : m ≤ n) :
    ∀ (e : Expr .anon), FvarsLtGlue m e → FvarsLtGlue n e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, hj => Nat.lt_of_lt_of_le hj h
  | .app f a, ⟨hf, ha⟩ => ⟨fvarsLtGlue_mono h f hf, fvarsLtGlue_mono h a ha⟩
  | .lam t b _, ⟨ht, hb⟩ => ⟨fvarsLtGlue_mono h t ht, fvarsLtGlue_mono h b hb⟩
  | .forallE t b _, ⟨ht, hb⟩ => ⟨fvarsLtGlue_mono h t ht, fvarsLtGlue_mono h b hb⟩
  | .letE t v b _, ⟨ht, hv, hb⟩ => ⟨fvarsLtGlue_mono h t ht, fvarsLtGlue_mono h v hv, fvarsLtGlue_mono h b hb⟩
  | .proj _ _ e, he => fvarsLtGlue_mono h e he

private theorem abstract1_of_fvarsLtGlue (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat), FvarsLtGlue id e → e.abstract1 id k = e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar j t, k, h => by
    have hne : j ≠ id := Nat.ne_of_lt h
    simp [Expr.abstract1, hne]
  | .app f a, k, ⟨hf, ha⟩ => by
    simp [Expr.abstract1, abstract1_of_fvarsLtGlue id f k hf, abstract1_of_fvarsLtGlue id a k ha]
  | .lam t b _, k, ⟨ht, hb⟩ => by
    simp [Expr.abstract1, abstract1_of_fvarsLtGlue id t k ht, abstract1_of_fvarsLtGlue id b (k + 1) hb]
  | .forallE t b _, k, ⟨ht, hb⟩ => by
    simp [Expr.abstract1, abstract1_of_fvarsLtGlue id t k ht, abstract1_of_fvarsLtGlue id b (k + 1) hb]
  | .letE t v b _, k, ⟨ht, hv, hb⟩ => by
    simp [Expr.abstract1, abstract1_of_fvarsLtGlue id t k ht, abstract1_of_fvarsLtGlue id v k hv,
      abstract1_of_fvarsLtGlue id b (k + 1) hb]
  | .proj _ _ e, k, he => by
    simp [Expr.abstract1, abstract1_of_fvarsLtGlue id e k he]

private theorem closeTelescope_motive_slot {nPc : Key .anon → Nat} {I : Key .anon} {us : List Level}
    {ds : List (Expr .anon)} {u : Level}
    (hdsLen : ds.length = nPc I) :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (maj : Expr .anon),
      maj.getAppFn = .const I us →
      maj.getAppArgs.take (nPc I) = ds →
      (∀ x ∈ ds, FvarsLtGlue d x) →
      MotiveSlotAt nPc (closeTelescope bs d (.forallE maj (.sort u) default)) ⟨I, us, ds⟩
  | [], d, maj, hfn, htake, _ => by
    refine ⟨⟨u, rfl⟩, maj, default, rfl, hfn, htake⟩
  | (dom, bm) :: bs, d, maj, hfn, htake, hfv => by
    have ih := closeTelescope_motive_slot (u := u) hdsLen bs (d + 1) maj hfn htake
      (fun x hx => fvarsLtGlue_mono (Nat.le_succ d) x (hfv x hx))
    obtain ⟨⟨u', hres⟩, mdom, mbm, hlast, hfn', htake'⟩ := ih
    refine ⟨⟨u', ?_⟩, mdom.abstract1 d (0 + ((closeTelescope bs (d + 1) (.forallE maj (.sort u) default)).piBinders.1.length - 1)), mbm, ?_, ?_, ?_⟩
    · simp only [closeTelescope, Expr.piResult]
      rw [abstract1_piResult, hres]
      rfl
    · simp only [closeTelescope, Expr.piBinders]
      have hne : ((closeTelescope bs (d + 1) (.forallE maj (.sort u) default)).abstract1 d 0).piBinders.1 ≠ [] := by
        intro hnil
        have hlen := abstract1_piBinders_len d (closeTelescope bs (d + 1) (.forallE maj (.sort u) default)) 0
        rw [hnil, List.length_nil] at hlen
        have hnil' := List.eq_nil_of_length_eq_zero hlen.symm
        rw [hnil'] at hlast; simp at hlast
      rw [List.getLast?_cons_of_ne_nil hne]
      exact abstract1_piBinders_getLast? d _ 0 mdom mbm hlast
    · rw [abstract1_getAppFn, hfn']; rfl
    · rw [abstract1_getAppArgs, ← List.map_take, htake']
      have : ∀ (xs : List (Expr .anon)) (k : Nat),
          (∀ x ∈ xs, FvarsLtGlue d x) → xs.map (fun x => x.abstract1 d k) = xs := by
        intro xs k hxs
        induction xs with
        | nil => rfl
        | cons x xs ihx =>
          simp [abstract1_of_fvarsLtGlue d x k (hxs x List.mem_cons_self),
            ihx (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
      exact this ds _ hfv

/-- Every motive type generated by `ClassGen.motiveTy g c d` satisfies `MotiveSlotAt nPc`
for the class key `⟨ci.ind, ci.lvls, ci.ds⟩`, whenever `nPc ci.ind = ci.ds.length` and `ci.ds`
has `FvarsLtGlue d`. -/
theorem motiveSlotAt_classGen_motiveTy {nPc : Key .anon → Nat} {g : ClassGen .anon}
    {c d : Nat} {mty : Expr .anon}
    (hmty : g.motiveTy c d = some mty)
    (hnPc : (g.cls.getD c default).ds.length = nPc (g.cls.getD c default).ind)
    (hfv : ∀ x ∈ (g.cls.getD c default).ds, FvarsLtGlue d x) :
    MotiveSlotAt nPc mty ⟨(g.cls.getD c default).ind, (g.cls.getD c default).lvls, (g.cls.getD c default).ds⟩ := by
  unfold ClassGen.motiveTy at hmty
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hmty
  obtain ⟨⟨ifs, maj⟩, hmaj, rfl⟩ := hmty
  unfold ClassGen.major at hmaj
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hmaj
  obtain ⟨_, _, ⟨ifs', _⟩, _, rfl, rfl⟩ := hmaj
  refine closeTelescope_motive_slot hnPc (ifs'.map classBinder) d _ ?_ ?_ hfv
  · rw [Expr.getAppFn_mkAppN]; rfl
  · simp only [Expr.getAppArgs_mkAppN, Expr.getAppArgs, List.nil_append, ← hnPc, List.take_left]

private theorem eraseFVarTys_getAppFn :
    ∀ (e : Expr .anon), e.eraseFVarTys.getAppFn = e.getAppFn.eraseFVarTys
  | .app f _ => by
    change (Expr.app f.eraseFVarTys _).getAppFn = _
    simp [Expr.getAppFn, eraseFVarTys_getAppFn f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem eraseFVarTys_getAppArgs :
    ∀ (e : Expr .anon), e.eraseFVarTys.getAppArgs = e.getAppArgs.map Expr.eraseFVarTys
  | .app f a => by
    change (Expr.app f.eraseFVarTys a.eraseFVarTys).getAppArgs = _
    simp [Expr.getAppArgs, eraseFVarTys_getAppArgs f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem eraseFVarTys_liftLooseBVars (s : Nat) :
    ∀ (e : Expr .anon) (c : Nat),
      (e.liftLooseBVars s c).eraseFVarTys = e.eraseFVarTys.liftLooseBVars s c
  | .bvar i, c => by
    simp only [Expr.liftLooseBVars, Expr.eraseFVarTys, Expr.replaceFVars]
    split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp only [Expr.liftLooseBVars, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg₂ Expr.app (eraseFVarTys_liftLooseBVars s f c) (eraseFVarTys_liftLooseBVars s a c)
  | .lam t b bm, c => by
    simp only [Expr.liftLooseBVars, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg₂ (fun x y => Expr.lam x y bm)
      (eraseFVarTys_liftLooseBVars s t c) (eraseFVarTys_liftLooseBVars s b (c + 1))
  | .forallE t b bm, c => by
    simp only [Expr.liftLooseBVars, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg₂ (fun x y => Expr.forallE x y bm)
      (eraseFVarTys_liftLooseBVars s t c) (eraseFVarTys_liftLooseBVars s b (c + 1))
  | .letE t v b lm, c => by
    simp only [Expr.liftLooseBVars, Expr.eraseFVarTys, Expr.replaceFVars]
    rw [show (t.liftLooseBVars s c).replaceFVars _ = (t.liftLooseBVars s c).eraseFVarTys from rfl,
        show (v.liftLooseBVars s c).replaceFVars _ = (v.liftLooseBVars s c).eraseFVarTys from rfl,
        show (b.liftLooseBVars s (c + 1)).replaceFVars _ = (b.liftLooseBVars s (c + 1)).eraseFVarTys from rfl,
        eraseFVarTys_liftLooseBVars s t c, eraseFVarTys_liftLooseBVars s v c,
        eraseFVarTys_liftLooseBVars s b (c + 1)]
    rfl
  | .proj sn idx e, c => by
    simp only [Expr.liftLooseBVars, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg (Expr.proj sn idx) (eraseFVarTys_liftLooseBVars s e c)

private theorem eraseFVarTys_instantiate1 :
    ∀ (e v : Expr .anon) (k : Nat),
      (e.instantiate1 v k).eraseFVarTys = e.eraseFVarTys.instantiate1 v.eraseFVarTys k
  | .bvar i, v, k => by
    change ((Expr.bvar i).instantiate1 v k).eraseFVarTys = (Expr.bvar i).instantiate1 v.eraseFVarTys k
    simp only [Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, v, k => by
    simp only [Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg₂ Expr.app (eraseFVarTys_instantiate1 f v k) (eraseFVarTys_instantiate1 a v k)
  | .lam t b bm, v, k => by
    simp only [Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg₂ (fun x y => Expr.lam x y bm)
      (eraseFVarTys_instantiate1 t v k) (eraseFVarTys_instantiate1 b v (k + 1))
  | .forallE t b bm, v, k => by
    simp only [Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg₂ (fun x y => Expr.forallE x y bm)
      (eraseFVarTys_instantiate1 t v k) (eraseFVarTys_instantiate1 b v (k + 1))
  | .letE t val b lm, v, k => by
    simp only [Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    rw [show (t.instantiate1 v k).replaceFVars _ = (t.instantiate1 v k).eraseFVarTys from rfl,
        show (val.instantiate1 v k).replaceFVars _ = (val.instantiate1 v k).eraseFVarTys from rfl,
        show (b.instantiate1 v (k + 1)).replaceFVars _ = (b.instantiate1 v (k + 1)).eraseFVarTys from rfl,
        eraseFVarTys_instantiate1 t v k, eraseFVarTys_instantiate1 val v k,
        eraseFVarTys_instantiate1 b v (k + 1)]
    rfl
  | .proj sn idx e, v, k => by
    simp only [Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg (Expr.proj sn idx) (eraseFVarTys_instantiate1 e v k)

private theorem eraseFVarTys_instantiate1_abstract1 (id : Nat) (dom : Expr .anon) :
    ∀ (e : Expr .anon) (k : Nat),
      e.looseBVarsBounded k = true →
      ((e.abstract1 id k).instantiate1 (.fvar id dom) k).eraseFVarTys = e.eraseFVarTys
  | .bvar i, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    have hne : i ≠ k := by omega
    have hng : ¬ i > k := by omega
    simp [Expr.abstract1, hne, hng]
  | .fvar j t, k, _ => by
    simp only [Expr.abstract1]
    by_cases hji : j = id
    · subst hji; simp [Expr.eraseFVarTys, Expr.replaceFVars]
    · simp [hji, Expr.eraseFVarTys, Expr.replaceFVars]
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg₂ Expr.app
      (eraseFVarTys_instantiate1_abstract1 id dom f k h.1)
      (eraseFVarTys_instantiate1_abstract1 id dom a k h.2)
  | .lam t b bm, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg₂ (fun x y => Expr.lam x y bm)
      (eraseFVarTys_instantiate1_abstract1 id dom t k h.1)
      (eraseFVarTys_instantiate1_abstract1 id dom b (k + 1) h.2)
  | .forallE t b bm, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg₂ (fun x y => Expr.forallE x y bm)
      (eraseFVarTys_instantiate1_abstract1 id dom t k h.1)
      (eraseFVarTys_instantiate1_abstract1 id dom b (k + 1) h.2)
  | .letE t v b lm, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    rw [show ((t.abstract1 id k).instantiate1 (.fvar id dom) k).replaceFVars _ =
          ((t.abstract1 id k).instantiate1 (.fvar id dom) k).eraseFVarTys from rfl,
        show ((v.abstract1 id k).instantiate1 (.fvar id dom) k).replaceFVars _ =
          ((v.abstract1 id k).instantiate1 (.fvar id dom) k).eraseFVarTys from rfl,
        show ((b.abstract1 id (k + 1)).instantiate1 (.fvar id dom) (k + 1)).replaceFVars _ =
          ((b.abstract1 id (k + 1)).instantiate1 (.fvar id dom) (k + 1)).eraseFVarTys from rfl,
        eraseFVarTys_instantiate1_abstract1 id dom t k h.1.1,
        eraseFVarTys_instantiate1_abstract1 id dom v k h.1.2,
        eraseFVarTys_instantiate1_abstract1 id dom b (k + 1) h.2]
    rfl
  | .proj sn idx e, k, h => by
    simp only [Expr.looseBVarsBounded] at h
    simp only [Expr.abstract1, Expr.instantiate1, Expr.eraseFVarTys, Expr.replaceFVars]
    exact congrArg (Expr.proj sn idx) (eraseFVarTys_instantiate1_abstract1 id dom e k h)

private theorem looseBVarsBounded_abstract1 (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat),
      e.looseBVarsBounded k = true → (e.abstract1 id k).looseBVarsBounded (k + 1) = true
  | .bvar i, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq, Expr.abstract1] at h ⊢; omega
  | .fvar j _, k, _ => by
    simp only [Expr.abstract1]
    split <;> simp [Expr.looseBVarsBounded]
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by simp [Expr.abstract1, Expr.looseBVarsBounded]
  | .app f a, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.abstract1, Expr.looseBVarsBounded,
      looseBVarsBounded_abstract1 id f k h.1, looseBVarsBounded_abstract1 id a k h.2]
  | .lam t b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.abstract1, Expr.looseBVarsBounded,
      looseBVarsBounded_abstract1 id t k h.1, looseBVarsBounded_abstract1 id b (k + 1) h.2]
  | .forallE t b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.abstract1, Expr.looseBVarsBounded,
      looseBVarsBounded_abstract1 id t k h.1, looseBVarsBounded_abstract1 id b (k + 1) h.2]
  | .letE t v b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.abstract1, Expr.looseBVarsBounded,
      looseBVarsBounded_abstract1 id t k h.1.1, looseBVarsBounded_abstract1 id v k h.1.2,
      looseBVarsBounded_abstract1 id b (k + 1) h.2]
  | .proj _ _ e, k, h => by
    simp only [Expr.looseBVarsBounded] at h
    exact looseBVarsBounded_abstract1 id e k h

private theorem looseBVarsBounded_closeTelescope :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (body : Expr .anon),
      (∀ b ∈ bs, b.1.looseBVarsBounded 0 = true) →
      body.looseBVarsBounded 0 = true →
      (closeTelescope bs d body).looseBVarsBounded 0 = true
  | [], _, body, _, hb => hb
  | (dom, bm) :: bs, d, body, hbs, hb => by
    have ih := looseBVarsBounded_closeTelescope bs (d + 1) body (fun b h => hbs b (List.mem_cons_of_mem _ h)) hb
    have h1 : dom.looseBVarsBounded 0 = true := hbs (dom, bm) List.mem_cons_self
    have h2 : ((closeTelescope bs (d + 1) body).abstract1 d 0).looseBVarsBounded 1 = true :=
      looseBVarsBounded_abstract1 d _ 0 ih
    simp [closeTelescope, Expr.looseBVarsBounded, h1, h2]

private theorem openPisAtFvars_of_eraseFVarTys_eq :
    ∀ (n d : Nat) {e₁ e₂ : Expr .anon} {fvs₁ : List (Expr .anon)} {rest₁ : Expr .anon},
      e₁.eraseFVarTys = e₂.eraseFVarTys →
      openPisAtFvars n e₁ d = some (fvs₁, rest₁) →
      ∃ fvs₂ rest₂,
        openPisAtFvars n e₂ d = some (fvs₂, rest₂) ∧
        rest₁.eraseFVarTys = rest₂.eraseFVarTys
  | 0, _, e₁, e₂, fvs₁, rest₁, her, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], e₂, rfl, her⟩
  | n + 1, d, .forallE t₁ b₁ _, .forallE t₂ b₂ _, fvs₁, rest₁, her, h => by
    simp only [Expr.eraseFVarTys, Expr.replaceFVars, Expr.forallE.injEq] at her
    simp only [openPisAtFvars] at h
    cases hrec : openPisAtFvars n (b₁.instantiate1 (.fvar d t₁)) (d + 1) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinst : (b₁.instantiate1 (.fvar d t₁)).eraseFVarTys =
          (b₂.instantiate1 (.fvar d t₂)).eraseFVarTys := by
        rw [eraseFVarTys_instantiate1, eraseFVarTys_instantiate1]
        have hbEr : b₁.eraseFVarTys = b₂.eraseFVarTys := her.2.1
        rw [hbEr]
        rfl
      obtain ⟨fvs₂, rest₂, hopen₂, hrestEq⟩ := openPisAtFvars_of_eraseFVarTys_eq n (d + 1) hinst hrec
      exact ⟨.fvar d t₂ :: fvs₂, rest₂, by simp [openPisAtFvars, hopen₂], hrestEq⟩
  | _ + 1, _, .bvar _, _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, h | _ + 1, _, .lit _, _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, _, h => by simp [openPisAtFvars] at h
  | _ + 1, _, .forallE _ _ _, .bvar _, _, _, her, _ | _ + 1, _, .forallE _ _ _, .fvar _ _, _, _, her, _
  | _ + 1, _, .forallE _ _ _, .sort _, _, _, her, _ | _ + 1, _, .forallE _ _ _, .const _ _, _, _, her, _
  | _ + 1, _, .forallE _ _ _, .app _ _, _, _, her, _ | _ + 1, _, .forallE _ _ _, .lam _ _ _, _, _, her, _
  | _ + 1, _, .forallE _ _ _, .letE _ _ _ _, _, _, her, _ | _ + 1, _, .forallE _ _ _, .lit _, _, _, her, _
  | _ + 1, _, .forallE _ _ _, .proj _ _ _, _, _, her, _ => by
    simp [Expr.eraseFVarTys, Expr.replaceFVars] at her

/-- Opening `bs.length` Pis from `closeTelescope bs d body` at depth `d` always succeeds and
yields a conclusion `concl` with `concl.eraseFVarTys = body.eraseFVarTys` when `bs` and `body`
have `looseBVarsBounded 0 = true`. -/
theorem openPisAtFvars_closeTelescope_eraseFVarTys :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (body : Expr .anon),
      (∀ b ∈ bs, b.1.looseBVarsBounded 0 = true) →
      body.looseBVarsBounded 0 = true →
      ∃ fvs concl,
        openPisAtFvars bs.length (closeTelescope bs d body) d = some (fvs, concl) ∧
        concl.eraseFVarTys = body.eraseFVarTys
  | [], _, body, _, _ => ⟨[], body, rfl, rfl⟩
  | (dom, bm) :: bs, d, body, hbs, hb => by
    have hbs' : ∀ b ∈ bs, b.1.looseBVarsBounded 0 = true := fun b h => hbs b (List.mem_cons_of_mem _ h)
    obtain ⟨fvs', concl', hopen', her'⟩ := openPisAtFvars_closeTelescope_eraseFVarTys bs (d + 1) body hbs' hb
    have hclose0 : (closeTelescope bs (d + 1) body).looseBVarsBounded 0 = true :=
      looseBVarsBounded_closeTelescope bs (d + 1) body hbs' hb
    have herInst : (closeTelescope bs (d + 1) body).eraseFVarTys =
        (((closeTelescope bs (d + 1) body).abstract1 d 0).instantiate1 (.fvar d dom)).eraseFVarTys :=
      (eraseFVarTys_instantiate1_abstract1 d dom _ 0 hclose0).symm
    obtain ⟨fvs₂, concl₂, hopen₂, her₂⟩ :=
      openPisAtFvars_of_eraseFVarTys_eq bs.length (d + 1) herInst hopen'
    exact ⟨.fvar d dom :: fvs₂, concl₂, by simp [closeTelescope, openPisAtFvars, hopen₂],
      her₂.symm.trans her'⟩

private theorem openPisAtFvars_length_glue :
    ∀ (n d : Nat) {e : Expr .anon} {fvs : List (Expr .anon)} {rest : Expr .anon},
      openPisAtFvars n e d = some (fvs, rest) → fvs.length = n
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, d, .forallE _ b _, _, _, h => by
    simp only [openPisAtFvars] at h
    cases hrec : openPisAtFvars n (b.instantiate1 (.fvar d _)) (d + 1) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_cons]
      exact congrArg Nat.succ (openPisAtFvars_length_glue n (d + 1) hrec)
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [openPisAtFvars] at h

private theorem looseBVarsBounded_mkAppN (k : Nat) :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      f.looseBVarsBounded k = true →
      (∀ a ∈ args, a.looseBVarsBounded k = true) →
      (Expr.mkAppN f args).looseBVarsBounded k = true
  | f, [], hf, _ => hf
  | f, a :: args, hf, hargs =>
    looseBVarsBounded_mkAppN k (.app f a) args
      (by simp [Expr.looseBVarsBounded, hf, hargs a List.mem_cons_self])
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

private theorem openPisAtFvars_fvars_glue :
    ∀ (n d : Nat) {e : Expr .anon} {fvs : List (Expr .anon)} {rest : Expr .anon},
      openPisAtFvars n e d = some (fvs, rest) →
      ∀ x ∈ fvs, ∃ j t, x = .fvar j t
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; intro _ hx; nomatch hx
  | n + 1, d, .forallE dom b _, _, _, h => by
    simp only [openPisAtFvars] at h
    cases hrec : openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨d, dom, rfl⟩
      · exact openPisAtFvars_fvars_glue n (d + 1) hrec x hx'
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [openPisAtFvars] at h

/-- Every recursor type `gty` generated by `classGenRecTy g c = some gty` (with
`looseBVarsBounded 0 = true` on `g.pre`, `ifs`, `maj`) opens `g.pre.length + nIdx + 1` Pis at
depth `0` to a conclusion whose `getAppFn = .fvar (g.nP + s) tyP` (where `s` is class `c`'s
motive slot). -/
theorem hrecConcl_classGenRecTy {g : ClassGen .anon} {c : Nat} {gty : Expr .anon}
    (hty : classGenRecTy g c = some gty)
    (hpre0 : ∀ b ∈ g.pre, b.1.looseBVarsBounded 0 = true)
    (hmaj0 : ∀ ifs maj, g.major c g.pre.length = some (ifs, maj) →
      (∀ x ∈ ifs, x.fvarTypeD.looseBVarsBounded 0 = true) ∧ maj.looseBVarsBounded 0 = true) :
    ∃ (nIdx : Nat) (fvs : List (Expr .anon)) (concl tyP : Expr .anon),
      nIdx = (g.cls.getD c default).nIdx ∧
      openPisAtFvars (g.pre.length + nIdx + 1) gty 0 = some (fvs, concl) ∧
      concl.getAppFn = .fvar (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0) tyP := by
  unfold classGenRecTy at hty
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hty
  obtain ⟨⟨ifs, maj⟩, hmaj, rfl⟩ := hty
  have ⟨hifs0, hmajB0⟩ := hmaj0 ifs maj hmaj
  have hifsLen : ifs.length = (g.cls.getD c default).nIdx := by
    unfold ClassGen.major at hmaj
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hmaj
    obtain ⟨_, _, ⟨ifs', _⟩, hopen, rfl, _⟩ := hmaj
    exact openPisAtFvars_length_glue _ _ hopen
  have hifsFvar : ∀ x ∈ ifs, x.looseBVarsBounded 0 = true := by
    unfold ClassGen.major at hmaj
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hmaj
    obtain ⟨_, _, ⟨ifs', _⟩, hopen, rfl, _⟩ := hmaj
    intro x hx
    obtain ⟨j, t, rfl⟩ := openPisAtFvars_fvars_glue _ _ hopen x hx
    rfl
  let bs := g.pre ++ ifs.map g.binder ++ [(maj, g.bm)]
  have hbsLen : bs.length = g.pre.length + (g.cls.getD c default).nIdx + 1 := by
    simp only [bs, List.length_append, List.length_map, List.length_singleton, hifsLen]
  have hbs0 : ∀ b ∈ bs, b.1.looseBVarsBounded 0 = true := by
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact hpre0 b h1a
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1b
        exact hifs0 x hx
    · obtain rfl := List.mem_singleton.mp h2
      exact hmajB0
  let body := Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj])
  have hbody0 : body.looseBVarsBounded 0 = true := by
    refine looseBVarsBounded_mkAppN 0 _ _ rfl (fun x hx => ?_)
    rcases List.mem_append.mp hx with h1 | h2
    · exact hifsFvar x h1
    · obtain rfl := List.mem_singleton.mp h2; rfl
  obtain ⟨fvs, concl, hopen, her⟩ := openPisAtFvars_closeTelescope_eraseFVarTys bs 0 body hbs0 hbody0
  rw [hbsLen] at hopen
  have hfn : ∃ tyP, concl.getAppFn = .fvar (g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0) tyP := by
    have h := congrArg Expr.getAppFn her
    rw [eraseFVarTys_getAppFn, eraseFVarTys_getAppFn] at h
    have hbfn : body.getAppFn = g.motVar c := by
      simp only [body, Expr.getAppFn_mkAppN]; rfl
    rw [hbfn] at h
    unfold ClassGen.motVar ClassGen.slotVar at h
    cases hc : concl.getAppFn with
    | fvar q tyP =>
      rw [hc] at h
      simp only [Expr.eraseFVarTys, Expr.replaceFVars] at h
      injection h with hq _
      exact ⟨tyP, by rw [hq]⟩
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ =>
      rw [hc] at h; simp [Expr.eraseFVarTys, Expr.replaceFVars] at h
  obtain ⟨tyP, hfn⟩ := hfn
  exact ⟨(g.cls.getD c default).nIdx, fvs, concl, tyP, rfl, hopen, hfn⟩

/-- Transfer `hrecConcl` across `Expr.resetMeta` equality. -/
theorem hrecConcl_of_resetMeta_eq {n nP c : Nat} {ty₁ ty₂ : Expr .anon}
    {fvs₁ : List (Expr .anon)} {concl₁ tyP₁ : Expr .anon}
    (hrm : ty₁.resetMeta = ty₂.resetMeta)
    (hopen₁ : openPisAtFvars n ty₁ 0 = some (fvs₁, concl₁))
    (hfn₁ : concl₁.getAppFn = .fvar (nP + c) tyP₁) :
    ∃ (fvs₂ : List (Expr .anon)) (concl₂ tyP₂ : Expr .anon),
      openPisAtFvars n ty₂ 0 = some (fvs₂, concl₂) ∧
      concl₂.getAppFn = .fvar (nP + c) tyP₂ := by
  obtain ⟨fvs₂, concl₂, hopen₂, _, hconclRm⟩ := openPisAtFvars_of_resetMeta_eq n 0 hrm hopen₁
  have h := congrArg Expr.getAppFn hconclRm
  rw [Expr.resetMeta_getAppFn, Expr.resetMeta_getAppFn, hfn₁] at h
  cases hf₂ : concl₂.getAppFn with
  | fvar q tyP₂ =>
    rw [hf₂] at h
    simp only [Expr.resetMeta, Expr.fvar.injEq] at h
    exact ⟨fvs₂, concl₂, tyP₂, hopen₂, by rw [hf₂, ← h.1]⟩
  | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ =>
    rw [hf₂] at h; simp [Expr.resetMeta] at h

private theorem piBinders_len_closeTelescope :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (body : Expr .anon),
      (∀ t b bm, body ≠ .forallE t b bm) →
      (closeTelescope bs d body).piBinders.1.length = bs.length
  | [], _, body, hne => by
    cases body with
    | forallE t b bm => exact absurd rfl (hne t b bm)
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  | (_, _) :: bs, d, body, hne => by
    simp only [closeTelescope, Expr.piBinders, List.length_cons]
    rw [abstract1_piBinders_len, piBinders_len_closeTelescope bs (d + 1) body hne]

private theorem piResult_closeTelescope_ne_sort :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (body : Expr .anon),
      (∀ t b bm, body ≠ .forallE t b bm) →
      (∀ u, body ≠ .sort u) →
      ∀ u, (closeTelescope bs d body).piResult ≠ .sort u
  | [], _, body, hne, hns, u => by
    cases body with
    | forallE t b bm => exact absurd rfl (hne t b bm)
    | sort v => exact hns u
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      intro h; cases h
  | (_, _) :: bs, d, body, hne, hns, u => by
    simp only [closeTelescope, Expr.piResult]
    rw [abstract1_piResult]
    intro hsort
    cases hr : (closeTelescope bs (d + 1) body).piResult with
    | sort v => exact piResult_closeTelescope_ne_sort bs (d + 1) body hne hns v hr
    | fvar j t =>
      rw [hr] at hsort
      simp only [Expr.abstract1] at hsort
      split at hsort <;> cases hsort
    | bvar _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ =>
      rw [hr] at hsort; cases hsort

private theorem looseBVarsBounded_instantiate1_fvar (id : Nat) (t : Expr .anon) :
    ∀ (e : Expr .anon) (k : Nat),
      e.looseBVarsBounded (k + 1) = true → (e.instantiate1 (.fvar id t) k).looseBVarsBounded k = true
  | .bvar i, k, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1]
    split
    · rfl
    · split <;> (simp [Expr.looseBVarsBounded]; omega)
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1_fvar id t f k h.1,
      looseBVarsBounded_instantiate1_fvar id t a k h.2]
  | .lam dom b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1_fvar id t dom k h.1,
      looseBVarsBounded_instantiate1_fvar id t b (k + 1) h.2]
  | .forallE dom b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1_fvar id t dom k h.1,
      looseBVarsBounded_instantiate1_fvar id t b (k + 1) h.2]
  | .letE dom v b _, k, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1_fvar id t dom k h.1.1,
      looseBVarsBounded_instantiate1_fvar id t v k h.1.2,
      looseBVarsBounded_instantiate1_fvar id t b (k + 1) h.2]
  | .proj _ _ e, k, h => by
    simp only [Expr.looseBVarsBounded] at h
    exact looseBVarsBounded_instantiate1_fvar id t e k h

private theorem openPisAtFvars_looseBVarsBounded_zero :
    ∀ (n d : Nat) {e : Expr .anon} {zs : List (Expr .anon)} {r : Expr .anon},
      e.looseBVarsBounded 0 = true → openPisAtFvars n e d = some (zs, r) →
      (∀ z ∈ zs, z.fvarTypeD.looseBVarsBounded 0 = true) ∧ r.looseBVarsBounded 0 = true
  | 0, _, _, _, _, he, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ hx => nomatch hx), he⟩
  | n + 1, d, .forallE t body _, _, _, he, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at he
    simp only [openPisAtFvars] at h
    cases hrec : openPisAtFvars n (body.instantiate1 (.fvar d t)) (d + 1) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinst0 : (body.instantiate1 (.fvar d t)).looseBVarsBounded 0 = true :=
        looseBVarsBounded_instantiate1_fvar d t body 0 he.2
      obtain ⟨hzs, hr⟩ := openPisAtFvars_looseBVarsBounded_zero n (d + 1) hinst0 hrec
      refine ⟨fun z hz => ?_, hr⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact he.1
      · exact hzs z hz'
  | _ + 1, _, .bvar _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, h | _ + 1, _, .sort _, _, _, _, h
  | _ + 1, _, .const _ _, _, _, _, h | _ + 1, _, .app _ _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, h | _ + 1, _, .lit _, _, _, _, h | _ + 1, _, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

/-- Every minor premise type generated by `ClassGen.minorTy g c x d = some mty` satisfies
`MinorSlotAt g.nP (List.range nMot) d mty` whenever class `c`'s motive slot is `c < nMot`
and the field/IH domains and conclusion have `looseBVarsBounded 0 = true`. -/
theorem minorSlotAt_classGen_minorTy {g : ClassGen .anon} {nMot c d : Nat}
    {x : ClassCtor .anon} {mty : Expr .anon}
    (hmty : g.minorTy c x d = some mty)
    (hmotSlot : (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 = c)
    (hcLt : c < nMot)
    (h0 : ∀ fvs res, openPisAtFvars x.nF x.tyD d = some (fvs, res) →
      (∀ fv ∈ fvs, fv.fvarTypeD.looseBVarsBounded 0 = true) ∧ res.looseBVarsBounded 0 = true ∧
      (∀ a ∈ (g.cls.getD c default).ds, a.looseBVarsBounded 0 = true) ∧
      (∀ ws, targetPiDomsWith fvs x.tyN = some ws →
        ∀ w ∈ ws, w.looseBVarsBounded 0 = true)) :
    MinorSlotAt g.nP (List.range nMot) d mty := by
  unfold ClassGen.minorTy at hmty
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hmty
  obtain ⟨⟨fvs, res⟩, hopenF, ws, hws, ihs, hihs, rfl⟩ := hmty
  obtain ⟨hfvs0, hres0, hds0, hws0⟩ := h0 fvs res hopenF
  set ci := g.cls.getD c default
  set ctorApp := Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)
  set concl := Expr.mkAppN (g.motVar c) (res.getAppArgs.drop ci.nPc ++ [ctorApp])
  have hconclApp : ∃ f a, concl = .app f a := by
    have hsnoc : ∀ (h : Expr .anon) (xs : List (Expr .anon)) (y : Expr .anon),
        Expr.mkAppN h (xs ++ [y]) = .app (Expr.mkAppN h xs) y := by
      intro h xs y
      induction xs generalizing h with
      | nil => rfl
      | cons z zs ih => exact ih (.app h z)
    exact ⟨_, _, hsnoc _ _ _⟩
  obtain ⟨cf, ca, hcfca⟩ := hconclApp
  have hneForall : ∀ t b bm, concl ≠ .forallE t b bm := by
    intro t b bm h; rw [hcfca] at h; cases h
  have hneSort : ∀ u, concl ≠ .sort u := by
    intro u h; rw [hcfca] at h; cases h
  refine ⟨piResult_closeTelescope_ne_sort _ d concl hneForall hneSort, ?_⟩
  have hpbLen : (closeTelescope (fvs.map g.binder ++ ihs) d concl).piBinders.1.length =
      (fvs.map g.binder ++ ihs).length :=
    piBinders_len_closeTelescope _ d concl hneForall
  have hfvsB0 : ∀ fv ∈ fvs, fv.looseBVarsBounded 0 = true := by
    intro fv hfv
    obtain ⟨j, t, rfl⟩ := openPisAtFvars_fvars_glue _ _ hopenF fv hfv
    rfl
  have hresArgs0 : ∀ a ∈ res.getAppArgs, a.looseBVarsBounded 0 = true := by
    have go : ∀ e : Expr .anon, e.looseBVarsBounded 0 = true →
        ∀ a ∈ e.getAppArgs, a.looseBVarsBounded 0 = true := by
      intro e
      induction e with
      | app f a ihf _ =>
        intro h x hx
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
        simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact ihf h.1 x h1
        · exact h.2
      | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => intro _ _ hx; nomatch hx
    exact go res hres0
  have hctor0 : ctorApp.looseBVarsBounded 0 = true := by
    refine looseBVarsBounded_mkAppN 0 _ _ rfl (fun a ha => ?_)
    rcases List.mem_append.mp ha with h1 | h2
    · exact hds0 a h1
    · exact hfvsB0 a h2
  have hconcl0 : concl.looseBVarsBounded 0 = true := by
    refine looseBVarsBounded_mkAppN 0 _ _ rfl (fun a ha => ?_)
    rcases List.mem_append.mp ha with h1 | h2
    · exact hresArgs0 a (List.mem_of_mem_drop h1)
    · obtain rfl := List.mem_singleton.mp h2; exact hctor0
  have hihs0 : ∀ b ∈ ihs, b.1.looseBVarsBounded 0 = true := by
    have hmapM : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
        xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
      intro α β f xs
      induction xs with
      | nil => intro ys h; simp at h; subst h; intro _ hy; nomatch hy
      | cons a as ih =>
        intro ys h
        rw [List.mapM_cons] at h
        simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨b, hb, bs, hbs, rfl⟩ := h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨a, List.mem_cons_self, hb⟩
        · obtain ⟨x, hx, hfx⟩ := ih hbs y hy'
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    intro b hb
    obtain ⟨l, _, hl⟩ := hmapM hihs b hb
    dsimp only at hl
    cases hihP : g.ihParts _ _ (ws.getD _ default) _ with
    | none => rw [hihP] at hl; cases hl
    | some p =>
      rw [hihP] at hl
      cases hl
      rcases p with ⟨xs, idx⟩
      unfold ClassGen.ihParts at hihP
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hihP
      obtain ⟨⟨xs', leaf⟩, hopenIH, rfl, rfl⟩ := hihP
      have hxsFvar : ∀ z ∈ xs', z.looseBVarsBounded 0 = true := by
        intro z hz
        obtain ⟨j, t, rfl⟩ := openPisAtFvars_fvars_glue _ _ hopenIH z hz
        rfl
      have getD_at : ∀ {α : Type} (xs : List α) (i : Nat) (d₀ : α) (hi : i < xs.length),
          xs.getD i d₀ = xs[i]'hi := fun xs i d₀ hi => by
        unfold List.getD; rw [List.getElem?_eq_getElem hi]; rfl
      have hwsLen : ws.length = fvs.length := by
        have go : ∀ (xs : List (Expr .anon)) (e : Expr .anon) (ys : List (Expr .anon)),
            targetPiDomsWith xs e = some ys → ys.length = xs.length := by
          intro xs
          induction xs with
          | nil =>
            intro e ys h
            simp only [targetPiDomsWith, Option.some.injEq] at h
            subst h; rfl
          | cons z zs ih =>
            intro e ys h
            cases e with
            | forallE dom body _ =>
              simp only [targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨ys', hys', rfl⟩ := h
              exact congrArg Nat.succ (ih _ _ hys')
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
            | lit _ | proj _ _ _ => simp [targetPiDomsWith] at h
        exact go fvs x.tyN ws hws
      have hfvsLen : fvs.length = x.nF := openPisAtFvars_length_glue _ _ hopenF
      have hlIn : l ∈ List.range ((List.range x.nF).filterMap fun i =>
          match x.kinds.getD i .ordinary with
          | .recursive t tele => some (i, t, tele)
          | .ordinary => none).length := by assumption
      have hiLt : (((List.range x.nF).filterMap fun i =>
          match x.kinds.getD i .ordinary with
          | .recursive t tele => some (i, t, tele)
          | .ordinary => none).getD l default).1 < x.nF := by
        have hlLt := List.mem_range.mp hlIn
        have hmem : ((List.range x.nF).filterMap fun i =>
            match x.kinds.getD i .ordinary with
            | .recursive t tele => some (i, t, tele)
            | .ordinary => none).getD l default ∈
            ((List.range x.nF).filterMap fun i =>
              match x.kinds.getD i .ordinary with
              | .recursive t tele => some (i, t, tele)
              | .ordinary => none) := by
          rw [getD_at _ _ _ hlLt]
          exact List.getElem_mem hlLt
        obtain ⟨i, hi, hmatch⟩ := List.mem_filterMap.mp hmem
        cases hk : x.kinds.getD i .ordinary with
        | ordinary => rw [hk] at hmatch; cases hmatch
        | recursive t tele =>
          rw [hk] at hmatch
          injection hmatch with heq
          rw [← heq]
          exact List.mem_range.mp hi
      have hwB0 : (ws.getD (((List.range x.nF).filterMap fun i =>
          match x.kinds.getD i .ordinary with
          | .recursive t tele => some (i, t, tele)
          | .ordinary => none).getD l default).1 default).looseBVarsBounded 0 = true := by
        have hlt : (((List.range x.nF).filterMap fun i =>
            match x.kinds.getD i .ordinary with
            | .recursive t tele => some (i, t, tele)
            | .ordinary => none).getD l default).1 < ws.length := by omega
        rw [getD_at _ _ _ hlt]
        exact hws0 ws hws _ (List.getElem_mem hlt)
      obtain ⟨hxsT0, hleaf0⟩ := openPisAtFvars_looseBVarsBounded_zero _ _ hwB0 hopenIH
      refine looseBVarsBounded_closeTelescope _ _ _ (fun b' hb' => ?_) ?_
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb'
        exact hxsT0 z hz
      · refine looseBVarsBounded_mkAppN 0 _ _ rfl (fun a ha => ?_)
        rcases List.mem_append.mp ha with h1 | h2
        · have go : ∀ e : Expr .anon, e.looseBVarsBounded 0 = true →
              ∀ a ∈ e.getAppArgs, a.looseBVarsBounded 0 = true := by
            intro e
            induction e with
            | app f a ihf _ =>
              intro h y hy
              simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
              simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hy
              rcases hy with hy1 | rfl
              · exact ihf h.1 y hy1
              · exact h.2
            | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
            | lit _ | proj _ _ _ => intro _ _ hy; nomatch hy
          exact go leaf hleaf0 a (List.mem_of_mem_drop h1)
        · obtain rfl := List.mem_singleton.mp h2
          refine looseBVarsBounded_mkAppN 0 _ _ ?_ hxsFvar
          have hltF : (((List.range x.nF).filterMap fun i =>
              match x.kinds.getD i .ordinary with
              | .recursive t tele => some (i, t, tele)
              | .ordinary => none).getD l default).1 < fvs.length := by omega
          exact (getD_at fvs _ default hltF).symm ▸ hfvsB0 _ (List.getElem_mem hltF)
  have hbs0 : ∀ b ∈ fvs.map g.binder ++ ihs, b.1.looseBVarsBounded 0 = true := by
    intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp h1
      exact hfvs0 fv hfv
    · exact hihs0 b h2
  obtain ⟨fvs', concl', hopen', her'⟩ :=
    openPisAtFvars_closeTelescope_eraseFVarTys (fvs.map g.binder ++ ihs) d concl hbs0 hconcl0
  have hfn' : ∃ tyP', concl'.getAppFn = .fvar (g.nP + c) tyP' := by
    have h := congrArg Expr.getAppFn her'
    rw [eraseFVarTys_getAppFn, eraseFVarTys_getAppFn] at h
    have hcfn : concl.getAppFn = g.motVar c := by
      simp only [concl, Expr.getAppFn_mkAppN]; rfl
    rw [hcfn] at h
    unfold ClassGen.motVar ClassGen.slotVar at h
    rw [hmotSlot] at h
    cases hf : concl'.getAppFn with
    | fvar q tyP' =>
      rw [hf] at h
      simp only [Expr.eraseFVarTys, Expr.replaceFVars] at h
      injection h with hq _
      exact ⟨tyP', by rw [hq]⟩
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ =>
      rw [hf] at h; simp [Expr.eraseFVarTys, Expr.replaceFVars] at h
  obtain ⟨tyP', hfn'⟩ := hfn'
  have hlast' : ∃ la', concl'.getAppArgs.getLast? = some la' ∧ la'.getAppFn = .const x.cv.name ci.lvls := by
    have h := congrArg (fun e => e.getAppArgs.getLast?) her'
    rw [eraseFVarTys_getAppArgs, eraseFVarTys_getAppArgs, List.getLast?_map, List.getLast?_map] at h
    have hclast : concl.getAppArgs.getLast? = some ctorApp := by
      rw [show concl.getAppArgs = res.getAppArgs.drop ci.nPc ++ [ctorApp] by
        simp [concl, Expr.getAppArgs_mkAppN, ClassGen.motVar, ClassGen.slotVar, Expr.getAppArgs]]
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    rw [hclast, Option.map_some] at h
    cases hl : concl'.getAppArgs.getLast? with
    | none => rw [hl] at h; simp at h
    | some la' =>
      rw [hl, Option.map_some, Option.some.injEq] at h
      have hfnL := congrArg Expr.getAppFn h
      rw [eraseFVarTys_getAppFn, eraseFVarTys_getAppFn] at hfnL
      have hcL : ctorApp.getAppFn = .const x.cv.name ci.lvls := by
        simp only [ctorApp, Expr.getAppFn_mkAppN]; rfl
      rw [hcL] at hfnL
      cases hfa : la'.getAppFn with
      | const C us =>
        rw [hfa] at hfnL
        simp only [Expr.eraseFVarTys, Expr.replaceFVars, Expr.const.injEq] at hfnL
        obtain ⟨rfl, rfl⟩ := hfnL
        exact ⟨la', rfl, hfa⟩
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ =>
        rw [hfa] at hfnL; simp [Expr.eraseFVarTys, Expr.replaceFVars] at hfnL
  obtain ⟨la', hlast', hctor'⟩ := hlast'
  rw [← hpbLen] at hopen'
  exact ⟨_, (classReadMinor_of_shape hopen' hfn' (classOfMotiveVar_range hcLt) hlast' hctor').choose_spec⟩

/-! ## Section 3 (G5a): `caps.ruleK = false` on modeled block members & `checkStoredRecs` -/

/-- For any block with `p₁.k ≠ 1` (e.g., any mutual block with `k ≥ 2` members), every member's
`blockCapsAt p₁ mi isRec` has `ruleK = false`. -/
theorem blockCapsAt_ruleK_false_of_k_ne_one (p₁ : BlockShape .anon) (mi : Nat) (isRec : Bool)
    (hk : p₁.k ≠ 1) :
    (blockCapsAt p₁ mi isRec).ruleK = false := by
  unfold blockCapsAt
  cases hct : (p₁.members.getD mi default).ctors with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil =>
      dsimp only
      have hne : (p₁.k == 1) = false := beq_false_of_ne hk
      simp [hne]
    | cons _ _ => rfl

/-- General condition for `(blockCapsAt p₁ mi isRec).ruleK = false`: holds whenever `p₁.k ≠ 1`,
`p₁.isProp = false`, or member `mi` does not have a single 0-field constructor. -/
theorem blockCapsAt_ruleK_false_of_not_unit_prop (p₁ : BlockShape .anon) (mi : Nat) (isRec : Bool)
    (h : p₁.k ≠ 1 ∨ p₁.isProp = false ∨
      ∀ c, (p₁.members.getD mi default).ctors = [c] → c.2 ≠ 0) :
    (blockCapsAt p₁ mi isRec).ruleK = false := by
  unfold blockCapsAt
  cases hct : (p₁.members.getD mi default).ctors with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil =>
      dsimp only
      rcases h with hk | hprop | hnf
      · simp [beq_false_of_ne hk]
      · simp [hprop]
      · simp [beq_false_of_ne (hnf c hct)]
    | cons _ _ => rfl

/-- Looking up `cvTa.name` in `consBlockInds p₁ isRec cvTas i env` returns the exact
`.indInfo cvTa (blockCapsAt p₁ (i + mi) isRec)` whenever `cvTas.map (·.name)` is `Nodup`. -/
theorem consBlockInds_find?_at {p₁ : BlockShape .anon} {isRec : Bool} :
    ∀ {cvTas : List (ConstantVal .anon)} {i : Nat} {env : Env .anon}
      {mi : Nat} {cvTa : ConstantVal .anon},
      (cvTas.map (·.name)).Nodup →
      cvTas[mi]? = some cvTa →
      (consBlockInds p₁ isRec cvTas i env).find? cvTa.name =
        some (.indInfo cvTa (blockCapsAt p₁ (i + mi) isRec))
  | [], _, _, _, _, _, h => by simp at h
  | x :: rest, i, env, 0, cvTa, hnd, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst cvTa
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnotMem : x.name ∉ rest.map (·.name) := hnd.1
    have hpres : ∀ (xs : List (ConstantVal .anon)) (j : Nat) (e : Env .anon),
        x.name ∉ xs.map (·.name) →
        (consBlockInds p₁ isRec xs j e).find? x.name = e.find? x.name := by
      intro xs
      induction xs with
      | nil => intro _ _ _; rfl
      | cons y ys ih =>
        intro j e hnm
        simp only [List.map_cons, List.mem_cons, not_or] at hnm
        unfold consBlockInds
        rw [ih (j + 1) _ hnm.2, Env.find?_cons]
        simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ne.symm hnm.1]
    unfold consBlockInds
    rw [hpres rest (i + 1) _ hnotMem, Env.find?_cons, Nat.add_zero]
    simp [ConstantInfo.name, ConstantInfo.toConstantVal]
  | x :: rest, i, env, mi + 1, cvTa, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    unfold consBlockInds
    have ih := consBlockInds_find?_at (p₁ := p₁) (isRec := isRec)
      (cvTas := rest) (i := i + 1) (env := ⟨.indInfo x (blockCapsAt p₁ i isRec) :: env.consts⟩)
      (mi := mi) (cvTa := cvTa) hnd.2 (by simpa using h)
    rwa [show i + 1 + mi = i + (mi + 1) by omega] at ih

/-- `consBlockCtors` preserves `find? k` whenever `k` is not the name of any constructor in `ctorsAs`. -/
theorem consBlockCtors_find?_of_not_mem {nP : Nat} :
    ∀ {ctorsAs : List (List (ConstantVal .anon × Nat))} {env : Env .anon} {k : Key .anon},
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.name ≠ k) →
      (consBlockCtors nP ctorsAs env).find? k = env.find? k
  | [], _, _, _ => rfl
  | cs :: css, env, k, hne => by
    have hsum : ∀ (xs : List (ConstantVal .anon × Nat)) (e : Env .anon),
        (∀ c ∈ xs, c.1.name ≠ k) → (consSumCtors nP xs e).find? k = e.find? k := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons c rest ih =>
        intro e hxs
        unfold consSumCtors
        rw [ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)), Env.find?_cons]
        simp [ConstantInfo.name, ConstantInfo.toConstantVal, hxs c List.mem_cons_self]
    unfold consBlockCtors
    rw [consBlockCtors_find?_of_not_mem (fun xs hxs => hne xs (List.mem_cons_of_mem _ hxs)),
      hsum cs env (hne cs List.mem_cons_self)]

/-- Looking up constructor `c.1.name` in `consBlockCtors nP ctorsAs env` returns `.ctorInfo c.1 nP c.2`
when all constructor names across `ctorsAs` are `Nodup`. -/
theorem consBlockCtors_find?_ctor {nP : Nat} :
    ∀ {ctorsAs : List (List (ConstantVal .anon × Nat))} {env : Env .anon}
      {cs : List (ConstantVal .anon × Nat)} {c : ConstantVal .anon × Nat},
      ((ctorsAs.flatten).map (·.1.name)).Nodup →
      cs ∈ ctorsAs → c ∈ cs →
      (consBlockCtors nP ctorsAs env).find? c.1.name = some (.ctorInfo c.1 nP c.2)
  | [], _, _, _, _, hcs, _ => nomatch hcs
  | xs :: xss, env, cs, c, hnd, hcs, hc => by
    rw [List.flatten_cons, List.map_append, List.nodup_append] at hnd
    have hsumFind : ∀ (ys : List (ConstantVal .anon × Nat)) (e : Env .anon)
        (y : ConstantVal .anon × Nat),
        (ys.map (·.1.name)).Nodup → y ∈ ys →
        (consSumCtors nP ys e).find? y.1.name = some (.ctorInfo y.1 nP y.2) := by
      intro ys
      induction ys with
      | nil => intro _ _ _ hy; nomatch hy
      | cons z zs ih =>
        intro e y hndY hy
        rw [List.map_cons, List.nodup_cons] at hndY
        rcases List.mem_cons.mp hy with rfl | hy'
        · unfold consSumCtors
          have hpres : ∀ (ws : List (ConstantVal .anon × Nat)) (e' : Env .anon),
              y.1.name ∉ ws.map (·.1.name) →
              (consSumCtors nP ws e').find? y.1.name = e'.find? y.1.name := by
            intro ws
            induction ws with
            | nil => intro _ _; rfl
            | cons w ws ihw =>
              intro e' hnm
              simp only [List.map_cons, List.mem_cons, not_or] at hnm
              unfold consSumCtors
              rw [ihw _ hnm.2, Env.find?_cons]
              simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ne.symm hnm.1]
          rw [hpres zs _ hndY.1, Env.find?_cons]
          simp [ConstantInfo.name, ConstantInfo.toConstantVal]
        · unfold consSumCtors
          exact ih _ y hndY.2 hy'
    unfold consBlockCtors
    rcases List.mem_cons.mp hcs with rfl | hmem
    · rw [consBlockCtors_find?_of_not_mem (fun ys hys y hy => by
        intro heq
        exact hnd.2.2 c.1.name (List.mem_map_of_mem hc) y.1.name
          (List.mem_map_of_mem (List.mem_flatten.mpr ⟨ys, hys, hy⟩)) heq.symm)]
      exact hsumFind cs env c hnd.1 hc
    · exact consBlockCtors_find?_ctor hnd.2.1 hmem hc

/-- `recRuleKOf find? ctor = false` whenever either `ctor` resolves to a constructor with
`cnF ≠ 0` or its target inductive's `caps.ruleK = false`. -/
theorem recRuleKOf_false_of_ctor_target {find? : Key .anon → Option (ConstantInfo .anon)}
    {ctor : Key .anon}
    (h : ∀ cvj nP cnF T us cv caps,
      find? ctor = some (.ctorInfo cvj nP cnF) →
      cvj.type.piResult.getAppFn = .const T us →
      find? T = some (.indInfo cv caps) →
      caps.ruleK = false ∨ cnF ≠ 0) :
    recRuleKOf find? ctor = false := by
  unfold recRuleKOf
  cases hfc : find? ctor with
  | none => rfl
  | some ci =>
    cases ci with
    | ctorInfo cvj nP cnF =>
      dsimp only
      cases hfn : cvj.type.piResult.getAppFn with
      | const T us =>
        dsimp only
        cases hft : find? T with
        | none => rfl
        | some ciT =>
          cases ciT with
          | indInfo cv caps =>
            dsimp only
            rcases h cvj nP cnF T us cv caps hfc hfn hft with hrk | hnf
            · simp [hrk]
            · simp [beq_false_of_ne hnf]
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _
          | recInfo _ _ _ _ | projInfo _ => rfl
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _
    | recInfo _ _ _ _ | projInfo _ => rfl

/-- Discharges `kShapeOk find? rP M = true` using only the member-local condition on `M.ctors`
(no universal `caps.ruleK = false` over prior inductives in `cS.env` required!). -/
theorem kShapeOk_of_member_ctors {find? : Key .anon → Option (ConstantInfo .anon)}
    {rP : Nat} {M : TargetMajor .anon}
    (h : M.member.isSome = true →
      ∀ c ∈ M.ctors, recRuleKOf find? c.1.name = false) :
    kShapeOk find? rP M = true := by
  unfold kShapeOk
  cases hm : M.member with
  | none => rfl
  | some m =>
    simp only [Option.isNone_some, Bool.false_or, List.all_eq_true]
    intro c hc
    rw [h (by simp [hm]) c hc]
    rfl

/-- Member-local replacement for `checkStoredRecs_of_scopedRecSlots_letFree`: discharges
`checkStoredRecs find? p rd (Declared.block data es) out = .ok out` requiring `recRuleKOf = false`
only on the current block's own member constructors, and supporting both `blockHasLet p = false`
and `blockHasLet p = true` via `leanRecEq_of_zetaBindersFuel` and `checkStoredLets`. -/
theorem checkStoredRecs_of_member_ruleK_false {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon}
    {data : List Member} {es : List Eliminator}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (h1 : es.length = out.length)
    (hnoK : ∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some g → g.2.1.member.isSome = true →
      ∀ c ∈ g.2.1.ctors, recRuleKOf find? c.1.name = false)
    (hslots : ∀ (j : Nat) (e : Eliminator)
      (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out[j]? = some g →
      e.key = g.1.name ∧
      e.params = g.1.levelParams ∧
      e.rules.length = g.2.2.length ∧
      e.rules.length = g.2.1.ctors.length ∧
      (∀ (k : Nat) (r : RecRule .anon) (ct : ConstantVal .anon × Nat),
        e.rules[k]? = some r → g.2.1.ctors[k]? = some ct → r.ctor = ct.1.name ∧ r.nfields = ct.2) ∧
      (blockHasLet p = true →
        g.2.1.member.isSome = true ∧
        checkStoredLets find? p rd g.2.1.ctors e.type (e.rules.map (·.rhs)) = true) ∧
      ∃ sh,
        storedRecShape p rd j g.2.1 = some sh ∧
        sh.rules.length = g.2.2.length ∧
        letFree g.1.type = true ∧
        g.1.type.hasFvar = false ∧
        g.1.type.allLevelParamsDefined g.1.levelParams = true ∧
        ZetaAtFuel.ZetaBindersFuel (blockHasLet p) (leanFuel g.1.type)
          (sh.typePos g.1.type) .plain g.1.type e.type ∧
        ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
          sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
          ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
            letFree gr = true ∧
            gr.hasFvar = false ∧
            gr.allLevelParamsDefined g.1.levelParams = true ∧
            ZetaAtFuel.ZetaBindersFuel (blockHasLet p) (leanFuel gr)
              (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr ∧
            let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
              (sh.typePos g.1.type) .plain g.1.type
            let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
              (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
            let rP := sh.nP + sh.slots.length
            cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) :
    checkStoredRecs (m := CheckM .anon) find? p rd (Declared.block data es) out = .ok out := by
  refine checkStoredRecs_ok (Declared.split data es) (by simpa using h1) rfl ?_
  intro j s g g' hs hg hg'
  have hgg' : g' = g := Option.some.inj (hg'.symm.trans hg)
  rw [hgg']
  rw [List.getElem?_map] at hs
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hname, hlps, hlenG, hlenC, hzip, hlets, sh, hsh, hshLen, hlf, hfv, htyLps, htyZm, hrules⟩ :=
    hslots j e g he hg
  have hk := kShapeOk_of_member_ctors (find? := find?) (rP := p.rulePrefixAt j) (M := g.2.1)
    (hnoK j g hg)
  have heq : leanRecEq find? g.1.levelParams { sh with lets := blockHasLet p } g.1.type g.2.2 e.type
      (e.rules.map (·.rhs)) = .ok (g.1.type, g.2.2) :=
    leanRecEq_of_zetaBindersFuel (sh := { sh with lets := blockHasLet p })
      hshLen (by simp [hshLen, hlenG]) hlf hfv htyLps htyZm hrules
  have hrec : checkStoredRec (m := CheckM .anon) find? p rd (blockHasLet p) j e.split g =
      .ok ({ g.1 with type := g.1.type }, g.2.1, g.2.2) :=
    checkStoredRec_ok hname hlps hlenG hlenC hzip hk hsh heq (fun _ => rfl) hlets
  have hgEq : ({ g.1 with type := g.1.type }, g.2.1, g.2.2) = g := by cases g; rfl
  rwa [hgEq] at hrec

/-- Discharges `StoredRecsRun find? p rd (Declared.block data es) out out'` with
member-local `recRuleKOf = false` and arbitrary `out'` accepted by `leanRecEq`. -/
theorem storedRecsRun_of_member_ruleK_false {find? : Key .anon → Option (ConstantInfo .anon)}
    {p : BlockShape .anon} {rd : ClassRead .anon}
    {data : List Member} {es : List Eliminator}
    {out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (h1 : es.length = out.length)
    (h2 : out'.length = out.length)
    (hnoK : ∀ (j : Nat) (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some g → g.2.1.member.isSome = true →
      ∀ c ∈ g.2.1.ctors, recRuleKOf find? c.1.name = false)
    (hslots : ∀ (j : Nat) (e : Eliminator)
      (g x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out[j]? = some g → out'[j]? = some x →
      e.key = g.1.name ∧
      e.params = g.1.levelParams ∧
      x.2.1 = g.2.1 ∧
      x.1 = { g.1 with type := x.1.type } ∧
      ∃ (sh : LeanRecShape) (l : Bool),
        storedRecShape p rd j g.2.1 = some sh ∧
        leanRecEq find? g.1.levelParams { sh with lets := l } g.1.type g.2.2 e.type
          (e.rules.map (·.rhs)) = .ok (x.1.type, x.2.2) ∧
        (g.2.1.member = none →
          auxMajorRead p j g.2.1.nPc g.1.levelParams x.1.type =
            auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type)) :
    StoredRecsRun find? p rd (Declared.block data es) out out' := by
  refine ⟨data.map (·.cv), (data.flatMap (·.ctors)).map FieldRow.split, es.map (·.split),
    Declared.split data es, by simpa using h1, h2, ?_⟩
  intro j s g x hs hg hx
  rw [List.getElem?_map] at hs
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hname, hlps, hM, hx1, sh, l, hsh, hleq, haux⟩ := hslots j e g x he hg hx
  exact ⟨⟨hname, hlps, hM, sh, l, hsh, hx1, hleq, haux⟩,
    kShapeOk_of_member_ctors (find? := find?) (rP := p.rulePrefixAt j) (M := g.2.1) (hnoK j g hg)⟩

/-! ## Section 4 (G5b): `letFree`, `HasLeanBinders`, and `zeroDepthsBindersFuel` on `ClassGen` -/

/-! ### `letFree` preservation -/

theorem letFree_of_gateHasLet_false :
    ∀ (e : Expr .anon), gateHasLet e = false → letFree e = true
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .letE _ _ _ _, h => by simp [gateHasLet] at h
  | .app f a, h => by
    simp only [gateHasLet, Bool.or_eq_false_iff] at h
    simp [letFree, letFree_of_gateHasLet_false f h.1, letFree_of_gateHasLet_false a h.2]
  | .lam t b _, h => by
    simp only [gateHasLet, Bool.or_eq_false_iff] at h
    simp [letFree, letFree_of_gateHasLet_false t h.1, letFree_of_gateHasLet_false b h.2]
  | .forallE t b _, h => by
    simp only [gateHasLet, Bool.or_eq_false_iff] at h
    simp [letFree, letFree_of_gateHasLet_false t h.1, letFree_of_gateHasLet_false b h.2]
  | .proj _ _ e, h => by
    simp only [gateHasLet] at h
    exact letFree_of_gateHasLet_false e h

theorem letFree_mkAppN :
    ∀ (f : Expr .anon) (args : List (Expr .anon)),
      letFree f = true → (∀ a ∈ args, letFree a = true) → letFree (Expr.mkAppN f args) = true
  | f, [], hf, _ => hf
  | f, a :: args, hf, hargs =>
    letFree_mkAppN (.app f a) args (by simp [letFree, hf, hargs a List.mem_cons_self])
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem letFree_abstract1 (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat), letFree e = true → letFree (e.abstract1 id k) = true
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar j _, k, _ => by simp only [Expr.abstract1]; split <;> rfl
  | .app f a, k, h => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [Expr.abstract1, letFree, letFree_abstract1 id f k h.1, letFree_abstract1 id a k h.2]
  | .lam t b _, k, h => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [Expr.abstract1, letFree, letFree_abstract1 id t k h.1, letFree_abstract1 id b (k + 1) h.2]
  | .forallE t b _, k, h => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [Expr.abstract1, letFree, letFree_abstract1 id t k h.1, letFree_abstract1 id b (k + 1) h.2]
  | .letE _ _ _ _, _, h => by simp [letFree] at h
  | .proj _ _ e, k, h => by
    simp only [letFree] at h
    exact letFree_abstract1 id e k h

theorem letFree_instantiate1 :
    ∀ (e v : Expr .anon) (k : Nat),
      letFree e = true → letFree v = true → letFree (e.instantiate1 v k) = true
  | .bvar i, v, k, _, hv => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app f a, v, k, h, hv => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [Expr.instantiate1, letFree,
      letFree_instantiate1 f v k h.1 hv, letFree_instantiate1 a v k h.2 hv]
  | .lam t b _, v, k, h, hv => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [Expr.instantiate1, letFree,
      letFree_instantiate1 t v k h.1 hv, letFree_instantiate1 b v (k + 1) h.2 hv]
  | .forallE t b _, v, k, h, hv => by
    simp only [letFree, Bool.and_eq_true] at h
    simp [Expr.instantiate1, letFree,
      letFree_instantiate1 t v k h.1 hv, letFree_instantiate1 b v (k + 1) h.2 hv]
  | .letE _ _ _ _, _, _, h, _ => by simp [letFree] at h
  | .proj _ _ e, v, k, h, hv => by
    simp only [letFree] at h
    exact letFree_instantiate1 e v k h hv

theorem letFree_closeTelescope :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (body : Expr .anon),
      (∀ b ∈ bs, letFree b.1 = true) →
      letFree body = true →
      letFree (closeTelescope bs d body) = true
  | [], _, body, _, hb => hb
  | (dom, bm) :: bs, d, body, hbs, hb => by
    have h1 := hbs (dom, bm) List.mem_cons_self
    have ih := letFree_closeTelescope bs (d + 1) body (fun b h => hbs b (List.mem_cons_of_mem _ h)) hb
    simp [closeTelescope, letFree, h1, letFree_abstract1 d _ 0 ih]

theorem letFree_closeLams :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (body : Expr .anon),
      (∀ b ∈ bs, letFree b.1 = true) →
      letFree body = true →
      letFree (closeLams bs d body) = true
  | [], _, body, _, hb => hb
  | (dom, bm) :: bs, d, body, hbs, hb => by
    have h1 := hbs (dom, bm) List.mem_cons_self
    have ih := letFree_closeLams bs (d + 1) body (fun b h => hbs b (List.mem_cons_of_mem _ h)) hb
    simp [closeLams, letFree, h1, letFree_abstract1 d _ 0 ih]

theorem letFree_openPisAtFvars :
    ∀ (n d : Nat) {e : Expr .anon} {fvs : List (Expr .anon)} {rest : Expr .anon},
      letFree e = true →
      openPisAtFvars n e d = some (fvs, rest) →
      (∀ x ∈ fvs, letFree x.fvarTypeD = true) ∧ letFree rest = true
  | 0, _, _, _, _, he, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ hx => nomatch hx), he⟩
  | n + 1, d, .forallE t b _, _, _, he, h => by
    simp only [letFree, Bool.and_eq_true] at he
    simp only [openPisAtFvars] at h
    cases hrec : openPisAtFvars n (b.instantiate1 (.fvar d t)) (d + 1) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinst : letFree (b.instantiate1 (.fvar d t)) = true :=
        letFree_instantiate1 b (.fvar d t) 0 he.2 rfl
      obtain ⟨hfvs, hrest⟩ := letFree_openPisAtFvars n (d + 1) hinst hrec
      refine ⟨fun x hx => ?_, hrest⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he.1
      · exact hfvs x hx'
  | _ + 1, _, .bvar _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, h | _ + 1, _, .sort _, _, _, _, h
  | _ + 1, _, .const _ _, _, _, _, h | _ + 1, _, .app _ _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, h | _ + 1, _, .lit _, _, _, _, h | _ + 1, _, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

theorem letFree_instPisWith :
    ∀ (args : List (Expr .anon)) {e ty : Expr .anon},
      (∀ a ∈ args, letFree a = true) →
      letFree e = true →
      instPisWith args e = some ty →
      letFree ty = true
  | [], e, ty, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h
    exact h ▸ he
  | a :: args, .forallE _ b _, ty, hargs, he, h => by
    simp only [letFree, Bool.and_eq_true] at he
    simp only [instPisWith] at h
    exact letFree_instPisWith args (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
      (letFree_instantiate1 b a 0 he.2 (hargs a List.mem_cons_self)) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => by
    simp [instPisWith] at h

theorem letFree_targetPiDomsWith :
    ∀ (xs : List (Expr .anon)) {e : Expr .anon} {ws : List (Expr .anon)},
      (∀ x ∈ xs, letFree x = true) →
      letFree e = true →
      targetPiDomsWith xs e = some ws →
      ∀ w ∈ ws, letFree w = true
  | [], _, ws, _, _, h => by
    simp only [targetPiDomsWith, Option.some.injEq] at h
    subst h; intro _ hx; nomatch hx
  | x :: xs, .forallE dom b _, ws, hxs, he, h => by
    simp only [letFree, Bool.and_eq_true] at he
    simp only [targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨ws', hws', rfl⟩ := h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact he.1
    · exact letFree_targetPiDomsWith xs (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
        (letFree_instantiate1 b x 0 he.2 (hxs x List.mem_cons_self)) hws' w hw'
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => by
    simp [targetPiDomsWith] at h

private theorem letFree_getAppArgs :
    ∀ (e : Expr .anon), letFree e = true → ∀ a ∈ e.getAppArgs, letFree a = true
  | .app f a, h => by
    simp only [letFree, Bool.and_eq_true] at h
    intro x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with h1 | rfl
    · exact letFree_getAppArgs f h.1 x h1
    · exact h.2
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _ | .forallE _ _ _, _
  | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => fun _ hx => nomatch hx

/-- Every recursor type generated by `classGenRecTy g c = some gty` is `letFree = true`
whenever `g.pre`, `g.formerTys`, and `g.cls`'s `ds` are `letFree = true`. -/
theorem letFree_classGenRecTy {g : ClassGen .anon} {c : Nat} {gty : Expr .anon}
    (hty : classGenRecTy g c = some gty)
    (hpre : ∀ b ∈ g.pre, letFree b.1 = true)
    (hform : letFree (g.formerTys.getD c default) = true)
    (hds : ∀ d ∈ (g.cls.getD c default).ds, letFree d = true) :
    letFree gty = true := by
  unfold classGenRecTy at hty
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hty
  obtain ⟨⟨ifs, maj⟩, hmaj, rfl⟩ := hty
  unfold ClassGen.major at hmaj
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hmaj
  obtain ⟨ty, hinst, ⟨ifs', _⟩, hopen, rfl, rfl⟩ := hmaj
  have htyLf : letFree ty = true := letFree_instPisWith _ hds hform hinst
  obtain ⟨hifsLf, _⟩ := letFree_openPisAtFvars _ _ htyLf hopen
  have hifsFv : ∀ x ∈ ifs', letFree x = true := by
    intro x hx
    obtain ⟨j, t, rfl⟩ := openPisAtFvars_fvars_glue _ _ hopen x hx
    rfl
  have hmajLf : letFree (Expr.mkAppN (.const (g.cls.getD c default).ind (g.cls.getD c default).lvls)
      ((g.cls.getD c default).ds ++ ifs')) = true := by
    refine letFree_mkAppN _ _ rfl (fun a ha => ?_)
    rcases List.mem_append.mp ha with h1 | h2
    · exact hds a h1
    · exact hifsFv a h2
  refine letFree_closeTelescope _ 0 _ (fun b hb => ?_) ?_
  · rcases List.mem_append.mp hb with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact hpre b h1a
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1b
        exact hifsLf x hx
    · obtain rfl := List.mem_singleton.mp h2
      exact hmajLf
  · refine letFree_mkAppN _ _ rfl (fun a ha => ?_)
    rcases List.mem_append.mp ha with h1 | h2
    · exact hifsFv a h1
    · obtain rfl := List.mem_singleton.mp h2; rfl

/-- Every rule RHS generated by `classGenRule g recOf rlvls c x = some gen` is `letFree = true`
whenever `g.pre`, `g.params`, `x.tyD`, and `x.tyN` are `letFree = true`. -/
theorem letFree_classGenRule {g : ClassGen .anon} {recOf : Nat → Option (Key .anon)}
    {rlvls : List Level} {c : Nat} {x : ClassCtor .anon} {gen : Expr .anon}
    (hgen : classGenRule g recOf rlvls c x = some gen)
    (hpre : ∀ b ∈ g.pre, letFree b.1 = true)
    (hparams : ∀ p ∈ g.params, letFree p = true)
    (htyD : letFree x.tyD = true)
    (htyN : letFree x.tyN = true) :
    letFree gen = true := by
  unfold classGenRule at hgen
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hgen
  obtain ⟨⟨s, _⟩, _, ⟨fvs, _⟩, hopen, ws, hws, ihs, hihs, rfl⟩ := hgen
  obtain ⟨hfvsTyLf, _⟩ := letFree_openPisAtFvars _ _ htyD hopen
  have hfvsLf : ∀ fv ∈ fvs, letFree fv = true := by
    intro fv hfv
    obtain ⟨j, t, rfl⟩ := openPisAtFvars_fvars_glue _ _ hopen fv hfv
    rfl
  have hwsLf : ∀ w ∈ ws, letFree w = true := letFree_targetPiDomsWith fvs hfvsLf htyN hws
  have hpvarsLf : ∀ a ∈ (List.range g.pre.length).map (fun i =>
      if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)), letFree a = true := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    split
    · cases hgp : g.params[i]? with
      | none => simp [List.getD, hgp]; rfl
      | some p => simp only [List.getD, hgp, Option.getD_some]; exact hparams p (List.mem_of_getElem? hgp)
    · rfl
  have hfilterMapM : ∀ {α β : Type} {f : α → Option (Option β)} {xs : List α} {ys : List β},
      xs.filterMapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some (some y) := by
    intro α β f xs ys h
    have hloop : ∀ (l : List α) (acc res : List β),
        List.filterMapM.loop f l acc = some res →
        ∀ y ∈ res, y ∈ acc ∨ ∃ x ∈ l, f x = some (some y) := by
      intro l
      induction l with
      | nil =>
        intro acc res hl y hy
        unfold List.filterMapM.loop at hl
        simp only [pure, Option.some.injEq] at hl
        subst hl
        exact Or.inl (List.mem_reverse.mp hy)
      | cons a as ih =>
        intro acc res hl y hy
        unfold List.filterMapM.loop at hl
        cases hfa : f a with
        | none => rw [hfa] at hl; cases hl
        | some oa =>
          rw [hfa] at hl
          cases oa with
          | none =>
            rcases ih acc res hl y hy with hacc | ⟨z, hz, hfz⟩
            · exact Or.inl hacc
            · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
          | some b =>
            rcases ih (b :: acc) res hl y hy with hacc | ⟨z, hz, hfz⟩
            · rcases List.mem_cons.mp hacc with rfl | hacc'
              · exact Or.inr ⟨a, List.mem_cons_self, hfa⟩
              · exact Or.inl hacc'
            · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
    intro y hy
    rcases hloop xs [] ys h y hy with hnil | hfound
    · nomatch hnil
    · exact hfound
  have hihsLf : ∀ ih ∈ ihs, letFree ih = true := by
    intro ih hih
    obtain ⟨i, hi, hfi⟩ := hfilterMapM hihs ih hih
    cases hk : x.kinds.getD i .ordinary with
    | ordinary => rw [hk] at hfi; cases hfi
    | recursive t tele =>
      rw [hk] at hfi
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hfi
      obtain ⟨⟨xs, idx⟩, hihP, r, _, rfl⟩ := hfi
      unfold ClassGen.ihParts at hihP
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hihP
      obtain ⟨⟨xs', leaf⟩, hopenIH, rfl, rfl⟩ := hihP
      have hwLf : letFree (ws.getD i default) = true := by
        cases hgw : ws[i]? with
        | none => simp [List.getD, hgw]; rfl
        | some w => simp only [List.getD, hgw, Option.getD_some]; exact hwsLf w (List.mem_of_getElem? hgw)
      obtain ⟨hxsTyLf, hleafLf⟩ := letFree_openPisAtFvars _ _ hwLf hopenIH
      have hxsFvLf : ∀ z ∈ xs', letFree z = true := by
        intro z hz
        obtain ⟨j, ty, rfl⟩ := openPisAtFvars_fvars_glue _ _ hopenIH z hz
        rfl
      refine letFree_closeLams _ _ _ (fun b hb => ?_) ?_
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
        exact hxsTyLf z hz
      · refine letFree_mkAppN _ _ rfl (fun a ha => ?_)
        rcases List.mem_append.mp ha with h1 | h2
        · rcases List.mem_append.mp h1 with h1a | h1b
          · exact hpvarsLf a h1a
          · exact letFree_getAppArgs leaf hleafLf a (List.mem_of_mem_drop h1b)
        · obtain rfl := List.mem_singleton.mp h2
          refine letFree_mkAppN _ _ ?_ hxsFvLf
          cases hgf : fvs[i]? with
          | none => simp [List.getD, hgf]; rfl
          | some fv => simp only [List.getD, hgf, Option.getD_some]; exact hfvsLf fv (List.mem_of_getElem? hgf)
  refine letFree_closeLams _ 0 _ (fun b hb => ?_) ?_
  · rcases List.mem_append.mp hb with h1 | h2
    · exact hpre b h1
    · obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp h2
      exact hfvsTyLf fv hfv
  · refine letFree_mkAppN _ _ rfl (fun a ha => ?_)
    rcases List.mem_append.mp ha with h1 | h2
    · exact hfvsLf a h1
    · exact hihsLf a h2

/-! ### Fuel-independence & exact computation of `zeroDepthsAtFuel` / `HasLeanBinders` -/

private theorem exprSize_pos_glue : ∀ (e : Expr .anon), 0 < exprSize e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => by simp [exprSize]
  | .fvar _ _ | .app _ _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => by
    simp [exprSize]

mutual

theorem zeroDepthsBindersFuel_eq :
    ∀ (f₁ f₂ : Nat) (ps : List LeanPos) (eEnd : LeanEnd) (e : Expr .anon),
      2 * exprSize e + 2 ≤ f₁ →
      2 * exprSize e + 2 ≤ f₂ →
      HasLeanBinders ps eEnd e →
      zeroDepthsAtFuel.zeroDepthsBindersFuel f₁ ps eEnd e =
        zeroDepthsAtFuel.zeroDepthsBindersFuel f₂ ps eEnd e
  | 0, _, _, _, e, h1, _, _ => by have := exprSize_pos_glue e; omega
  | _, 0, _, _, e, _, h2, _ => by have := exprSize_pos_glue e; omega
  | _ + 1, _ + 1, [], .plain, _, _, _, _ => rfl
  | f₁ + 1, f₂ + 1, [], .spine n, e, h1, h2, hsp =>
    zeroDepthsSpineFuel_eq f₁ f₂ n e (by omega) (by omega) hsp
  | f₁ + 1, f₂ + 1, p :: ps, eEnd, .forallE t b _, h1, h2, ⟨hat, hrest⟩ => by
    simp only [exprSize] at h1 h2
    have hpt := exprSize_pos_glue t
    have hpb := exprSize_pos_glue b
    unfold zeroDepthsAtFuel.zeroDepthsBindersFuel
    rw [zeroDepthsAtFuel_eq f₁ f₂ p t (by omega) (by omega) hat,
        zeroDepthsBindersFuel_eq f₁ f₂ ps eEnd b (by omega) (by omega) hrest]
  | f₁ + 1, f₂ + 1, p :: ps, eEnd, .lam t b _, h1, h2, ⟨hat, hrest⟩ => by
    simp only [exprSize] at h1 h2
    have hpt := exprSize_pos_glue t
    have hpb := exprSize_pos_glue b
    unfold zeroDepthsAtFuel.zeroDepthsBindersFuel
    rw [zeroDepthsAtFuel_eq f₁ f₂ p t (by omega) (by omega) hat,
        zeroDepthsBindersFuel_eq f₁ f₂ ps eEnd b (by omega) (by omega) hrest]
  | _ + 1, _ + 1, _ :: _, _, .bvar _, _, _, hhb | _ + 1, _ + 1, _ :: _, _, .fvar _ _, _, _, hhb
  | _ + 1, _ + 1, _ :: _, _, .sort _, _, _, hhb | _ + 1, _ + 1, _ :: _, _, .const _ _, _, _, hhb
  | _ + 1, _ + 1, _ :: _, _, .app _ _, _, _, hhb | _ + 1, _ + 1, _ :: _, _, .letE _ _ _ _, _, _, hhb
  | _ + 1, _ + 1, _ :: _, _, .lit _, _, _, hhb | _ + 1, _ + 1, _ :: _, _, .proj _ _ _, _, _, hhb =>
    nomatch hhb

theorem zeroDepthsAtFuel_eq :
    ∀ (f₁ f₂ : Nat) (p : LeanPos) (t : Expr .anon),
      2 * exprSize t + 3 ≤ f₁ →
      2 * exprSize t + 3 ≤ f₂ →
      HasLeanAt p t →
      zeroDepthsAtFuel f₁ p t = zeroDepthsAtFuel f₂ p t
  | 0, _, _, t, h1, _, _ => by have := exprSize_pos_glue t; omega
  | _, 0, _, t, _, h2, _ => by have := exprSize_pos_glue t; omega
  | _ + 1, _ + 1, .lean, _, _, _, _ => rfl
  | _ + 1, _ + 1, .plain, _, _, _, _ => rfl
  | f₁ + 1, f₂ + 1, .motive, t, h1, h2, hat => by
    unfold zeroDepthsAtFuel
    have hhb : HasLeanBinders (motivePos t) .plain t := by
      -- `motivePos t = replicate (leadingPis t - 1) .lean ++ [.plain]`
      have go : ∀ (ps₁ ps₂ : List LeanPos) (e : Expr .anon),
          (∀ p ∈ ps₁, p = .lean ∨ p = .plain ∨ p = .ih) →
          (∀ p ∈ ps₂, p = .lean ∨ p = .plain ∨ p = .ih) →
          ps₁.length + ps₂.length ≤ leadingPis e →
          HasLeanBinders (ps₁ ++ ps₂) .plain e := by
        intro ps₁
        induction ps₁ with
        | nil =>
          intro ps₂
          induction ps₂ with
          | nil => intro _ _ _ _; trivial
          | cons q qs ih =>
            intro e _ hq hle
            cases e with
            | forallE t' b' _ =>
              have hqt : HasLeanAt q t' := by
                rcases hq q List.mem_cons_self with rfl | rfl | rfl <;> trivial
              exact ⟨hqt, ih b' (fun _ hx => nomatch hx) (fun r hr => hq r (List.mem_cons_of_mem _ hr))
                (by simp [leadingPis] at hle ⊢; omega)⟩
            | _ => simp [leadingPis] at hle
        | cons q qs ih =>
          intro ps₂ e hq₁ hq₂ hle
          cases e with
          | forallE t' b' _ =>
            have hqt : HasLeanAt q t' := by
              rcases hq₁ q List.mem_cons_self with rfl | rfl | rfl <;> trivial
            exact ⟨hqt, ih ps₂ b' (fun r hr => hq₁ r (List.mem_cons_of_mem _ hr)) hq₂
              (by simp [leadingPis] at hle ⊢; omega)⟩
          | _ => simp [leadingPis] at hle
      unfold motivePos
      simp only [HasLeanAt] at hat
      exact go _ _ t (fun p hp => Or.inl (List.eq_of_mem_replicate hp))
        (fun p hp => Or.inr (Or.inl (List.mem_singleton.mp hp))) (by simp; omega)
    rw [zeroDepthsBindersFuel_eq f₁ f₂ (motivePos t) .plain t (by omega) (by omega) hhb]
  | f₁ + 1, f₂ + 1, .minor n, t, h1, h2, hat => by
    unfold zeroDepthsAtFuel
    have hhb : HasLeanBinders (minorPos n t) .plain t := by
      have go : ∀ (ps₁ ps₂ : List LeanPos) (e : Expr .anon),
          (∀ p ∈ ps₁, p = .lean ∨ p = .plain ∨ p = .ih) →
          (∀ p ∈ ps₂, p = .lean ∨ p = .plain ∨ p = .ih) →
          ps₁.length + ps₂.length ≤ leadingPis e →
          HasLeanBinders (ps₁ ++ ps₂) .plain e := by
        intro ps₁
        induction ps₁ with
        | nil =>
          intro ps₂
          induction ps₂ with
          | nil => intro _ _ _ _; trivial
          | cons q qs ih =>
            intro e _ hq hle
            cases e with
            | forallE t' b' _ =>
              have hqt : HasLeanAt q t' := by
                rcases hq q List.mem_cons_self with rfl | rfl | rfl <;> trivial
              exact ⟨hqt, ih b' (fun _ hx => nomatch hx) (fun r hr => hq r (List.mem_cons_of_mem _ hr))
                (by simp [leadingPis] at hle ⊢; omega)⟩
            | _ => simp [leadingPis] at hle
        | cons q qs ih =>
          intro ps₂ e hq₁ hq₂ hle
          cases e with
          | forallE t' b' _ =>
            have hqt : HasLeanAt q t' := by
              rcases hq₁ q List.mem_cons_self with rfl | rfl | rfl <;> trivial
            exact ⟨hqt, ih ps₂ b' (fun r hr => hq₁ r (List.mem_cons_of_mem _ hr)) hq₂
              (by simp [leadingPis] at hle ⊢; omega)⟩
          | _ => simp [leadingPis] at hle
      unfold minorPos
      simp only [HasLeanAt] at hat
      exact go _ _ t (fun p hp => Or.inl (List.eq_of_mem_replicate hp))
        (fun p hp => Or.inr (Or.inr (List.eq_of_mem_replicate hp))) (by simp; omega)
    rw [zeroDepthsBindersFuel_eq f₁ f₂ (minorPos n t) .plain t (by omega) (by omega) hhb]
  | f₁ + 1, f₂ + 1, .ih, t, h1, h2, _ => by
    unfold zeroDepthsAtFuel
    have hhb : HasLeanBinders (ihPos t) .plain t := by
      have go : ∀ (n : Nat) (e : Expr .anon), n ≤ leadingPis e →
          HasLeanBinders (List.replicate n .lean) .plain e := by
        intro n
        induction n with
        | zero => intro _ _; trivial
        | succ n ih =>
          intro e hle
          cases e with
          | forallE _ b' _ => exact ⟨trivial, ih b' (by simp [leadingPis] at hle; omega)⟩
          | _ => simp [leadingPis] at hle
      exact go (leadingPis t) t (Nat.le_refl _)
    rw [zeroDepthsBindersFuel_eq f₁ f₂ (ihPos t) .plain t (by omega) (by omega) hhb]

theorem zeroDepthsSpineFuel_eq :
    ∀ (f₁ f₂ n : Nat) (e : Expr .anon),
      2 * exprSize e + 1 ≤ f₁ →
      2 * exprSize e + 1 ≤ f₂ →
      HasLeanSpine n e →
      zeroDepthsAtFuel.zeroDepthsSpineFuel f₁ n e =
        zeroDepthsAtFuel.zeroDepthsSpineFuel f₂ n e
  | 0, _, _, e, h1, _, _ => by have := exprSize_pos_glue e; omega
  | _, 0, _, e, _, h2, _ => by have := exprSize_pos_glue e; omega
  | _ + 1, _ + 1, 0, _, _, _, _ => rfl
  | f₁ + 1, f₂ + 1, n + 1, .app f a, h1, h2, hsp => by
    simp only [exprSize] at h1 h2
    have hpf := exprSize_pos_glue f
    have hpa := exprSize_pos_glue a
    have hhbA : HasLeanBinders (List.replicate (leadingLams a) .lean) .plain a := by
      have go : ∀ (m : Nat) (e : Expr .anon), m ≤ leadingLams e →
          HasLeanBinders (List.replicate m .lean) .plain e := by
        intro m
        induction m with
        | zero => intro _ _; trivial
        | succ m ih =>
          intro e hle
          cases e with
          | lam _ b' _ => exact ⟨trivial, ih b' (by simp [leadingLams] at hle; omega)⟩
          | _ => simp [leadingLams] at hle
      exact go (leadingLams a) a (Nat.le_refl _)
    unfold zeroDepthsAtFuel.zeroDepthsSpineFuel
    rw [zeroDepthsSpineFuel_eq f₁ f₂ n f (by omega) (by omega) hsp,
        zeroDepthsBindersFuel_eq f₁ f₂ (List.replicate (leadingLams a) .lean) .plain a
          (by omega) (by omega) hhbA]
  | _ + 1, _ + 1, _ + 1, .bvar _, _, _, hsp | _ + 1, _ + 1, _ + 1, .fvar _ _, _, _, hsp
  | _ + 1, _ + 1, _ + 1, .sort _, _, _, hsp | _ + 1, _ + 1, _ + 1, .const _ _, _, _, hsp
  | _ + 1, _ + 1, _ + 1, .lam _ _ _, _, _, hsp | _ + 1, _ + 1, _ + 1, .forallE _ _ _, _, _, hsp
  | _ + 1, _ + 1, _ + 1, .letE _ _ _ _, _, _, hsp | _ + 1, _ + 1, _ + 1, .lit _, _, _, hsp
  | _ + 1, _ + 1, _ + 1, .proj _ _ _, _, _, hsp => nomatch hsp

end

/-- **Prefix depth agreement (`cr.take rP = ct.take rP`)**: whenever `gen` strips `ps.length`
leading lambdas with the exact same domains `pbs` as `gty` strips `ps.length` leading Pis
(as guaranteed by `classGenRule_prefix_eq_recTy`!), their `zeroDepthsBindersFuel` prefixes
of length `ps.length` are literally identical! -/
theorem zeroDepths_take_prefix_of_strip_eq :
    ∀ (ps : List LeanPos) (ps₁ ps₂ : List LeanPos) (e₁ e₂ : LeanEnd)
      (f₁ f₂ : Nat) (gen gty : Expr .anon)
      (pbs : List (Expr .anon × BinderMeta)) (rbody pbody : Expr .anon),
      2 * exprSize gen + 2 ≤ f₁ →
      2 * exprSize gty + 2 ≤ f₂ →
      gen.stripLams ps.length = some (pbs, rbody) →
      gty.stripPis ps.length = some (pbs, pbody) →
      HasLeanBinders (ps ++ ps₁) e₁ gen →
      HasLeanBinders (ps ++ ps₂) e₂ gty →
      (zeroDepthsAtFuel.zeroDepthsBindersFuel f₁ (ps ++ ps₁) e₁ gen).take ps.length =
        (zeroDepthsAtFuel.zeroDepthsBindersFuel f₂ (ps ++ ps₂) e₂ gty).take ps.length
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | p :: ps, ps₁, ps₂, e₁, e₂, 0, _, gen, _, _, _, _, h1, _, _, _, _, _ => by
    have := exprSize_pos_glue gen; omega
  | p :: ps, ps₁, ps₂, e₁, e₂, _, 0, _, gty, _, _, _, _, h2, _, _, _, _ => by
    have := exprSize_pos_glue gty; omega
  | p :: ps, ps₁, ps₂, e₁, e₂, f₁ + 1, f₂ + 1, .lam t₁ b₁ _, .forallE t₂ b₂ _,
      pbs, rbody, pbody, h1, h2, hstL, hstP, ⟨hat₁, hrest₁⟩, ⟨_, hrest₂⟩ => by
    simp only [List.length_cons, Expr.stripLams, Expr.stripPis, Option.map_eq_some_iff] at hstL hstP
    obtain ⟨⟨pbs₁, rbody'⟩, hstL', heqL⟩ := hstL
    obtain ⟨⟨pbs₂, pbody'⟩, hstP', heqP⟩ := hstP
    simp only [Prod.mk.injEq] at heqL heqP
    obtain ⟨rfl, rfl⟩ := heqL
    obtain ⟨hpbsEq, rfl⟩ := heqP
    simp only [List.cons.injEq, Prod.mk.injEq] at hpbsEq
    obtain ⟨⟨htEq, _⟩, hpbsTail⟩ := hpbsEq
    subst htEq; subst hpbsTail
    simp only [exprSize] at h1 h2
    have hpt := exprSize_pos_glue t₂
    have hpb₁ := exprSize_pos_glue b₁
    have hpb₂ := exprSize_pos_glue b₂
    simp only [List.cons_append, List.length_cons, zeroDepthsAtFuel.zeroDepthsBindersFuel,
      List.take_succ_cons]
    congr 1
    · exact zeroDepthsAtFuel_eq f₁ f₂ p t₂ (by omega) (by omega) hat₁
    · exact zeroDepths_take_prefix_of_strip_eq ps ps₁ ps₂ e₁ e₂ f₁ f₂ b₁ b₂ pbs₂ rbody' pbody'
        (by omega) (by omega) hstL' hstP' hrest₁ hrest₂
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .bvar _, _, _, _, _, _, _, hstL, _, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .fvar _ _, _, _, _, _, _, _, hstL, _, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .sort _, _, _, _, _, _, _, hstL, _, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .const _ _, _, _, _, _, _, _, hstL, _, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .app _ _, _, _, _, _, _, _, hstL, _, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .forallE _ _ _, _, _, _, _, _, _, hstL, _, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .letE _ _ _ _, _, _, _, _, _, _, hstL, _, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lit _, _, _, _, _, _, _, hstL, _, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .proj _ _ _, _, _, _, _, _, _, hstL, _, _, _ => by
    simp [Expr.stripLams] at hstL
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lam _ _ _, .bvar _, _, _, _, _, _, _, hstP, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lam _ _ _, .fvar _ _, _, _, _, _, _, _, hstP, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lam _ _ _, .sort _, _, _, _, _, _, _, hstP, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lam _ _ _, .const _ _, _, _, _, _, _, _, hstP, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lam _ _ _, .app _ _, _, _, _, _, _, _, hstP, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lam _ _ _, .lam _ _ _, _, _, _, _, _, _, hstP, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lam _ _ _, .letE _ _ _ _, _, _, _, _, _, _, hstP, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lam _ _ _, .lit _, _, _, _, _, _, _, hstP, _, _
  | _ :: _, _, _, _, _, _ + 1, _ + 1, .lam _ _ _, .proj _ _ _, _, _, _, _, _, _, hstP, _, _ => by
    simp [Expr.stripPis] at hstP

/-- Exact `zeroDepthsBindersFuel` for `List.replicate n .lean` on a Pi or Lam telescope. -/
theorem zeroDepthsBindersFuel_replicate_lean_pis :
    ∀ (n f : Nat) (e : Expr .anon),
      2 * exprSize e + 2 ≤ f →
      n ≤ leadingPis e →
      zeroDepthsAtFuel.zeroDepthsBindersFuel f (List.replicate n .lean) .plain e =
        List.replicate n [0]
  | 0, 0, e, hf, _ => by have := exprSize_pos_glue e; omega
  | 0, _ + 1, _, _, _ => rfl
  | n + 1, 0, e, hf, _ => by have := exprSize_pos_glue e; omega
  | n + 1, f + 1, .forallE t b _, hf, hle => by
    simp only [exprSize] at hf
    have hpt := exprSize_pos_glue t
    have hpb := exprSize_pos_glue b
    have hf1 : 1 ≤ f := by omega
    cases f with
    | zero => omega
    | succ f' =>
      simp only [List.replicate_succ, zeroDepthsAtFuel.zeroDepthsBindersFuel, zeroDepthsAtFuel]
      congr 1
      exact zeroDepthsBindersFuel_replicate_lean_pis n (f' + 1) b (by omega)
        (by simp [leadingPis] at hle; omega)
  | _ + 1, _ + 1, .bvar _, _, hle | _ + 1, _ + 1, .fvar _ _, _, hle | _ + 1, _ + 1, .sort _, _, hle
  | _ + 1, _ + 1, .const _ _, _, hle | _ + 1, _ + 1, .app _ _, _, hle | _ + 1, _ + 1, .lam _ _ _, _, hle
  | _ + 1, _ + 1, .letE _ _ _ _, _, hle | _ + 1, _ + 1, .lit _, _, hle | _ + 1, _ + 1, .proj _ _ _, _, hle => by
    simp [leadingPis] at hle

theorem zeroDepthsBindersFuel_replicate_lean_lams :
    ∀ (n f : Nat) (e : Expr .anon),
      2 * exprSize e + 2 ≤ f →
      n ≤ leadingLams e →
      zeroDepthsAtFuel.zeroDepthsBindersFuel f (List.replicate n .lean) .plain e =
        List.replicate n [0]
  | 0, 0, e, hf, _ => by have := exprSize_pos_glue e; omega
  | 0, _ + 1, _, _, _ => rfl
  | n + 1, 0, e, hf, _ => by have := exprSize_pos_glue e; omega
  | n + 1, f + 1, .lam t b _, hf, hle => by
    simp only [exprSize] at hf
    have hpt := exprSize_pos_glue t
    have hpb := exprSize_pos_glue b
    cases f with
    | zero => omega
    | succ f' =>
      simp only [List.replicate_succ, zeroDepthsAtFuel.zeroDepthsBindersFuel, zeroDepthsAtFuel]
      congr 1
      exact zeroDepthsBindersFuel_replicate_lean_lams n (f' + 1) b (by omega)
        (by simp [leadingLams] at hle; omega)
  | _ + 1, _ + 1, .bvar _, _, hle | _ + 1, _ + 1, .fvar _ _, _, hle | _ + 1, _ + 1, .sort _, _, hle
  | _ + 1, _ + 1, .const _ _, _, hle | _ + 1, _ + 1, .app _ _, _, hle | _ + 1, _ + 1, .forallE _ _ _, _, hle
  | _ + 1, _ + 1, .letE _ _ _ _, _, hle | _ + 1, _ + 1, .lit _, _, hle | _ + 1, _ + 1, .proj _ _ _, _, hle => by
    simp [leadingLams] at hle

private theorem mkAppN_snoc_glue :
    ∀ (xs : List (Expr .anon)) (h a : Expr .anon),
      Expr.mkAppN h (xs ++ [a]) = .app (Expr.mkAppN h xs) a
  | [], _, _ => rfl
  | z :: zs, h, a => mkAppN_snoc_glue zs (.app h z) a

/-- Exact `zeroDepthsSpineFuel` on `Expr.mkAppN h ihs`: produces `ihs.map (fun a => List.replicate (leadingLams a) 0)`. -/
theorem zeroDepthsSpineFuel_mkAppN :
    ∀ (ihs : List (Expr .anon)) (f : Nat) (h : Expr .anon),
      2 * exprSize (Expr.mkAppN h ihs) + 1 ≤ f →
      zeroDepthsAtFuel.zeroDepthsSpineFuel f ihs.length (Expr.mkAppN h ihs) =
        ihs.map (fun a => List.replicate (leadingLams a) 0) := by
  intro ihs
  induction ihs using List.reverseRecOn with
  | nil =>
    intro f h hf
    cases f with
    | zero => simp [Expr.mkAppN] at hf
    | succ f' => rfl
  | append_singleton xs a ih =>
    intro f h hf
    rw [mkAppN_snoc_glue] at hf ⊢
    simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton]
    cases f with
    | zero => have := exprSize_pos_glue (.app (Expr.mkAppN h xs) a); omega
    | succ f' =>
      simp only [exprSize] at hf
      have hp1 := exprSize_pos_glue (Expr.mkAppN h xs)
      have hp2 := exprSize_pos_glue a
      unfold zeroDepthsAtFuel.zeroDepthsSpineFuel
      rw [ih f' h (by omega),
          zeroDepthsBindersFuel_replicate_lean_lams (leadingLams a) f' a (by omega) (Nat.le_refl _)]
      have hflat : (List.replicate (leadingLams a) [0]).flatten = List.replicate (leadingLams a) 0 := by
        induction leadingLams a with
        | zero => rfl
        | succ m ihm => simp [List.replicate_succ, ihm]
      rw [hflat]

/-- `HasLeanSpine ihs.length (Expr.mkAppN h ihs)` holds unconditionally. -/
theorem hasLeanSpine_mkAppN :
    ∀ (ihs : List (Expr .anon)) (h : Expr .anon),
      HasLeanSpine ihs.length (Expr.mkAppN h ihs) := by
  intro ihs
  induction ihs using List.reverseRecOn with
  | nil => intro _; trivial
  | append_singleton xs a ih =>
    intro h
    rw [mkAppN_snoc_glue, List.length_append, List.length_singleton]
    exact ih h

/-- `abstract1` preserves `leadingPis` and `leadingLams`. -/
theorem leadingPis_abstract1 (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat), leadingPis (e.abstract1 id k) = leadingPis e
  | .forallE _ b _, k => by simp [Expr.abstract1, leadingPis, leadingPis_abstract1 id b (k + 1)]
  | .fvar _ _, _ => by simp only [Expr.abstract1]; split <;> rfl
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .app _ _, _
  | .lam _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

theorem leadingLams_abstract1 (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat), leadingLams (e.abstract1 id k) = leadingLams e
  | .lam _ b _, k => by simp [Expr.abstract1, leadingLams, leadingLams_abstract1 id b (k + 1)]
  | .fvar _ _, _ => by simp only [Expr.abstract1]; split <;> rfl
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .app _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

theorem leadingPis_closeTelescope :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (body : Expr .anon),
      leadingPis (closeTelescope bs d body) = bs.length + leadingPis body
  | [], _, _ => by simp [closeTelescope]
  | (_, _) :: bs, d, body => by
    simp only [closeTelescope, leadingPis, leadingPis_abstract1, List.length_cons]
    rw [leadingPis_closeTelescope bs (d + 1) body]; omega

theorem leadingLams_closeLams :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (body : Expr .anon),
      leadingLams (closeLams bs d body) = bs.length + leadingLams body
  | [], _, _ => by simp [closeLams]
  | (_, _) :: bs, d, body => by
    simp only [closeLams, leadingLams, leadingLams_abstract1, List.length_cons]
    rw [leadingLams_closeLams bs (d + 1) body]; omega

/-- `abstract1` never increases `exprSize`. -/
theorem exprSize_abstract1_le (id : Nat) :
    ∀ (e : Expr .anon) (k : Nat), exprSize (e.abstract1 id k) ≤ exprSize e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => Nat.le_refl _
  | .fvar j t, k => by
    simp only [Expr.abstract1]
    split
    · simp only [exprSize]; omega
    · exact Nat.le_refl _
  | .app f a, k => by
    simp only [Expr.abstract1, exprSize]
    have h1 := exprSize_abstract1_le id f k
    have h2 := exprSize_abstract1_le id a k
    omega
  | .lam t b _, k => by
    simp only [Expr.abstract1, exprSize]
    have h1 := exprSize_abstract1_le id t k
    have h2 := exprSize_abstract1_le id b (k + 1)
    omega
  | .forallE t b _, k => by
    simp only [Expr.abstract1, exprSize]
    have h1 := exprSize_abstract1_le id t k
    have h2 := exprSize_abstract1_le id b (k + 1)
    omega
  | .letE t v b _, k => by
    simp only [Expr.abstract1, exprSize]
    have h1 := exprSize_abstract1_le id t k
    have h2 := exprSize_abstract1_le id v k
    have h3 := exprSize_abstract1_le id b (k + 1)
    omega
  | .proj _ _ e, k => by
    simp only [Expr.abstract1, exprSize]
    have h1 := exprSize_abstract1_le id e k
    omega

/-! `abstract1` preserves `zeroDepthsBindersFuel`, `zeroDepthsAtFuel`, and `zeroDepthsSpineFuel`. -/

mutual

theorem zeroDepthsBindersFuel_abstract1 (id : Nat) :
    ∀ (f k : Nat) (ps : List LeanPos) (eEnd : LeanEnd) (e : Expr .anon),
      zeroDepthsAtFuel.zeroDepthsBindersFuel f ps eEnd (e.abstract1 id k) =
        zeroDepthsAtFuel.zeroDepthsBindersFuel f ps eEnd e
  | 0, _, _, _, _ => rfl
  | _ + 1, _, [], .plain, _ => rfl
  | f + 1, k, [], .spine n, e => zeroDepthsSpineFuel_abstract1 id f k n e
  | f + 1, k, p :: ps, eEnd, .forallE t b _ => by
    simp only [Expr.abstract1, zeroDepthsAtFuel.zeroDepthsBindersFuel]
    rw [zeroDepthsAtFuel_abstract1 id f k p t,
        zeroDepthsBindersFuel_abstract1 id f (k + 1) ps eEnd b]
  | f + 1, k, p :: ps, eEnd, .lam t b _ => by
    simp only [Expr.abstract1, zeroDepthsAtFuel.zeroDepthsBindersFuel]
    rw [zeroDepthsAtFuel_abstract1 id f k p t,
        zeroDepthsBindersFuel_abstract1 id f (k + 1) ps eEnd b]
  | _ + 1, _, _ :: _, _, .fvar _ _ => by simp only [Expr.abstract1]; split <;> rfl
  | _ + 1, _, _ :: _, _, .bvar _ | _ + 1, _, _ :: _, _, .sort _
  | _ + 1, _, _ :: _, _, .const _ _ | _ + 1, _, _ :: _, _, .app _ _
  | _ + 1, _, _ :: _, _, .letE _ _ _ _ | _ + 1, _, _ :: _, _, .lit _
  | _ + 1, _, _ :: _, _, .proj _ _ _ => rfl

theorem zeroDepthsAtFuel_abstract1 (id : Nat) :
    ∀ (f k : Nat) (p : LeanPos) (t : Expr .anon),
      zeroDepthsAtFuel f p (t.abstract1 id k) = zeroDepthsAtFuel f p t
  | 0, _, _, _ => rfl
  | _ + 1, _, .lean, _ => rfl
  | _ + 1, _, .plain, _ => rfl
  | f + 1, k, .motive, t => by
    unfold zeroDepthsAtFuel motivePos
    rw [leadingPis_abstract1, zeroDepthsBindersFuel_abstract1 id f k]
  | f + 1, k, .minor n, t => by
    unfold zeroDepthsAtFuel minorPos
    rw [leadingPis_abstract1, zeroDepthsBindersFuel_abstract1 id f k]
  | f + 1, k, .ih, t => by
    unfold zeroDepthsAtFuel ihPos
    rw [leadingPis_abstract1, zeroDepthsBindersFuel_abstract1 id f k]

theorem zeroDepthsSpineFuel_abstract1 (id : Nat) :
    ∀ (f k n : Nat) (e : Expr .anon),
      zeroDepthsAtFuel.zeroDepthsSpineFuel f n (e.abstract1 id k) =
        zeroDepthsAtFuel.zeroDepthsSpineFuel f n e
  | 0, _, _, _ => rfl
  | _ + 1, _, 0, _ => rfl
  | f + 1, k, n + 1, .app g a => by
    simp only [Expr.abstract1, zeroDepthsAtFuel.zeroDepthsSpineFuel]
    rw [zeroDepthsSpineFuel_abstract1 id f k n g,
        leadingLams_abstract1, zeroDepthsBindersFuel_abstract1 id f k]
  | _ + 1, _, _ + 1, .fvar _ _ => by simp only [Expr.abstract1]; split <;> rfl
  | _ + 1, _, _ + 1, .bvar _ | _ + 1, _, _ + 1, .sort _
  | _ + 1, _, _ + 1, .const _ _ | _ + 1, _, _ + 1, .lam _ _ _
  | _ + 1, _, _ + 1, .forallE _ _ _ | _ + 1, _, _ + 1, .letE _ _ _ _
  | _ + 1, _, _ + 1, .lit _ | _ + 1, _, _ + 1, .proj _ _ _ => rfl

end

/-- Exact `zeroDepthsAtFuel` for `.minor nIh` on a minor premise `closeTelescope (fvs ++ ihs) d concl`
where `concl` is not a Pi and `ihs.length = nIh`: produces `List.replicate fvs.length 0 ++ (ihs.map (fun b => List.replicate (leadingPis b.1) 0)).flatten`. -/
theorem zeroDepthsAtFuel_minor_closeTelescope
    {fvs ihs : List (Expr .anon × BinderMeta)} {d f : Nat} {concl : Expr .anon}
    (hconcl : leadingPis concl = 0)
    (hf : 2 * exprSize (closeTelescope (fvs ++ ihs) d concl) + 3 ≤ f) :
    zeroDepthsAtFuel f (.minor ihs.length) (closeTelescope (fvs ++ ihs) d concl) =
      List.replicate fvs.length 0 ++ (ihs.map fun b => List.replicate (leadingPis b.1) 0).flatten := by
  cases f with
  | zero => have := exprSize_pos_glue (closeTelescope (fvs ++ ihs) d concl); omega
  | succ f' =>
    unfold zeroDepthsAtFuel minorPos
    rw [leadingPis_closeTelescope, hconcl, Nat.add_zero, List.length_append, Nat.add_sub_cancel]
    have hgo : ∀ (xs ys : List (Expr .anon × BinderMeta)) (d₀ f₀ : Nat),
        2 * exprSize (closeTelescope (xs ++ ys) d₀ concl) + 2 ≤ f₀ →
        (zeroDepthsAtFuel.zeroDepthsBindersFuel f₀
          (List.replicate xs.length .lean ++ List.replicate ys.length .ih) .plain
          (closeTelescope (xs ++ ys) d₀ concl)).flatten =
        List.replicate xs.length 0 ++ (ys.map fun b => List.replicate (leadingPis b.1) 0).flatten := by
      intro xs
      induction xs with
      | nil =>
        intro ys
        induction ys with
        | nil =>
          intro d₀ f₀ hf₀
          cases f₀ with
          | zero => simp [closeTelescope] at hf₀
          | succ _ => rfl
        | cons y ys ihy =>
          intro d₀ f₀ hf₀
          cases f₀ with
          | zero => simp at hf₀
          | succ f₁ =>
            simp only [List.nil_append, List.length_nil, List.replicate_zero, List.length_cons,
              List.replicate_succ, closeTelescope, zeroDepthsAtFuel.zeroDepthsBindersFuel,
              List.flatten_cons, List.map_cons]
            simp only [List.nil_append, closeTelescope, exprSize] at hf₀
            have hpy := exprSize_pos_glue y.1
            have hpr := exprSize_pos_glue ((closeTelescope ys (d₀ + 1) concl).abstract1 d₀ 0)
            cases f₁ with
            | zero => omega
            | succ f₂ =>
              have hihAt : zeroDepthsAtFuel (f₂ + 1) .ih y.1 = List.replicate (leadingPis y.1) 0 := by
                unfold zeroDepthsAtFuel ihPos
                rw [zeroDepthsBindersFuel_replicate_lean_pis (leadingPis y.1) f₂ y.1 (by omega) (Nat.le_refl _)]
                induction leadingPis y.1 with
                | zero => rfl
                | succ m ihm => simp [List.replicate_succ, ihm]
              rw [hihAt, zeroDepthsBindersFuel_abstract1]
              have hsz : exprSize (closeTelescope ys (d₀ + 1) concl) ≥
                  exprSize ((closeTelescope ys (d₀ + 1) concl).abstract1 d₀ 0) :=
                exprSize_abstract1_le d₀ _ 0
              -- Use fuel-independence to raise fuel to `2 * exprSize (closeTelescope ys (d₀ + 1) concl) + 2`!
              have hhbRest : HasLeanBinders (List.replicate ys.length .ih) .plain (closeTelescope ys (d₀ + 1) concl) := by
                have go : ∀ (n : Nat) (e : Expr .anon), n ≤ leadingPis e →
                    HasLeanBinders (List.replicate n .ih) .plain e := by
                  intro n
                  induction n with
                  | zero => intro _ _; trivial
                  | succ n ihn =>
                    intro e hle
                    cases e with
                    | forallE _ b' _ => exact ⟨trivial, ihn b' (by simp [leadingPis] at hle; omega)⟩
                    | _ => simp [leadingPis] at hle
                exact go ys.length _ (by rw [leadingPis_closeTelescope]; omega)
              -- Note: `f₂ + 1` might be smaller than `2 * exprSize (closeTelescope ys (d₀ + 1) concl) + 2`
              -- ONLY if `abstract1` shrank `exprSize`! Wait: `zeroDepthsBindersFuel_abstract1` works at ANY `f`!
              -- So we can first compute `zeroDepthsBindersFuel` at `f_big`, OR better:
              -- `zeroDepthsAtFuel_minor_closeTelescope` can use `f_big` via `zeroDepthsBindersFuel_eq`
              -- on `abstract1`!
              have hhbAbs : HasLeanBinders (List.replicate ys.length .ih) .plain
                  ((closeTelescope ys (d₀ + 1) concl).abstract1 d₀ 0) := by
                have go : ∀ (n : Nat) (e : Expr .anon), n ≤ leadingPis e →
                    HasLeanBinders (List.replicate n .ih) .plain e := by
                  intro n
                  induction n with
                  | zero => intro _ _; trivial
                  | succ n ihn =>
                    intro e hle
                    cases e with
                    | forallE _ b' _ => exact ⟨trivial, ihn b' (by simp [leadingPis] at hle; omega)⟩
                    | _ => simp [leadingPis] at hle
                exact go ys.length _ (by rw [leadingPis_abstract1, leadingPis_closeTelescope]; omega)
              let fBig := max (f₂ + 1) (2 * exprSize (closeTelescope ys (d₀ + 1) concl) + 2)
              rw [← zeroDepthsBindersFuel_abstract1 d₀ (f₂ + 1) 0,
                  zeroDepthsBindersFuel_eq (f₂ + 1) fBig _ _ _ (by omega) (by omega) hhbAbs,
                  zeroDepthsBindersFuel_abstract1 d₀ fBig 0]
              have hrec := ihy (d₀ + 1) fBig (by simp only [List.nil_append]; omega)
              simpa using congrArg (List.replicate (leadingPis y.1) 0 ++ ·) hrec
      | cons x xs ihx =>
        intro ys d₀ f₀ hf₀
        cases f₀ with
        | zero => have := exprSize_pos_glue (closeTelescope ((x :: xs) ++ ys) d₀ concl); omega
        | succ f₁ =>
          simp only [List.cons_append, List.length_cons, List.replicate_succ, closeTelescope,
            zeroDepthsAtFuel.zeroDepthsBindersFuel, List.flatten_cons]
          simp only [List.cons_append, closeTelescope, exprSize] at hf₀
          have hpx := exprSize_pos_glue x.1
          have hpr := exprSize_pos_glue ((closeTelescope (xs ++ ys) (d₀ + 1) concl).abstract1 d₀ 0)
          cases f₁ with
          | zero => omega
          | succ f₂ =>
            have hhbAbs : HasLeanBinders (List.replicate xs.length .lean ++ List.replicate ys.length .ih) .plain
                ((closeTelescope (xs ++ ys) (d₀ + 1) concl).abstract1 d₀ 0) := by
              have go : ∀ (ps₁ ps₂ : List LeanPos) (e : Expr .anon),
                  (∀ p ∈ ps₁, p = .lean ∨ p = .ih) → (∀ p ∈ ps₂, p = .lean ∨ p = .ih) →
                  ps₁.length + ps₂.length ≤ leadingPis e → HasLeanBinders (ps₁ ++ ps₂) .plain e := by
                intro ps₁
                induction ps₁ with
                | nil =>
                  intro ps₂
                  induction ps₂ with
                  | nil => intro _ _ _ _; trivial
                  | cons q qs ih =>
                    intro e _ hq hle
                    cases e with
                    | forallE t' b' _ =>
                      have : HasLeanAt q t' := by rcases hq q List.mem_cons_self with rfl | rfl <;> trivial
                      exact ⟨this, ih b' (fun _ hx => nomatch hx) (fun r hr => hq r (List.mem_cons_of_mem _ hr))
                        (by simp [leadingPis] at hle ⊢; omega)⟩
                    | _ => simp [leadingPis] at hle
                | cons q qs ih =>
                  intro ps₂ e hq₁ hq₂ hle
                  cases e with
                  | forallE t' b' _ =>
                    have : HasLeanAt q t' := by rcases hq₁ q List.mem_cons_self with rfl | rfl <;> trivial
                    exact ⟨this, ih ps₂ b' (fun r hr => hq₁ r (List.mem_cons_of_mem _ hr)) hq₂
                      (by simp [leadingPis] at hle ⊢; omega)⟩
                  | _ => simp [leadingPis] at hle
              exact go _ _ _ (fun p hp => Or.inl (List.eq_of_mem_replicate hp))
                (fun p hp => Or.inr (List.eq_of_mem_replicate hp))
                (by rw [leadingPis_abstract1, leadingPis_closeTelescope, List.length_append]; simp)
            let fBig := max (f₂ + 1) (2 * exprSize (closeTelescope (xs ++ ys) (d₀ + 1) concl) + 2)
            rw [zeroDepthsBindersFuel_eq (f₂ + 1) fBig _ _ _ (by omega) (by omega) hhbAbs,
                zeroDepthsBindersFuel_abstract1 d₀ fBig 0]
            have hrec := ihx ys (d₀ + 1) fBig (by omega)
            simp only [zeroDepthsAtFuel, List.singleton_append]
            exact congrArg (0 :: ·) hrec
    exact hgo fvs ihs d f' (by omega)

/-- Exact `(cr.drop rP).flatten` for a rule `closeLams (pre ++ fvs) 0 (Expr.mkAppN h ihs)`:
produces `List.replicate fvs.length 0 ++ (ihs.map (fun a => List.replicate (leadingLams a) 0)).flatten`! -/
theorem zeroDepthsBindersFuel_drop_closeLams_mkAppN
    {pre fvs : List (Expr .anon × BinderMeta)} {ps : List LeanPos}
    {ihs : List (Expr .anon)} {h : Expr .anon} {f : Nat}
    (hpsLen : ps.length = pre.length)
    (hf : 2 * exprSize (closeLams (pre ++ fvs) 0 (Expr.mkAppN h ihs)) + 2 ≤ f)
    (hhb : HasLeanBinders (ps ++ List.replicate fvs.length .lean) (.spine ihs.length)
      (closeLams (pre ++ fvs) 0 (Expr.mkAppN h ihs))) :
    ((zeroDepthsAtFuel.zeroDepthsBindersFuel f (ps ++ List.replicate fvs.length .lean)
        (.spine ihs.length) (closeLams (pre ++ fvs) 0 (Expr.mkAppN h ihs))).drop pre.length).flatten =
      List.replicate fvs.length 0 ++ (ihs.map fun a => List.replicate (leadingLams a) 0).flatten := by
  have hgo : ∀ (xs ys : List (Expr .anon × BinderMeta)) (qs : List LeanPos) (d₀ f₀ : Nat),
      qs.length = xs.length →
      2 * exprSize (closeLams (xs ++ ys) d₀ (Expr.mkAppN h ihs)) + 2 ≤ f₀ →
      HasLeanBinders (qs ++ List.replicate ys.length .lean) (.spine ihs.length)
        (closeLams (xs ++ ys) d₀ (Expr.mkAppN h ihs)) →
      ((zeroDepthsAtFuel.zeroDepthsBindersFuel f₀ (qs ++ List.replicate ys.length .lean)
          (.spine ihs.length) (closeLams (xs ++ ys) d₀ (Expr.mkAppN h ihs))).drop xs.length).flatten =
        List.replicate ys.length 0 ++ (ihs.map fun a => List.replicate (leadingLams a) 0).flatten := by
    intro xs
    induction xs with
    | nil =>
      intro ys qs d₀ f₀ hql hf₀ hhb₀
      cases qs with
      | cons _ _ => simp at hql
      | nil =>
        simp only [List.nil_append, List.length_nil, List.drop_zero] at hf₀ hhb₀ ⊢
        induction ys generalizing d₀ f₀ with
        | nil =>
          cases f₀ with
          | zero => simp [closeLams] at hf₀
          | succ f₁ =>
            simp only [List.length_nil, List.replicate_zero, List.nil_append, closeLams,
              zeroDepthsAtFuel.zeroDepthsBindersFuel]
            rw [zeroDepthsSpineFuel_mkAppN ihs f₁ h (by simp [closeLams] at hf₀; omega)]
        | cons y ys ihy =>
          cases f₀ with
          | zero => have := exprSize_pos_glue (closeLams (y :: ys) d₀ (Expr.mkAppN h ihs)); omega
          | succ f₁ =>
            simp only [List.length_cons, List.replicate_succ, closeLams,
              zeroDepthsAtFuel.zeroDepthsBindersFuel, List.flatten_cons]
            simp only [closeLams, exprSize] at hf₀
            have hpy := exprSize_pos_glue y.1
            have hpr := exprSize_pos_glue ((closeLams ys (d₀ + 1) (Expr.mkAppN h ihs)).abstract1 d₀ 0)
            cases f₁ with
            | zero => omega
            | succ f₂ =>
              have hhbAbs : HasLeanBinders (List.replicate ys.length .lean) (.spine ihs.length)
                  ((closeLams ys (d₀ + 1) (Expr.mkAppN h ihs)).abstract1 d₀ 0) := hhb₀.2
              let fBig := max (f₂ + 1) (2 * exprSize (closeLams ys (d₀ + 1) (Expr.mkAppN h ihs)) + 2)
              rw [zeroDepthsBindersFuel_eq (f₂ + 1) fBig _ _ _ (by omega) (by omega) hhbAbs,
                  zeroDepthsBindersFuel_abstract1 d₀ fBig 0]
              have hhbNext : HasLeanBinders (List.replicate ys.length .lean) (.spine ihs.length)
                  (closeLams ys (d₀ + 1) (Expr.mkAppN h ihs)) := by
                have go : ∀ (zs : List (Expr .anon × BinderMeta)) (d' : Nat),
                    HasLeanBinders (List.replicate zs.length .lean) (.spine ihs.length)
                      (closeLams zs d' (Expr.mkAppN h ihs)) := by
                  intro zs
                  induction zs with
                  | nil => intro _; exact hasLeanSpine_mkAppN ihs h
                  | cons z zs ihz =>
                    intro d'
                    simp only [List.length_cons, List.replicate_succ, closeLams]
                    refine ⟨trivial, ?_⟩
                    have hpres : ∀ (n id k : Nat) (e : Expr .anon),
                        HasLeanBinders (List.replicate n .lean) (.spine ihs.length) e →
                        HasLeanBinders (List.replicate n .lean) (.spine ihs.length) (e.abstract1 id k) := by
                      intro n
                      induction n with
                      | zero =>
                        intro id k e he
                        have hsp : ∀ (m : Nat) (e' : Expr .anon),
                            HasLeanSpine m e' → HasLeanSpine m (e'.abstract1 id k) := by
                          intro m
                          induction m with
                          | zero => intro _ _; trivial
                          | succ m ihm =>
                            intro e' he'
                            cases e' with
                            | app f' a' => exact ihm f' he'
                            | _ => nomatch he'
                        exact hsp ihs.length e he
                      | succ n ihn =>
                        intro id k e he
                        cases e with
                        | lam t' b' _ => exact ⟨trivial, ihn id (k + 1) b' he.2⟩
                        | forallE t' b' _ => exact ⟨trivial, ihn id (k + 1) b' he.2⟩
                        | _ => nomatch he
                    exact hpres zs.length d' 0 _ (ihz (d' + 1))
                exact go ys (d₀ + 1)
              have hrec := ihy (d₀ + 1) fBig (by omega) hhbNext
              simp only [zeroDepthsAtFuel, List.singleton_append]
              exact congrArg (0 :: ·) hrec
    | cons x xs ihx =>
      intro ys qs d₀ f₀ hql hf₀ hhb₀
      cases qs with
      | nil => simp at hql
      | cons q qs =>
        cases f₀ with
        | zero => have := exprSize_pos_glue (closeLams ((x :: xs) ++ ys) d₀ (Expr.mkAppN h ihs)); omega
        | succ f₁ =>
          simp only [List.cons_append, List.length_cons, closeLams,
            zeroDepthsAtFuel.zeroDepthsBindersFuel, List.drop_succ_cons]
          simp only [List.cons_append, closeLams, exprSize] at hf₀
          simp only [List.cons_append, closeLams] at hhb₀
          have hpx := exprSize_pos_glue x.1
          have hpr := exprSize_pos_glue ((closeLams (xs ++ ys) (d₀ + 1) (Expr.mkAppN h ihs)).abstract1 d₀ 0)
          have hleAbs := exprSize_abstract1_le d₀ (closeLams (xs ++ ys) (d₀ + 1) (Expr.mkAppN h ihs)) 0
          let fBig := max f₁ (2 * exprSize (closeLams (xs ++ ys) (d₀ + 1) (Expr.mkAppN h ihs)) + 2)
          rw [zeroDepthsBindersFuel_eq f₁ fBig _ _ _ (by omega) (by omega) hhb₀.2,
              zeroDepthsBindersFuel_abstract1 d₀ fBig 0]
          have hhbUnabs : HasLeanBinders (qs ++ List.replicate ys.length .lean) (.spine ihs.length)
              (closeLams (xs ++ ys) (d₀ + 1) (Expr.mkAppN h ihs)) := by
            have go : ∀ (ls : List LeanPos) (eEnd : LeanEnd) (id k : Nat) (e : Expr .anon),
                HasLeanBinders ls eEnd (e.abstract1 id k) → HasLeanBinders ls eEnd e := by
              intro ls
              induction ls with
              | nil =>
                intro eEnd id k e he
                cases eEnd with
                | plain => trivial
                | spine m =>
                  have hsp : ∀ (m : Nat) (e' : Expr .anon),
                      HasLeanSpine m (e'.abstract1 id k) → HasLeanSpine m e' := by
                    intro m
                    induction m with
                    | zero => intro _ _; trivial
                    | succ m ihm =>
                      intro e' he'
                      cases e' with
                      | app f' _ => exact ihm f' he'
                      | fvar _ _ => simp only [Expr.abstract1] at he'; split at he' <;> nomatch he'
                      | _ => nomatch he'
                  exact hsp m e he
              | cons l ls ihl =>
                intro eEnd id k e he
                cases e with
                | forallE t' b' _ =>
                  have hat : HasLeanAt l t' := by
                    cases l with
                    | lean | plain | ih => trivial
                    | motive => simpa [HasLeanAt, leadingPis_abstract1] using he.1
                    | minor _ => simpa [HasLeanAt, leadingPis_abstract1] using he.1
                  exact ⟨hat, ihl eEnd id (k + 1) b' he.2⟩
                | lam t' b' _ =>
                  have hat : HasLeanAt l t' := by
                    cases l with
                    | lean | plain | ih => trivial
                    | motive => simpa [HasLeanAt, leadingPis_abstract1] using he.1
                    | minor _ => simpa [HasLeanAt, leadingPis_abstract1] using he.1
                  exact ⟨hat, ihl eEnd id (k + 1) b' he.2⟩
                | fvar _ _ => simp only [Expr.abstract1] at he; split at he <;> nomatch he
                | _ => nomatch he
            exact go _ _ d₀ 0 _ hhb₀.2
          exact ihx ys qs (d₀ + 1) fBig (by simpa using hql) (by omega) hhbUnabs
  exact hgo pre fvs ps 0 f hpsLen hf hhb

/-! ## Section 5 (G5c): `targetK53` and `classesNfs` bridge helpers -/

/-- `Level.isEquivList us us = some true` unconditionally (via `level_isEquiv_of_simplify_eq_dis`),
bypassing `Level.defaultFuel = 10000`. -/
theorem level_isEquivList_refl :
    ∀ (us : List Level), Level.isEquivList us us = some true
  | [] => rfl
  | u :: us => by
    unfold Level.isEquivList
    rw [level_isEquiv_of_simplify_eq_dis rfl, level_isEquivList_refl us]
    rfl

/-- `targetParamsDefEq` is unconditionally `.ok true` on identical lists `ds` whose entries
have `bvarB = 0` and `fvarB ≤ pfvs.length`. -/
theorem targetParamsDefEq_refl {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {d : Nat} {absM : Expr .anon → Expr .anon} {pfvs : List (Expr .anon)} :
    ∀ {ds : List (Expr .anon)},
      (∀ x ∈ ds, x.bvarB = 0 ∧ x.fvarB ≤ pfvs.length) →
      targetParamsDefEq ops env d absM pfvs ds ds = .ok true
  | [], _ => rfl
  | a :: ds, hall => by
    obtain ⟨hb, hf⟩ := hall a List.mem_cons_self
    unfold targetParamsDefEq
    have hbd : (a.bvarB == 0 && a.bvarB == 0 && a.fvarB ≤ pfvs.length && a.fvarB ≤ pfvs.length) = true := by
      simp [hb, hf]
    rw [ite_eq_left hbd, ite_eq_left (beq_self_eq_true _)]
    exact targetParamsDefEq_refl (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- `targetClassMatch` is unconditionally `.ok true` when matching a class `(us, ds)` against itself
(with `bvarB = 0` and `fvarB ≤ pfvs.length` on `ds`). -/
theorem targetClassMatch_refl {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)} {pfvs : List (Expr .anon)}
    {us : List Level} {ds : List (Expr .anon)}
    (hds : ∀ x ∈ ds, x.bvarB = 0 ∧ x.fvarB ≤ pfvs.length) :
    targetClassMatch ops env p formerTys pfvs us ds us ds = .ok true := by
  unfold targetClassMatch
  rw [level_isEquivList_refl us]
  simp only [beq_self_eq_true, ↓reduceIte]
  exact targetParamsDefEq_refl hds

/-- Direct discharge of `targetK53` when a recorded normal form `f` strips `tele.length` Pis
matching `tele` up to `eraseFVarTys`, ends in `.const I us'` matching `majDom`'s head and
indices, has `nestOcc = true`, and passes `targetClassMatch`. -/
theorem targetK53_of_match {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)} {Mc : TargetMajor .anon}
    {tele teleW : List (Expr .anon × BinderMeta)} {majDom f leafW : Expr .anon}
    {I : Key .anon} {us us' : List Level}
    (hstrip : f.stripPis tele.length = some (teleW, leafW))
    (htele : teleW.map (fun b => (b.1.eraseFVarTys, b.2)) = tele.map (fun b => (b.1.eraseFVarTys, b.2)))
    (hfnW : leafW.getAppFn = .const I us')
    (hfnM : majDom.getAppFn = .const I us)
    (hlen : leafW.getAppArgs.length = majDom.getAppArgs.length)
    (hidx : (leafW.getAppArgs.drop Mc.nPc).map Expr.eraseFVarTys =
      (majDom.getAppArgs.drop Mc.nPc).map Expr.eraseFVarTys)
    (hocc : (Expr.mkAppN (.const I us') (leafW.getAppArgs.take Mc.nPc)).nestOcc p.memberNames 0 0 = true)
    (hmatch : targetClassMatch ops env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
      (leafW.getAppArgs.take Mc.nPc) = .ok true) :
    targetK53 ops env p formerTys Mc tele majDom f = .ok true := by
  unfold targetK53
  rw [hstrip]
  simp only [htele, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hfnW, hfnM,
    beq_self_eq_true, hlen, hidx, hocc, Bool.and_self, hmatch]

/-- Exact membership characterization for `targetMajorNfs`: every entry `e ∈ tbl` whose
constructor is in `ctors` and passes `targetClassMatch = .ok true` appears in the returned
list `es`. -/
theorem targetMajorNfs_mem_of_match {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)} {pfvs : List (Expr .anon)}
    {us : List Level} {ds : List (Expr .anon)} {ctors : List (ConstantVal .anon × Nat)} :
    ∀ {tbl es : List (NestCtorNf .anon)},
      targetMajorNfs ops env p formerTys pfvs us ds ctors tbl = .ok es →
      ∀ e ∈ tbl, ctors.any (·.1.name == e.ctor) = true →
        targetClassMatch ops env p formerTys pfvs us ds e.lvls e.ds = .ok true →
        e ∈ es
  | [], _, _, _, he, _, _ => nomatch he
  | x :: rest, es, h, e, he, hct, hm => by
    unfold targetMajorNfs at h
    cases hrest : targetMajorNfs ops env p formerTys pfvs us ds ctors rest with
    | error err => rw [hrest] at h; cases h
    | ok es' =>
      rw [hrest] at h
      simp only [bind, Except.bind] at h
      rcases List.mem_cons.mp he with rfl | he'
      · rw [ite_eq_left hct, hm] at h
        simp only [pure, Except.pure, Except.ok.injEq, ↓reduceIte] at h
        subst h
        exact List.mem_cons_self
      · have ih := targetMajorNfs_mem_of_match hrest e he' hct hm
        by_cases hx : ctors.any (·.1.name == x.ctor) = true
        · rw [ite_eq_left hx] at h
          cases hxm : targetClassMatch ops env p formerTys pfvs us ds x.lvls x.ds with
          | error err => rw [hxm] at h; cases h
          | ok b =>
            rw [hxm] at h
            cases b <;> (simp only [pure, Except.pure, Except.ok.injEq, Bool.false_eq_true, ↓reduceIte] at h; subst h)
            · exact ih
            · exact List.mem_cons_of_mem _ ih
        · rw [ite_eq_right hx] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact ih

/-- Combined `classesNfs` discharge + membership characterization from `st.ctorNfs.toList`
(after `nestSeeds` succeeds). -/
theorem classesNfs_of_nestState {T : OracleTables} (hT : OracleSound T)
    {env : Env .anon} {p : BlockShape .anon} {formerTys : List (Expr .anon)}
    {st : NestState .anon} {Ms : List (TargetMajor .anon)}
    (hall : ∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
      Level.isEquivList M.lvls e.lvls = some true →
      ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
        a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
        let absM := targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys M.pfvs.length)
        let a' := absM (targetCanonParams M.pfvs a)
        let b' := absM (targetCanonParams M.pfvs b)
        a' ≠ b' →
          (∃ ta, rulesJ.infer env (M.pfvs.length + formerTys.length) a' ta) ∧
          (∃ tb, rulesJ.infer env (M.pfvs.length + formerTys.length) b' tb)) :
    ∃ Ms',
      classesNfs (oracleOps T) env p formerTys st.ctorNfs.toList Ms = .ok Ms' ∧
      Ms'.length = Ms.length ∧
      ∀ (j : Nat) (M M' : TargetMajor .anon), Ms[j]? = some M → Ms'[j]? = some M' →
        (∃ es, M' = { M with nfs := es }) ∧
        ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
          targetClassMatch (oracleOps T) env p formerTys M.pfvs M.lvls M.ds e.lvls e.ds = .ok true →
          e ∈ M'.nfs := by
  obtain ⟨Ms', hnfs, hlen, hAt⟩ := classesNfs_oracle_exists hT hall
  refine ⟨Ms', hnfs, hlen, fun j M M' hM hM' => ⟨hAt j M M' hM hM', ?_⟩⟩
  have hgo : ∀ (xs ys : List (TargetMajor .anon)) (i : Nat) (X X' : TargetMajor .anon),
      classesNfs (oracleOps T) env p formerTys st.ctorNfs.toList xs = .ok ys →
      xs[i]? = some X → ys[i]? = some X' →
      ∀ e ∈ st.ctorNfs.toList, X.ctors.any (·.1.name == e.ctor) = true →
        targetClassMatch (oracleOps T) env p formerTys X.pfvs X.lvls X.ds e.lvls e.ds = .ok true →
        e ∈ X'.nfs := by
    intro xs
    induction xs with
    | nil => intro ys i X X' _ hX; simp at hX
    | cons a as ih =>
      intro ys i X X' hcl hX hX'
      unfold classesNfs at hcl
      cases h1 : targetMajorNfs (oracleOps T) env p formerTys a.pfvs a.lvls a.ds a.ctors st.ctorNfs.toList with
      | error err => rw [h1] at hcl; cases hcl
      | ok es =>
        rw [h1] at hcl
        cases h2 : classesNfs (oracleOps T) env p formerTys st.ctorNfs.toList as with
        | error err => rw [h2] at hcl; cases hcl
        | ok rest =>
          rw [h2] at hcl
          simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hcl
          subst hcl
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hX hX'
            subst X; subst X'
            exact targetMajorNfs_mem_of_match h1
          | succ i =>
            exact ih rest i X X' h2 (by simpa using hX) (by simpa using hX')
  exact hgo Ms Ms' j M M' hnfs hM hM'

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.readsBlock_motive_prefix_counts [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.openPisAtFvars_of_resetMeta_eq [propext]
#guard_kernel_axioms IxVM_A.Ordinary.MotiveSlotAt.of_resetMeta_eq [propext]
#guard_kernel_axioms IxVM_A.Ordinary.MinorSlotAt.of_resetMeta_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.motiveSlotAt_classGen_motiveTy [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hrecConcl_classGenRecTy [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hrecConcl_of_resetMeta_eq [propext]
#guard_kernel_axioms IxVM_A.Ordinary.minorSlotAt_classGen_minorTy [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockCapsAt_ruleK_false_of_k_ne_one [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockCapsAt_ruleK_false_of_not_unit_prop [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consBlockInds_find?_at [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consBlockCtors_find?_of_not_mem [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consBlockCtors_find?_ctor [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.recRuleKOf_false_of_ctor_target [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.kShapeOk_of_member_ctors [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkStoredRecs_of_member_ruleK_false [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.storedRecsRun_of_member_ruleK_false [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.letFree_of_gateHasLet_false [propext]
#guard_kernel_axioms IxVM_A.Ordinary.letFree_classGenRecTy [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.letFree_classGenRule [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.zeroDepthsBindersFuel_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.zeroDepths_take_prefix_of_strip_eq [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.zeroDepthsSpineFuel_mkAppN [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hasLeanSpine_mkAppN [propext]
#guard_kernel_axioms IxVM_A.Ordinary.zeroDepthsAtFuel_minor_closeTelescope [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.zeroDepthsBindersFuel_drop_closeLams_mkAppN [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.level_isEquivList_refl [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetParamsDefEq_refl [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetClassMatch_refl [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetK53_of_match [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetMajorNfs_mem_of_match [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classesNfs_of_nestState [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary


