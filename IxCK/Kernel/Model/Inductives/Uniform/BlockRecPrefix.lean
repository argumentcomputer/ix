module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecDefs
import IxCK.Kernel.Model.Open.Sound
import IxCK.Kernel.Model.IndPinGrade
import IxCK.Kernel.Model.Inductives.StructRead
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.Annot.BitShift
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.CtxOkKit
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Model.Rules.IotaSoundKit
import IxCK.Kernel.Model.Iota

@[expose] public section

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjTable EnvExt EtaFamiliesClosed
  ClassGen ClassSlot ClassCtor ClassField TargetMajor openPisAtFvars)

universe w

section PrefixAndRecTySection
variable {V : Type w} [SetTheory V] {md : Mode}

omit [SetTheory V] in
private theorem uInstPisWith_eq_instPisWith :
    ∀ (args : List (Expr md)) (e : Expr md),
      uInstPisWith args e = Ix.Kernel.instPisWith args e
  | [], _ => rfl
  | a :: as, .forallE _ body _ => uInstPisWith_eq_instPisWith as (body.instantiate1 a)
  | _ :: _, .bvar _ | _ :: _, .fvar _ _ | _ :: _, .sort _ | _ :: _, .const _ _
  | _ :: _, .app _ _ | _ :: _, .lam _ _ _ | _ :: _, .letE _ _ _ _ | _ :: _, .lit _
  | _ :: _, .proj _ _ _ => rfl

/-- Core prefix-binder and slot-reading data (Steps 1–5 of `prefixAndRecTyData_exists`),
split out so every downstream semantic proof stays small and well below the heartbeat limit. -/
private structure PrefixSlotsCore {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ) where
  cdOf : (c : Nat) → c < w.g.cls.length → ClassDatum u h φ rb c
  hCtorsLen : ∀ c (hc : c < w.g.cls.length),
    (w.g.ctors.getD c []).length = (cdOf c hc).D.nctors (cdOf c hc).mc
  ctdOf : (c : Nat) → (hc : c < w.g.cls.length) → (j : Nat) →
    j < (w.g.ctors.getD c []).length → CtorDatum u h φ rb (cdOf c hc) j
  rfsOf : (c : Nat) → (hc : c < w.g.cls.length) → (j : Nat) →
    (hj : j < (w.g.ctors.getD c []).length) → (i t tl : Nat) →
    i < (ctdOf c hc j hj).x.nF → (ht : t < w.g.cls.length) →
    (ctdOf c hc j hj).x.kinds[i]? = some (ClassField.recursive t tl) →
    RecFieldSem u h φ rb (cdOf c hc) (ctdOf c hc j hj) i t tl (cdOf t ht)
  minSlotOf : (c : Nat) → (hc : c < w.g.cls.length) → (j : Nat) →
    j < (w.g.ctors.getD c []).length → Nat
  hMinSlotSpec : ∀ c (hc : c < w.g.cls.length) j (hj : j < (w.g.ctors.getD c []).length),
    minSlotOf c hc j hj < w.g.slots.length ∧
    (∃ ihs, w.g.slots[minSlotOf c hc j hj]? = some (.minor c (ctdOf c hc j hj).x.cv.name ihs)) ∧
    (cdOf c hc).mSlot < minSlotOf c hc j hj ∧
    (∀ (i t tl : Nat), (ctdOf c hc j hj).x.kinds[i]? = some (ClassField.recursive t tl) →
      ∀ ht : t < w.g.cls.length, (cdOf t ht).mSlot < minSlotOf c hc j hj) ∧
    (∀ s' c' C' ihs', w.g.slots[s']? = some (.minor c' C' ihs') →
      c' = c → C' = (ctdOf c hc j hj).x.cv.name → s' = minSlotOf c hc j hj)
  hMinorSlotBack : ∀ s, s < w.g.slots.length → ∀ c C ihs,
    w.g.slots[s]? = some (.minor c C ihs) →
    ∃ (hc : c < w.g.cls.length) (j : Nat) (hj : j < (w.g.ctors.getD c []).length),
      minSlotOf c hc j hj = s
  hFindCtor : ∀ c (hc : c < w.g.cls.length) j (hj : j < (w.g.ctors.getD c []).length),
    (w.g.ctors.getD c []).find? (·.cv.name == (ctdOf c hc j hj).x.cv.name) =
      some (ctdOf c hc j hj).x
  preBs : List (Nat × Nat × AnnotTerm)
  hPreLen : w.g.pre.length = preBs.length
  hPreLenEq : preBs.length = spec.nP + w.g.slots.length
  hPrePar : ∀ i, i < spec.nP →
    preBs[i]? = some (0, pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim), rb.paramAs.getD i default)
  hPreOk : ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
    w.g.pre[i]? = some b → preBs[i]? = some p →
    p.1 = 0 ∧ p.2.1 = pwBit φ b.2.pw ∧ p.2.1 = pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim) ∧
    b.1.looseBVarsBounded 0 = true ∧
    denoteMeta u.mp.base2.acval env φ i b.1 = some p.2.2
  hSlotMot : ∀ c (hc : c < w.g.cls.length),
    let cd := cdOf c hc
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let s := cd.mSlot
    preBs[spec.nP + s]? = some (0, pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim),
      mkPisAV
        ((cd.idxBs.zipIdx.map fun p => (0, 1, p.1.2.2.liftN s p.2)) ++
          [(0, 1, AnnotTerm.mkAppN (u.mp.base2.acval cd.ci.ind ψ)
            (cd.dsAs.map (·.liftN (s + cd.ci.nIdx) 0) ++
              (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i)))])
        (.sort (w.g.elim.eval φ)))
  hSlotMin : ∀ c (hc : c < w.g.cls.length) j (hj : j < (w.g.ctors.getD c []).length),
    let cd := cdOf c hc
    let ctd := ctdOf c hc j hj
    let s := minSlotOf c hc j hj
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
    let recs := (List.range ctd.x.nF).filterMap fun i =>
      match ctd.x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    ∃ ihBs : List (Nat × Nat × AnnotTerm),
      ihBs.length = recs.length ∧
      (∀ (l : Nat) (rec : Nat × Nat × Nat) (ihB : Nat × Nat × AnnotTerm),
        recs[l]? = some rec → ihBs[l]? = some ihB →
        ∀ (hi : rec.1 < ctd.x.nF) (ht : rec.2.1 < w.g.cls.length)
          (hkind : ctd.x.kinds[rec.1]? = some (ClassField.recursive rec.2.1 rec.2.2)),
          let rfs := rfsOf c hc j hj rec.1 rec.2.1 rec.2.2 hi ht hkind
          let cdT := cdOf rec.2.1 ht
          ihB = (0, bit, mkPisAV
            (rfs.xBs0.zipIdx.map fun p =>
              (0, bit, (p.1.2.2.liftN s (rec.1 + p.2)).liftN (ctd.x.nF - rec.1 + l) p.2))
            (AnnotTerm.mkAppN (.bvar (spec.nP + s + ctd.x.nF + l + rec.2.2 - 1 - (spec.nP + cdT.mSlot)))
              (rfs.idxAs0.map (fun a => (a.liftN s (rec.1 + rec.2.2)).liftN (ctd.x.nF - rec.1 + l) rec.2.2) ++
                [AnnotTerm.mkAppN (.bvar (ctd.x.nF - 1 - rec.1 + l + rec.2.2))
                  ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))])))) ∧
      preBs[spec.nP + s]? = some (0, bit, mkPisAV
        ((ctd.fBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN s p.2)) ++ ihBs)
        (AnnotTerm.mkAppN (.bvar (spec.nP + s + ctd.x.nF + recs.length - 1 - (spec.nP + cd.mSlot)))
          ((ctd.resIdxAs.map (·.liftN s ctd.x.nF)).map (·.liftN recs.length 0) ++
            [AnnotTerm.mkAppN (u.mp.base2.acval ctd.x.cv.name ψ)
              (cd.dsAs.map (·.liftN (s + (ctd.x.nF + recs.length)) 0) ++
                (List.range ctd.x.nF).map fun i => AnnotTerm.bvar (ctd.x.nF + recs.length - 1 - i))])))

private theorem prefixSlotsCore_exists_of {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (hCls : ∀ {c : Nat}, c < w.g.cls.length → Nonempty (ClassDatum u h φ rb c))
    (hCtor : ∀ {c : Nat}, c < w.g.cls.length → (cd : ClassDatum u h φ rb c) → ∀ {j : Nat},
      j < cd.D.nctors cd.mc → Nonempty (CtorDatum u h φ rb cd j))
    (hRfs : ∀ {c : Nat}, c < w.g.cls.length → (cd : ClassDatum u h φ rb c) →
      ∀ {j : Nat} (ctd : CtorDatum u h φ rb cd j) {i t tl : Nat}, i < ctd.x.nF →
      ctd.x.kinds[i]? = some (ClassField.recursive t tl) →
      (cdT : ClassDatum u h φ rb t) →
      Nonempty (RecFieldSem u h φ rb cd ctd i t tl cdT)) :
    Nonempty (PrefixSlotsCore u h φ rb) := by
  let m := u.mp.base2
  let K := w.g.cls.length
  let ℓ := w.g.elim.eval φ
  let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
  -- Step 1: Choose `cdOf`, `ctdOf`, `rfsOf`
  let cdOf : (c : Nat) → c < K → ClassDatum u h φ rb c :=
    fun c hc => Classical.choice (hCls hc)
  have hCtorsLen : ∀ c (hc : c < K),
      (w.g.ctors.getD c []).length = (cdOf c hc).D.nctors (cdOf c hc).mc := by
    intro c hc
    obtain ⟨ci0, xs0, hci0, hxs0, hlen0, _⟩ := h.ctors_ok c hc
    rw [(cdOf c hc).hci] at hci0; cases hci0
    rw [List.getD_eq_getElem?_getD, hxs0]; exact hlen0.trans (cdOf c hc).hCtorsLen
  let ctdOf : (c : Nat) → (hc : c < K) → (j : Nat) →
      j < (w.g.ctors.getD c []).length → CtorDatum u h φ rb (cdOf c hc) j :=
    fun c hc j hj =>
      Classical.choice (hCtor hc (cdOf c hc)
        (by rw [← hCtorsLen c hc]; exact hj))
  let rfsOf : (c : Nat) → (hc : c < K) → (j : Nat) →
      (hj : j < (w.g.ctors.getD c []).length) → (i t tl : Nat) →
      i < (ctdOf c hc j hj).x.nF → (ht : t < K) →
      (ctdOf c hc j hj).x.kinds[i]? = some (ClassField.recursive t tl) →
      RecFieldSem u h φ rb (cdOf c hc) (ctdOf c hc j hj) i t tl (cdOf t ht) :=
    fun c hc j hj i t tl hi ht hkind =>
      Classical.choice (hRfs hc (cdOf c hc) (ctdOf c hc j hj) hi hkind (cdOf t ht))
  -- Step 2: Invert `w.g.prefixBinders = some w.g.pre`
  have hgPre := h.g_pre
  unfold Ix.Kernel.ClassGen.prefixBinders at hgPre
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hgPre
  obtain ⟨slotBs, hSlotBsM, hPreEq⟩ := hgPre
  obtain ⟨hSlotBsLen, hSlotBsGet⟩ := list_mapM_option_eq_some hSlotBsM
  rw [List.length_range] at hSlotBsLen
  -- Step 3: Minor-slot bijection and constructor-name nodup
  have hMinSlotEx : ∀ c (hc : c < K) j (hj : j < (w.g.ctors.getD c []).length),
      ∃ s, s < w.g.slots.length ∧
        (∃ ihs, w.g.slots[s]? = some (.minor c (ctdOf c hc j hj).x.cv.name ihs)) ∧
        (cdOf c hc).mSlot < s ∧
        (∀ (i t tl : Nat), (ctdOf c hc j hj).x.kinds[i]? = some (ClassField.recursive t tl) →
          ∀ ht : t < K, (cdOf t ht).mSlot < s) ∧
        (∀ s' c' C' ihs', w.g.slots[s']? = some (.minor c' C' ihs') →
          c' = c → C' = (ctdOf c hc j hj).x.cv.name → s' = s) := by
    intro c hc j hj
    have hxMem : (ctdOf c hc j hj).x ∈ w.g.ctors.getD c [] :=
      List.mem_of_getElem? (ctdOf c hc j hj).hx
    obtain ⟨s, ihs, hsl, hmc, hmt, huniq⟩ := h.minor_slots c hc (ctdOf c hc j hj).x hxMem
    refine ⟨s, (List.getElem?_eq_some_iff.mp hsl).1, ⟨ihs, hsl⟩,
      hmc _ (cdOf c hc).hMSlot,
      fun i t tl hk ht => hmt i t tl hk _ (cdOf t ht).hMSlot, huniq⟩
  let minSlotOf : (c : Nat) → (hc : c < K) → (j : Nat) →
      j < (w.g.ctors.getD c []).length → Nat :=
    fun c hc j hj => (hMinSlotEx c hc j hj).choose
  have hMinSlotSpec : ∀ c (hc : c < K) j (hj : j < (w.g.ctors.getD c []).length),
      minSlotOf c hc j hj < w.g.slots.length ∧
      (∃ ihs, w.g.slots[minSlotOf c hc j hj]? = some (.minor c (ctdOf c hc j hj).x.cv.name ihs)) ∧
      (cdOf c hc).mSlot < minSlotOf c hc j hj ∧
      (∀ (i t tl : Nat), (ctdOf c hc j hj).x.kinds[i]? = some (ClassField.recursive t tl) →
        ∀ ht : t < K, (cdOf t ht).mSlot < minSlotOf c hc j hj) ∧
      (∀ s' c' C' ihs', w.g.slots[s']? = some (.minor c' C' ihs') →
        c' = c → C' = (ctdOf c hc j hj).x.cv.name → s' = minSlotOf c hc j hj) :=
    fun c hc j hj => (hMinSlotEx c hc j hj).choose_spec
  -- Every minor slot `s` maps back to some `(c, j)` via `prefixBinders`
  have hMinorSlotBack : ∀ s, s < w.g.slots.length → ∀ c C ihs,
      w.g.slots[s]? = some (.minor c C ihs) →
      ∃ (hc : c < K) (j : Nat) (hj : j < (w.g.ctors.getD c []).length) (minTy : Expr md),
        (w.g.ctors.getD c []).find? (·.cv.name == C) = some (ctdOf c hc j hj).x ∧
        (ctdOf c hc j hj).x.cv.name = C ∧
        minSlotOf c hc j hj = s ∧
        w.g.minorTy c (ctdOf c hc j hj).x (spec.nP + s) = some minTy ∧
        slotBs[s]? = some (minTy, w.g.bm) := by
    intro s hs c C ihs hsl
    have hsb : slotBs[s]? = some (slotBs[s]'(by rw [hSlotBsLen]; exact hs)) :=
      List.getElem?_eq_getElem (by rw [hSlotBsLen]; exact hs)
    have hstep := hSlotBsGet s s (slotBs[s]'(by rw [hSlotBsLen]; exact hs))
      (by rw [List.getElem?_range hs]) hsb
    have hslD : w.g.slots.getD s default = .minor c C ihs := by
      rw [List.getD_eq_getElem?_getD, hsl]; rfl
    rw [hslD] at hstep
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hstep
    obtain ⟨x, hxFind, minTy, hminTy, hpairEq⟩ := hstep
    have hxMem : x ∈ w.g.ctors.getD c [] := List.mem_of_find?_eq_some hxFind
    have hxName : x.cv.name = C := by
      have := List.find?_some hxFind; simpa using this
    have hcLt : c < K := Classical.byContradiction fun hge => by
      have hnone : w.g.ctors[c]? = none := List.getElem?_eq_none (by rw [h.g_ctors_len]; omega)
      rw [List.getD_eq_getElem?_getD, hnone] at hxMem
      exact nomatch hxMem
    obtain ⟨j, hj, hxGet⟩ := List.mem_iff_getElem.mp hxMem
    have hxEq : (ctdOf c hcLt j hj).x = x :=
      Option.some.inj ((ctdOf c hcLt j hj).hx.symm.trans (List.getElem?_eq_getElem hj ▸ congrArg some hxGet))
    have hsEq : minSlotOf c hcLt j hj = s :=
      ((hMinSlotSpec c hcLt j hj).2.2.2.2 s c C ihs hsl rfl (hxEq.trans (by rfl) ▸ hxName.symm)).symm
    rw [← hxEq] at hxFind hxName hminTy
    refine ⟨hcLt, j, hj, minTy, hxFind, hxName, hsEq, by rwa [← h.g_nP], ?_⟩
    rw [hsb, ← hpairEq]
  -- Pigeonhole: `(c, j) ↦ minSlotOf c hc j hj` is injective, so `find?` always returns `(ctdOf c hc j hj).x`
  have hMinSlotInj : ∀ (c : Nat) (hc : c < K) (j₁ j₂ : Nat)
      (hj₁ : j₁ < (w.g.ctors.getD c []).length) (hj₂ : j₂ < (w.g.ctors.getD c []).length),
      minSlotOf c hc j₁ hj₁ = minSlotOf c hc j₂ hj₂ → j₁ = j₂ := by
    let minSlots : List Nat := (List.range w.g.slots.length).filter fun s =>
      match w.g.slots[s]? with | some sl => Ix.Kernel.ClassSlot.isMinor sl | none => false
    have hminSlotsNd : minSlots.Nodup := List.Pairwise.filter _ List.nodup_range
    have hminSlotsLen : minSlots.length = (w.g.ctors.map List.length).sum := by
      rw [← h.minor_count]
      dsimp only [minSlots]
      exact (congrArg List.length (List.filter_congr fun s _ => by cases w.g.slots[s]? <;> rfl)).trans
        (filter_range_getElem?_eq_filter_len w.g.slots Ix.Kernel.ClassSlot.isMinor)
    let pairs : List (Nat × Nat) := (List.range K).flatMap fun c =>
      (List.range (w.g.ctors.getD c []).length).map fun j => (c, j)
    let fSlot : Nat × Nat → Nat := fun p =>
      if hc : p.1 < K then
        if hj : p.2 < (w.g.ctors.getD p.1 []).length then minSlotOf p.1 hc p.2 hj else 0
      else 0
    have hpairsLen : pairs.length = (w.g.ctors.map List.length).sum := by
      have hgo : ∀ (L : List (List (ClassCtor md))) (n : Nat), n ≤ L.length →
          ((List.range n).flatMap fun c => (List.range (L.getD c []).length).map fun j => (c, j)).length =
            ((L.take n).map List.length).sum := by
        intro L n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
            List.length_range]
          have htake : L.take (n + 1) = L.take n ++ [L[n]'(by omega)] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
          have hget : L[n]? = some (L[n]'(by omega)) := List.getElem?_eq_getElem (by omega)
          rw [htake, List.map_append, List.sum_append]
          simp only [List.map_singleton, List.sum_singleton, List.getD_eq_getElem?_getD, hget, Option.getD_some]
      have h1 := hgo w.g.ctors K (by rw [h.g_ctors_len]; exact Nat.le_refl _)
      rwa [List.take_of_length_le (by rw [h.g_ctors_len]; exact Nat.le_refl _)] at h1
    have hSurj : ∀ s ∈ minSlots, s ∈ pairs.map fSlot := by
      intro s hs
      obtain ⟨hsRange, hsMin⟩ := List.mem_filter.mp hs
      have hsLt : s < w.g.slots.length := List.mem_range.mp hsRange
      cases hsl : w.g.slots[s]? with
      | none => simp [hsl] at hsMin
      | some sl =>
        cases sl with
        | motive _ => simp [hsl, Ix.Kernel.ClassSlot.isMinor] at hsMin
        | minor c C ihs =>
          obtain ⟨hc, j, hj, _, _, _, hsEq, _, _⟩ := hMinorSlotBack s hsLt c C ihs hsl
          refine List.mem_map.mpr ⟨(c, j), ?_, ?_⟩
          · refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
            exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
          · simp only [fSlot, dif_pos hc, dif_pos hj, hsEq]
    have hMapNd : (pairs.map fSlot).Nodup :=
      nodup_of_surj_eq_len hminSlotsNd hSurj (by rw [List.length_map, hpairsLen, hminSlotsLen])
    intro c hc j₁ j₂ hj₁ hj₂ heq
    have hmem1 : (c, j₁) ∈ pairs :=
      List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, List.mem_map.mpr ⟨j₁, List.mem_range.mpr hj₁, rfl⟩⟩
    have hmem2 : (c, j₂) ∈ pairs :=
      List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, List.mem_map.mpr ⟨j₂, List.mem_range.mpr hj₂, rfl⟩⟩
    obtain ⟨idx₁, hidx₁, hget₁⟩ := List.mem_iff_getElem.mp hmem1
    obtain ⟨idx₂, hidx₂, hget₂⟩ := List.mem_iff_getElem.mp hmem2
    have hfeq : (pairs.map fSlot)[idx₁]'(by rw [List.length_map]; exact hidx₁) =
        (pairs.map fSlot)[idx₂]'(by rw [List.length_map]; exact hidx₂) := by
      simp only [List.getElem_map, hget₁, hget₂, fSlot, dif_pos hc, dif_pos hj₁, dif_pos hj₂, heq]
    have hidxEq : idx₁ = idx₂ := nodup_getElem_inj hMapNd _ _ hfeq
    subst hidxEq
    have hpairEq : (c, j₁) = (c, j₂) := hget₁.symm.trans hget₂
    exact (Prod.mk.inj hpairEq).2
  have hFindCtor : ∀ c (hc : c < K) j (hj : j < (w.g.ctors.getD c []).length),
      (w.g.ctors.getD c []).find? (·.cv.name == (ctdOf c hc j hj).x.cv.name) =
        some (ctdOf c hc j hj).x := by
    intro c hc j hj
    have hxs := w.g.ctors.getD c []
    have hmem : (ctdOf c hc j hj).x ∈ w.g.ctors.getD c [] := List.mem_of_getElem? (ctdOf c hc j hj).hx
    cases hf : (w.g.ctors.getD c []).find? (·.cv.name == (ctdOf c hc j hj).x.cv.name) with
    | none =>
      have hne := List.find?_eq_none.mp hf (ctdOf c hc j hj).x hmem
      simp at hne
    | some y =>
      have hyMem : y ∈ w.g.ctors.getD c [] := List.mem_of_find?_eq_some hf
      have hyName : y.cv.name = (ctdOf c hc j hj).x.cv.name := by
        have := List.find?_some hf; simpa using this
      obtain ⟨j', hj', hyGet⟩ := List.mem_iff_getElem.mp hyMem
      have hyEq : (ctdOf c hc j' hj').x = y :=
        Option.some.inj ((ctdOf c hc j' hj').hx.symm.trans (List.getElem?_eq_getElem hj' ▸ congrArg some hyGet))
      obtain ⟨ihs', hsl'⟩ := (hMinSlotSpec c hc j' hj').2.1
      have hsEq : minSlotOf c hc j' hj' = minSlotOf c hc j hj :=
        (hMinSlotSpec c hc j hj).2.2.2.2 _ c _ ihs' hsl' rfl (by rw [hyEq, hyName])
      have jj : j' = j := hMinSlotInj c hc j' j hj' hj hsEq
      subst jj
      rw [← hyEq]
  -- Step 4: Read every slot `s < w.g.slots.length` via `denoteMeta_classGen_motiveTy` or `denoteMeta_classGen_minorTy_rec`
  have hSlotRead : ∀ (s : Nat) (hs : s < w.g.slots.length),
      ∃ (b : Expr md × BinderMeta) (slotA : AnnotTerm),
        slotBs[s]? = some b ∧ b.2 = w.g.bm ∧ b.1.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ (spec.nP + s) b.1 = some slotA ∧
        (∀ c (hc : c < K), (cdOf c hc).mSlot = s →
          let cd := cdOf c hc
          let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
          slotA = mkPisAV
            ((cd.idxBs.zipIdx.map fun p => (0, 1, p.1.2.2.liftN s p.2)) ++
              [(0, 1, AnnotTerm.mkAppN (m.acval cd.ci.ind ψ)
                (cd.dsAs.map (·.liftN (s + cd.ci.nIdx) 0) ++
                  (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i)))])
            (.sort ℓ)) ∧
        (∀ c (hc : c < K) j (hj : j < (w.g.ctors.getD c []).length),
          minSlotOf c hc j hj = s →
          let cd := cdOf c hc
          let ctd := ctdOf c hc j hj
          let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
          let recs := (List.range ctd.x.nF).filterMap fun i =>
            match ctd.x.kinds.getD i .ordinary with
            | .recursive t tele => some (i, t, tele)
            | .ordinary => none
          ∃ ihBs : List (Nat × Nat × AnnotTerm),
            ihBs.length = recs.length ∧
            (∀ (l : Nat) (rec : Nat × Nat × Nat) (ihB : Nat × Nat × AnnotTerm),
              recs[l]? = some rec → ihBs[l]? = some ihB →
              ∀ (hi : rec.1 < ctd.x.nF) (ht : rec.2.1 < K)
                (hkind : ctd.x.kinds[rec.1]? = some (ClassField.recursive rec.2.1 rec.2.2)),
                let rfs := rfsOf c hc j hj rec.1 rec.2.1 rec.2.2 hi ht hkind
                let cdT := cdOf rec.2.1 ht
                ihB = (0, bit, mkPisAV
                  (rfs.xBs0.zipIdx.map fun p =>
                    (0, bit, (p.1.2.2.liftN s (rec.1 + p.2)).liftN (ctd.x.nF - rec.1 + l) p.2))
                  (AnnotTerm.mkAppN (.bvar (spec.nP + s + ctd.x.nF + l + rec.2.2 - 1 - (spec.nP + cdT.mSlot)))
                    (rfs.idxAs0.map (fun a => (a.liftN s (rec.1 + rec.2.2)).liftN (ctd.x.nF - rec.1 + l) rec.2.2) ++
                      [AnnotTerm.mkAppN (.bvar (ctd.x.nF - 1 - rec.1 + l + rec.2.2))
                        ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))])))) ∧
            slotA = mkPisAV
              ((ctd.fBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN s p.2)) ++ ihBs)
              (AnnotTerm.mkAppN (.bvar (spec.nP + s + ctd.x.nF + recs.length - 1 - (spec.nP + cd.mSlot)))
                ((ctd.resIdxAs.map (·.liftN s ctd.x.nF)).map (·.liftN recs.length 0) ++
                  [AnnotTerm.mkAppN (m.acval ctd.x.cv.name ψ)
                    (cd.dsAs.map (·.liftN (s + (ctd.x.nF + recs.length)) 0) ++
                      (List.range ctd.x.nF).map fun i => AnnotTerm.bvar (ctd.x.nF + recs.length - 1 - i))]))) := by
    intro s hs
    have hsb : slotBs[s]? = some (slotBs[s]'(by rw [hSlotBsLen]; exact hs)) :=
      List.getElem?_eq_getElem (by rw [hSlotBsLen]; exact hs)
    have hstep := hSlotBsGet s s (slotBs[s]'(by rw [hSlotBsLen]; exact hs))
      (by rw [List.getElem?_range hs]) hsb
    cases hsl : w.g.slots[s]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hsl) (by omega)
    | some sl =>
      have hslD : w.g.slots.getD s default = sl := by rw [List.getD_eq_getElem?_getD, hsl]; rfl
      rw [hslD] at hstep
      cases sl with
      | motive key =>
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at hstep
        obtain ⟨mty, hmty, hpairEq⟩ := hstep
        let c0 := ((List.range s).filter fun s' =>
          match w.g.slots.getD s' default with | .motive _ => true | _ => false).length
        obtain ⟨hms0, hc0Lt0⟩ := motiveSlot_of_prefix_count w.g.slots s hs key hsl
        have hc0Lt : c0 < K := by dsimp only [K]; rw [← h.motive_count]; exact hc0Lt0
        let cd := cdOf c0 hc0Lt
        have hmty' : w.g.motiveTy c0 (spec.nP + s) = some mty := by rwa [← h.g_nP]
        have hinst : Ix.Kernel.instPisWith cd.ci.ds (w.g.formerTys.getD c0 default) = some cd.instTy := by
          rw [List.getD_eq_getElem?_getD, cd.hFormerTy, Option.getD_some, ← uInstPisWith_eq_instPisWith]
          exact cd.hInstTy
        have hinstDenS : denoteMeta m.acval env φ (spec.nP + s) cd.instTy =
            some (mkPisAV (cd.idxBs.zipIdx.map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN s p.2))
              (.sort (spec.resSort.eval φ))) := by
          rw [denoteMeta_weaken_add_acval m.acval_closed s cd.hInstTyW, cd.hInstDen, Option.map_some]
          congr 1
          simpa [AnnotTerm.liftN] using liftN_mkPisAV cd.idxBs (.sort (spec.resSort.eval φ)) s 0
        have hdsSpS : DenoteMetaSpine m.acval env φ (spec.nP + s) cd.ci.ds (cd.dsAs.map (·.liftN s 0)) := by
          have go : ∀ {es : List (Expr md)} {as : List AnnotTerm},
              (∀ e ∈ es, Expr.WScoped spec.nP e) →
              DenoteMetaSpine m.acval env φ spec.nP es as →
              DenoteMetaSpine m.acval env φ (spec.nP + s) es (as.map (·.liftN s 0)) := by
            intro es as hws hsp
            induction hsp with
            | nil => exact .nil
            | cons hd hrest ih =>
              refine .cons ?_ (ih fun e he => hws e (.tail _ he))
              rw [denoteMeta_weaken_add_acval m.acval_closed s (hws _ (.head _)), hd]; rfl
          exact go (fun d hd => (cd.hDsW d hd).1) cd.hDsSp
        obtain ⟨idxBs', restA', hidxLen', htyEq', hmtyLb, hmtyDen⟩ :=
          denoteMeta_classGen_motiveTy m.acval_closed cd.hci cd.hFind cd.hLvlsLen hmty' hinst
            cd.hInstTyLb hinstDenS
            (fun d hd => ⟨(cd.hDsW d hd).1.mono (by omega), (cd.hDsW d hd).2.1⟩) hdsSpS
        obtain ⟨hidxEq, _⟩ := mkPisAV_eq_inv (by rw [List.length_map, List.length_zipIdx, cd.hIdxLen, hidxLen']) htyEq'
        rw [← hidxEq] at hmtyDen
        have hmapIdx : (cd.idxBs.zipIdx.map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN s p.2)).map (fun p => (0, 1, p.2.2)) =
            cd.idxBs.zipIdx.map fun p => (0, 1, p.1.2.2.liftN s p.2) := by
          simp [List.map_map, Function.comp_def]
        have hmapDs : (cd.dsAs.map (·.liftN s 0)).map (·.liftN cd.ci.nIdx 0) =
            cd.dsAs.map (·.liftN (s + cd.ci.nIdx) 0) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro a _
          simp only [Function.comp_apply, AnnotTerm.liftN_liftN, Nat.add_comm]
        rw [hmapIdx, hmapDs] at hmtyDen
        refine ⟨(mty, w.g.bm), _, by rw [hsb, ← hpairEq], rfl, hmtyLb, hmtyDen, ?_, ?_⟩
        · intro c hc hmsC
          have hcEq : c = c0 := by
            have h1 : Ix.Kernel.ClassRead.motiveSlot ⟨w.g.slots, []⟩ c = some s := hmsC ▸ (cdOf c hc).hMSlot
            -- `motiveSlot` is injective since `List.range` filtered is nodup
            let ms := (List.range w.g.slots.length).filter fun s' =>
              match w.g.slots[s']? with | some (.motive _) => true | _ => false
            have hnd : ms.Nodup := List.Pairwise.filter _ List.nodup_range
            have h1' : ms[c]? = some s := h1
            have h2' : ms[c0]? = some s := hms0
            have hc1 : c < ms.length := (List.getElem?_eq_some_iff.mp h1').1
            have hc2 : c0 < ms.length := (List.getElem?_eq_some_iff.mp h2').1
            exact nodup_getElem_inj hnd hc1 hc2 (Option.some.inj
              ((List.getElem?_eq_getElem hc1).symm.trans (h1'.trans (h2'.symm.trans (List.getElem?_eq_getElem hc2)))))
          subst hcEq; rfl
        · intro c hc j hj hminEq
          obtain ⟨ihs', hsl'⟩ := (hMinSlotSpec c hc j hj).2.1
          rw [hminEq, hsl] at hsl'; cases hsl'
      | minor c0 C0 ihs0 =>
        obtain ⟨hc0, j0, hj0, minTy, _, hC0Eq, hsEq0, hminTy, hsbEq⟩ :=
          hMinorSlotBack s hs c0 C0 ihs0 hsl
        let cd := cdOf c0 hc0
        let ctd := ctdOf c0 hc0 j0 hj0
        have hfindX : env.find? ctd.x.cv.name = some (.ctorInfo ctd.x.cv cd.ci.nPc ctd.x.nF) := ctd.hCtorFind
        have hlvlLenX : cd.ci.lvls.length = ctd.x.cv.levelParams.length := by
          obtain ⟨_, hCR⟩ := cd.hCtorReads
          obtain ⟨cvR, nPcR, nFR, hFR, _, hLps, _⟩ := hCR cd.mc cd.hmc j0 (hCtorsLen c0 hc0 ▸ hj0)
          rw [← ctd.hCtorName, ctd.hCtorFind] at hFR; cases hFR
          obtain ⟨cvm, capsm, hFM, hlpsEq⟩ := hLps cd.mc cd.hmc
          rw [cd.hInd, cd.hFind] at hFM; cases hFM
          exact cd.hLvlsLen.trans (congrArg List.length hlpsEq)
        obtain ⟨bsN, resN, hstripN, hrecFb⟩ := ctd.hRecChecked.2.2.1
        have hrecFb' : ∀ (i t tl : Nat), ctd.x.kinds[i]? = some (ClassField.recursive t tl) →
            (bsN.getD i default).1.fvarsBelow w.g.nP := by
          rw [h.g_nP]; exact fun i t tl hk => (hrecFb i t tl hk).1
        have hMinRec := denoteMeta_classGen_minorTy_rec (env := env) (φ := φ) m.acval_closed
          cd.hci hfindX hlvlLenX hminTy (by rw [h.g_nP]; omega)
          (by rw [h.g_nP]; exact ctd.hTyDW) ctd.hTyDLb
          (by rw [h.g_nP]; exact ctd.hTyDDen) ctd.hfBsLen
          (by rw [h.g_nP]; exact ctd.hopD)
          (by rw [h.g_nP]; exact ctd.hResArgsSp)
          ctd.hws hstripN hrecFb' ctd.hRecChecked.1
          (fun a ha => ⟨by rw [h.g_nP]; exact (cd.hDsW a ha).1, (cd.hDsW a ha).2.1⟩)
          (by rw [h.g_nP]; exact cd.hDsSp)
          cd.hMSlot
          (by rw [h.g_nP, ← hsEq0]; have hlt := (hMinSlotSpec c0 hc0 j0 hj0).2.2.1; dsimp only [cd]; omega)
          (fun i t tl hi hkind => by
            obtain ⟨_, _, _, dfvs0, dres0, ws0, hop0, hws0, _, _, _, _, _, _, hfieldsAll⟩ := ctd.hRecChecked
            have hfields := hfieldsAll i hi
            have hkD : ctd.x.kinds.getD i ClassField.ordinary = .recursive t tl := by
              rw [List.getD_eq_getElem?_getD, hkind]; rfl
            rw [hkD] at hfields
            have ht : t < K := hfields.1
            let cdT := cdOf t ht
            let rfs := rfsOf c0 hc0 j0 hj0 i t tl hi ht hkind
            refine ⟨cdT.mSlot, rfs.xs0, rfs.leaf0, rfs.xBs0, rfs.idxAs0,
              cdT.hMSlot,
              by rw [h.g_nP, ← hsEq0]; have hlt := (hMinSlotSpec c0 hc0 j0 hj0).2.2.2.1 i t tl hkind ht; dsimp only [cdT]; omega,
              by rw [h.g_nP]; exact rfs.hOpen, rfs.hxBsLen, ?_,
              fun q fv p hfv hp => by rw [h.g_nP]; exact rfs.hxBsDen q fv p hfv hp,
              fun q a aa ha haa => by
                have hciT : w.g.cls.getD t default = cdT.ci := by
                  rw [List.getD_eq_getElem?_getD, cdT.hci]; rfl
                rw [hciT] at ha
                rw [h.g_nP]; exact rfs.hidxAsDen q a aa ha haa⟩
            have hciT : w.g.cls.getD t default = cdT.ci := by
              rw [List.getD_eq_getElem?_getD, cdT.hci]; rfl
            rw [hciT, List.length_drop, rfs.hLeafArgsLen, rfs.hidxAsLen]; dsimp only [cdT]; omega)
        obtain ⟨ihBs, hihBsLen, hminLb, hihSpec, hminDen⟩ := hMinRec
        have hΔ : spec.nP + s - w.g.nP = s := by rw [h.g_nP]; omega
        have hmapFbs : ((ctd.fBs.zipIdx.map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN (spec.nP + s - w.g.nP) p.2)).map
            fun p => (0, bit, p.2.2)) =
            ctd.fBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN s p.2) := by
          rw [hΔ, List.map_map]; rfl
        have hresDrop : ((ctd.resParAs ++ ctd.resIdxAs).map (·.liftN (spec.nP + s - w.g.nP) ctd.x.nF)).drop cd.ci.nPc =
            ctd.resIdxAs.map (·.liftN s ctd.x.nF) := by
          rw [hΔ, List.map_append, List.drop_append,
            List.drop_eq_nil_of_le (by rw [List.length_map, ctd.hResParLen]; exact Nat.le_refl _), List.nil_append,
            List.length_map, ctd.hResParLen, Nat.sub_self, List.drop_zero]
        have hdsLift : ∀ n : Nat, (cd.dsAs.map (·.liftN (spec.nP + s - w.g.nP) 0)).map
            (·.liftN n 0) =
            cd.dsAs.map (·.liftN (s + n) 0) := by
          intro n
          rw [hΔ, List.map_map]
          apply List.map_congr_left
          intro a _; simp only [Function.comp_apply, AnnotTerm.liftN_liftN, Nat.add_comm]
        have hcvLpsEq : ctd.x.cv.levelParams = cd.cvC.levelParams := by
          obtain ⟨_, hCR⟩ := cd.hCtorReads
          obtain ⟨cvR, nPcR, nFR, hFR, _, hLps, _⟩ := hCR cd.mc cd.hmc j0 (hCtorsLen c0 hc0 ▸ hj0)
          rw [← ctd.hCtorName, ctd.hCtorFind] at hFR; cases hFR
          obtain ⟨cvm, capsm, hFM, hlpsEq⟩ := hLps cd.mc cd.hmc
          rw [cd.hInd, cd.hFind] at hFM; cases hFM
          exact hlpsEq.symm
        rw [hmapFbs, hresDrop, hdsLift, h.g_nP, hcvLpsEq] at hminDen
        refine ⟨(minTy, w.g.bm), _, hsbEq, rfl, hminLb, hminDen, ?_, ?_⟩
        · intro c hc hmsC
          have h1 : Ix.Kernel.ClassRead.motiveSlot ⟨w.g.slots, []⟩ c = some s := hmsC ▸ (cdOf c hc).hMSlot
          obtain ⟨sM, hmsM, _, kM', hslM'⟩ := h.motive_slots c hc
          rw [h1] at hmsM; cases hmsM
          rw [hsl] at hslM'; cases hslM'
        · intro c hc j hj hminEq
          obtain ⟨ihs', hsl'⟩ := (hMinSlotSpec c hc j hj).2.1
          rw [hminEq, hsl] at hsl'
          simp only [Option.some.injEq, ClassSlot.minor.injEq] at hsl'
          obtain ⟨hcEq, _, _⟩ := hsl'
          subst hcEq
          have hsSame : minSlotOf c0 hc j hj = minSlotOf c0 hc0 j0 hj0 := hminEq.trans hsEq0.symm
          have hjEq : j = j0 := hMinSlotInj c0 hc0 j j0 hj hj0 hsSame
          subst hjEq
          refine ⟨ihBs, hihBsLen, fun l rec ihB hrec hih hi ht hkind => ?_, rfl⟩
          let rfs := rfsOf c0 hc0 j hj rec.1 rec.2.1 rec.2.2 hi ht hkind
          let cdT := cdOf rec.2.1 ht
          have hciT : w.g.cls.getD rec.2.1 default = cdT.ci := by
            rw [List.getD_eq_getElem?_getD, cdT.hci]; rfl
          have h1 := hihSpec l rec ihB hrec hih cdT.mSlot rfs.xs0 rfs.leaf0 rfs.xBs0 rfs.idxAs0
            cdT.hMSlot (by rw [h.g_nP]; exact rfs.hOpen) rfs.hxBsLen
            (by dsimp only [cdT] at hciT ⊢; rw [hciT, List.length_drop, rfs.hLeafArgsLen, rfs.hidxAsLen]; omega)
            (fun q fv p hfv hp => by rw [h.g_nP]; exact (rfs.hxBsDen q fv p hfv hp).2)
            (fun q a aa ha haa => by
              rw [hciT] at ha; rw [h.g_nP]; exact (rfs.hidxAsDen q a aa ha haa).2)
          simpa [hΔ, h.g_nP] using h1
  -- Step 5: Assemble `preBs`
  let preBs : List (Nat × Nat × AnnotTerm) :=
    (rb.paramAs.map fun pA => (0, bit, pA)) ++
      (List.range w.g.slots.length).map fun s =>
        if hs : s < w.g.slots.length then (0, bit, (hSlotRead s hs).choose_spec.choose) else (0, bit, default)
  have hPreLenEq : preBs.length = spec.nP + w.g.slots.length := by
    simp [preBs, rb.hParamAsLen]
  have hPreLen : w.g.pre.length = preBs.length := by
    rw [← hPreEq, List.length_append, List.length_map, h.g_params_len, hSlotBsLen, hPreLenEq]
  have hPrePar : ∀ i, i < spec.nP → preBs[i]? = some (0, bit, rb.paramAs.getD i default) := by
    intro i hi
    dsimp only [preBs]
    rw [List.getElem?_append_left (by rw [List.length_map, rb.hParamAsLen]; exact hi),
      List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hi)]
    rfl
  have hPreSlot : ∀ (s : Nat) (hs : s < w.g.slots.length),
      preBs[spec.nP + s]? = some (0, bit, (hSlotRead s hs).choose_spec.choose) := by
    intro s hs
    dsimp only [preBs]
    rw [List.getElem?_append_right (by rw [List.length_map, rb.hParamAsLen]; omega),
      List.length_map, rb.hParamAsLen, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_range hs, Option.map_some, dif_pos hs]
  have hPreOk : ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
      w.g.pre[i]? = some b → preBs[i]? = some p →
      p.1 = 0 ∧ p.2.1 = pwBit φ b.2.pw ∧ p.2.1 = bit ∧
      b.1.looseBVarsBounded 0 = true ∧
      denoteMeta m.acval env φ i b.1 = some p.2.2 := by
    intro i b p hb hp
    by_cases hi : i < spec.nP
    · rw [← hPreEq, List.getElem?_append_left (by rw [List.length_map, h.g_params_len]; exact hi),
        List.getElem?_map] at hb
      have hfv : w.g.params[i]? = some (w.g.params[i]'(by rw [h.g_params_len]; exact hi)) :=
        List.getElem?_eq_getElem (by rw [h.g_params_len]; exact hi)
      have hpa : rb.paramAs[i]? = some (rb.paramAs[i]'(by rw [rb.hParamAsLen]; exact hi)) :=
        List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hi)
      rw [hfv, Option.map_some, Option.some.injEq] at hb
      rw [hPrePar i hi, Option.some.injEq] at hp
      subst hb; subst hp
      obtain ⟨_, _, hlb, _, hden, _⟩ := rb.hParamsFvs i _ _ hfv hpa
      have hpaD : rb.paramAs.getD i default = rb.paramAs[i]'(by rw [rb.hParamAsLen]; exact hi) := by
        rw [List.getD_eq_getElem?_getD, hpa]; rfl
      rw [hpaD]
      exact ⟨rfl, rfl, rfl, hlb, hden⟩
    · have hs : i - spec.nP < w.g.slots.length := by
        have := (List.getElem?_eq_some_iff.mp hp).1; omega
      rw [← hPreEq, List.getElem?_append_right (by rw [List.length_map, h.g_params_len]; omega),
        List.length_map, h.g_params_len] at hb
      have hiEq : spec.nP + (i - spec.nP) = i := by omega
      have hp' : preBs[i]? = some (0, bit, (hSlotRead (i - spec.nP) hs).choose_spec.choose) := by
        simpa [hiEq] using hPreSlot (i - spec.nP) hs
      rw [hp', Option.some.injEq] at hp; subst hp
      obtain ⟨hsb, hbm, hlb, hden, _, _⟩ := (hSlotRead (i - spec.nP) hs).choose_spec.choose_spec
      have hbEq : (hSlotRead (i - spec.nP) hs).choose = b := Option.some.inj (hsb.symm.trans hb)
      have hbm' : b.2 = w.g.bm := hbEq ▸ hbm
      have hlb' : Expr.looseBVarsBounded 0 b.1 = true := hbEq ▸ hlb
      refine ⟨rfl, by dsimp only; rw [hbm']; rfl, rfl, hlb', ?_⟩
      dsimp only
      generalize (hSlotRead (i - spec.nP) hs).choose_spec.choose = sa at hden ⊢
      rw [← hiEq]; rw [← hbEq]; exact hden
  exact ⟨{
    cdOf := cdOf
    hCtorsLen := hCtorsLen
    ctdOf := ctdOf
    rfsOf := rfsOf
    minSlotOf := minSlotOf
    hMinSlotSpec := hMinSlotSpec
    hMinorSlotBack := fun s hs c C ihs hsl =>
      let ⟨hc, j, hj, _, _, _, hsEq, _, _⟩ := hMinorSlotBack s hs c C ihs hsl
      ⟨hc, j, hj, hsEq⟩
    hFindCtor := hFindCtor
    preBs := preBs
    hPreLen := hPreLen
    hPreLenEq := hPreLenEq
    hPrePar := hPrePar
    hPreOk := hPreOk
    hSlotMot := fun c hc => by
      have hs := (cdOf c hc).hMSlotLt
      have h1 := hPreSlot (cdOf c hc).mSlot hs
      have h2 := (hSlotRead (cdOf c hc).mSlot hs).choose_spec.choose_spec.2.2.2.2.1 c hc rfl
      rwa [h2] at h1
    hSlotMin := fun c hc j hj => by
      have hs := (hMinSlotSpec c hc j hj).1
      have h1 := hPreSlot (minSlotOf c hc j hj) hs
      obtain ⟨ihBs, hihBsLen, hihSpec, hminEq⟩ :=
        (hSlotRead (minSlotOf c hc j hj) hs).choose_spec.choose_spec.2.2.2.2.2 c hc j hj rfl
      rw [hminEq] at h1
      exact ⟨ihBs, hihBsLen, hihSpec, h1⟩
  }⟩

/-- Step 6a: Semantic characterization of motive slot `c`. -/
private theorem prefix_motSlot {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (core : PrefixSlotsCore u h φ rb) (c : Nat) (hc : c < w.g.cls.length) :
    let cd := core.cdOf c hc
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    ∃ motA, core.preBs[spec.nP + cd.mSlot]? = some (0, pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim), motA) ∧
      ∀ (ρ : Nat → V) (pVals slotVs : List V),
        SpineFit ρ rb.paramAs pVals → slotVs.length = cd.mSlot →
        let psC := cd.dsAs.map (interp V (consList pVals ρ))
        let ρc := consList psC ρ
        WellDenotedV V (consList slotVs (consList pVals ρ)) motA ∧
        interp V (consList slotVs (consList pVals ρ)) motA =
          piTeleR 1 (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
            piR 1 (app (cd.D.carrier ψ ρc cd.mc) (tupW (cd.D.u cd.mc ψ) is)) fun _ =>
              (univ (w.g.elim.eval φ) : V)) := by
  let m := u.mp.base2
  let ℓ := w.g.elim.eval φ
  have hgo : ∀ (cd : ClassDatum u h φ rb c),
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let s := cd.mSlot
      let idxBsS := cd.idxBs.zipIdx.map fun p => (0, 1, p.1.2.2.liftN s p.2)
      let majA := AnnotTerm.mkAppN (m.acval cd.ci.ind ψ)
        (cd.dsAs.map (·.liftN (s + cd.ci.nIdx) 0) ++
          (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i))
      let motA := mkPisAV (idxBsS ++ [(0, 1, majA)]) (.sort ℓ)
      ∀ (ρ : Nat → V) (pVals slotVs : List V),
        SpineFit ρ rb.paramAs pVals → slotVs.length = s →
        let psC := cd.dsAs.map (interp V (consList pVals ρ))
        let ρc := consList psC ρ
        WellDenotedV V (consList slotVs (consList pVals ρ)) motA ∧
        interp V (consList slotVs (consList pVals ρ)) motA =
          piTeleR 1 (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
            piR 1 (app (cd.D.carrier ψ ρc cd.mc) (tupW (cd.D.u cd.mc ψ) is)) fun _ =>
              (univ ℓ : V)) := by
    intro cd ψ s idxBsS majA motA ρ pVals slotVs hfit hslen
    let σS := consList slotVs (consList pVals ρ)
    have hSpIdxS : ∀ (k : Nat) (is : List V),
        SpineFit σS ((idxBsS.take k).map (·.2.2)) is ↔
          SpineFit (consList pVals ρ) ((cd.idxBs.take k).map (·.2.2)) is := by
      have go : ∀ (es : List (Nat × Nat × AnnotTerm)) (pre : List V) (is : List V),
          SpineFit (consList pre σS)
            (((es.zipIdx pre.length).map fun p => (0, 1, p.1.2.2.liftN s p.2)).map (·.2.2)) is ↔
          SpineFit (consList pre (consList pVals ρ)) (es.map (·.2.2)) is := by
        intro es
        induction es with
        | nil => intro _ is; cases is <;> exact Iff.rfl
        | cons e es ih =>
          intro pre is
          cases is with
          | nil => exact Iff.rfl
          | cons y is =>
            simp only [List.zipIdx_cons, List.map_cons, SpineFit]
            have hdomEq : interp V (consList pre σS) (e.2.2.liftN s pre.length) =
                interp V (consList pre (consList pVals ρ)) e.2.2 := by
              dsimp only [σS]; rw [← hslen]; exact interp_liftN_consList_skip pre slotVs (consList pVals ρ) e.2.2
            rw [hdomEq]
            refine and_congr_right fun _ => ?_
            have hnext := ih (pre ++ [y]) is
            have hlenP : (pre ++ [y]).length = pre.length + 1 := by simp
            rw [hlenP] at hnext
            simpa [consList_append, consList] using hnext
      intro k is
      have htake : idxBsS.take k = (cd.idxBs.take k).zipIdx.map fun p => (0, 1, p.1.2.2.liftN s p.2) := by
        dsimp only [idxBsS]; rw [← List.map_take, take_zipIdx]
      rw [htake]; simpa [consList] using go (cd.idxBs.take k) [] is
    have hSpIdxFull : ∀ is : List V,
        SpineFit σS (idxBsS.map (·.2.2)) is ↔ SpineFit (consList pVals ρ) (cd.idxBs.map (·.2.2)) is := by
      intro is
      have := hSpIdxS cd.idxBs.length is
      rwa [List.take_of_length_le (by simp [idxBsS]), List.take_of_length_le (Nat.le_refl _)] at this
    have hMajInfo : ∀ is : List V, SpineFit (consList pVals ρ) (cd.idxBs.map (·.2.2)) is →
        WellDenotedV V (consList is σS) majA ∧
        interp V (consList is σS) majA =
          app (cd.D.carrier ψ (consList (cd.dsAs.map (interp V (consList pVals ρ))) ρ) cd.mc)
            (tupW (cd.D.u cd.mc ψ) is) := by
      intro is his
      have hisLen : is.length = cd.ci.nIdx := by
        rw [his.length_eq, List.length_map, cd.hIdxLen]
      have hconsEq : consList is σS = consList (slotVs ++ is) (consList pVals ρ) := by
        rw [consList_append]
      have hlenExt : (slotVs ++ is).length = s + cd.ci.nIdx := by
        simp [hslen, hisLen]
      have hres := ind_app_wd_of_classDatum u h φ rb cd (extra := slotVs ++ is)
        (idxArgs := (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i))
        hfit his (by simp)
        (fun a ha => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact ⟨trivial, trivial⟩)
        (by
          rw [List.map_map]
          refine List.ext_getElem (by simp [hisLen]) fun q hq1 hq2 => ?_
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply, interp_bvar, ← hconsEq]
          have h1 := consList_getElem is σS q (by omega)
          rwa [hisLen] at h1)
      simpa [majA, m, ψ, hconsEq, hlenExt] using hres
    have hMotWd : WellDenotedV V σS motA := by
      dsimp only [motA]
      refine wellDenotedV_mkPisAV_of (fun i p hp pre hsp => ?_) (fun _ _ => ⟨trivial, trivial⟩)
        (fun i p hp hp0 => ?_)
      · have hlenI : idxBsS.length = cd.ci.nIdx := by simp [idxBsS, cd.hIdxLen]
        by_cases hi : i < cd.ci.nIdx
        · rw [List.getElem?_append_left (by omega)] at hp
          rw [List.take_append_of_le_length (by omega)] at hsp
          have hsp' := (hSpIdxS i pre).mp hsp
          have hq : cd.idxBs[i]? = some (cd.idxBs[i]'(by rw [cd.hIdxLen]; exact hi)) :=
            List.getElem?_eq_getElem (by rw [cd.hIdxLen]; exact hi)
          have hpEq : p = (0, 1, (cd.idxBs[i]'(by rw [cd.hIdxLen]; exact hi)).2.2.liftN s i) := by
            dsimp only [idxBsS] at hp
            rw [List.getElem?_map, List.getElem?_zipIdx, hq] at hp
            simp only [Nat.zero_add, Option.map_some, Option.some.injEq] at hp
            exact hp.symm
          rw [hpEq]
          have hpreLen : pre.length = i := by
            rw [hsp'.length_eq, List.length_map, List.length_take, cd.hIdxLen]; omega
          have hwd0 := (wellDenotedV_mkPisAV_elim (cd.hIdxOk ρ pVals hfit).1).1 i _ hq pre hsp'
          have hwd1 := (wellDenotedV_liftN_consList_skip pre slotVs (consList pVals ρ)
            (cd.idxBs[i]'(by rw [cd.hIdxLen]; exact hi)).2.2).mpr hwd0
          rwa [hslen, hpreLen] at hwd1
        · rw [List.getElem?_append_right (by omega), hlenI] at hp
          have hiEq : i = cd.ci.nIdx := by
            have := (List.getElem?_eq_some_iff.mp hp).1; simp at this; omega
          subst hiEq
          rw [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hp
          subst hp
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at hsp
          exact (hMajInfo pre ((hSpIdxFull pre).mp hsp)).1
      · have hmem := List.mem_of_getElem? hp
        rcases List.mem_append.mp hmem with h1 | h2
        · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1; simp at hp0
        · simp only [List.mem_singleton] at h2; subst h2; simp at hp0
    refine ⟨hMotWd, ?_⟩
    dsimp only [motA]
    rw [mkPisAV_append, ← piTeleR_teleOfFields_eq_mkPisAV (ℓ := 1) (fun d hd => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; simp)]
    have hTeleEq : ∀ (es : List (Nat × Nat × AnnotTerm)) (pre : List V) (B₁ B₂ : List V → V),
        (∀ is, SpineFit (consList pre (consList pVals ρ)) (es.map (·.2.2)) is → B₁ is = B₂ is) →
        piTeleR 1 (teleOfFields (consList pre σS)
          (((es.zipIdx pre.length).map fun p => (0, 1, p.1.2.2.liftN s p.2)).map (·.2.2))) B₁ =
        piTeleR 1 (teleOfFields (consList pre (consList pVals ρ)) (es.map (·.2.2))) B₂ := by
      intro es
      induction es with
      | nil => intro pre B₁ B₂ hB; exact hB [] trivial
      | cons e es ih =>
        intro pre B₁ B₂ hB
        simp only [List.zipIdx_cons]
        change piR 1 (interp V (consList pre σS) (e.2.2.liftN s pre.length)) _ =
          piR 1 (interp V (consList pre (consList pVals ρ)) e.2.2) _
        have hdomEq : interp V (consList pre σS) (e.2.2.liftN s pre.length) =
            interp V (consList pre (consList pVals ρ)) e.2.2 := by
          dsimp only [σS]; rw [← hslen]; exact interp_liftN_consList_skip pre slotVs (consList pVals ρ) e.2.2
        rw [hdomEq]
        refine piR_congr fun y hy => ?_
        have hnext := ih (pre ++ [y]) (fun is => B₁ (y :: is)) (fun is => B₂ (y :: is))
          (fun is his => hB (y :: is) ⟨hy, by simpa [consList_append, consList] using his⟩)
        have hlenP : (pre ++ [y]).length = pre.length + 1 := by simp
        rw [hlenP] at hnext
        simpa [consList_append, consList] using hnext
    exact hTeleEq cd.idxBs [] _ _ fun is his => by
      show piR 1 (interp V (consList is σS) majA) (fun _ => (univ ℓ : V)) = _
      rw [(hMajInfo is his).2]
  exact ⟨_, core.hSlotMot c hc, hgo (core.cdOf c hc)⟩

/-- Step 6b: Extract motive membership from a fitting prefix `preVals`. -/
private theorem prefix_motValMem {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (core : PrefixSlotsCore u h φ rb)
    (d : Nat) (ρ : Nat → V) (preVals : List V)
    (hPreFit : SpineFit ρ ((core.preBs.take (spec.nP + d)).map (·.2.2)) preVals)
    (hdLe : d ≤ w.g.slots.length)
    (c : Nat) (hc : c < w.g.cls.length) (hmsLt : (core.cdOf c hc).mSlot < d) :
    let cd := core.cdOf c hc
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let pVals := preVals.take spec.nP
    let slotVs := preVals.drop spec.nP
    let psC := cd.dsAs.map (interp V (consList pVals ρ))
    SpineFit ρ rb.paramAs pVals ∧
    slotVs.getD cd.mSlot pt ∈ˢ
      piTeleR 1 (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
        piR 1 (app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is)) fun _ =>
          (univ (w.g.elim.eval φ) : V)) := by
  have hpreValsLen : preVals.length = spec.nP + d := by
    rw [hPreFit.length_eq, List.length_map, List.length_take, core.hPreLenEq]; omega
  have hpFit : SpineFit ρ rb.paramAs (preVals.take spec.nP) := by
    have hspTake : SpineFit ρ (((core.preBs.take (spec.nP + d)).map (·.2.2)).take spec.nP) (preVals.take spec.nP) :=
      spineFit_take (i := spec.nP) hPreFit (by rw [List.length_map, List.length_take, core.hPreLenEq]; omega)
    have hParMap : (((core.preBs.take (spec.nP + d)).map (·.2.2)).take spec.nP) = rb.paramAs := by
      refine List.ext_getElem (by rw [List.length_take, List.length_map, List.length_take, core.hPreLenEq, rb.hParamAsLen]; omega) fun i hi1 hi2 => ?_
      have hi : i < spec.nP := by rw [rb.hParamAsLen] at hi2; exact hi2
      have hget : (((core.preBs.take (spec.nP + d)).map (·.2.2)).take spec.nP)[i]? =
          some (rb.paramAs.getD i default) := by
        rw [List.getElem?_take_of_lt hi, List.getElem?_map, List.getElem?_take_of_lt (by omega),
          core.hPrePar i hi]; rfl
      have hget2 := List.getElem?_eq_getElem hi1
      have hEq := Option.some.inj (hget2.symm.trans hget)
      rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
    rwa [hParMap] at hspTake
  obtain ⟨motA, hmotGet, hmotSem⟩ := prefix_motSlot u h φ rb core c hc
  have hidxLt : spec.nP + (core.cdOf c hc).mSlot < ((core.preBs.take (spec.nP + d)).map (·.2.2)).length := by
    rw [List.length_map, List.length_take, core.hPreLenEq]; omega
  have hmem0 := spineFit_getElem_mem hPreFit (spec.nP + (core.cdOf c hc).mSlot) hidxLt (by omega)
  have hElemMot : (((core.preBs.take (spec.nP + d)).map (·.2.2))[spec.nP + (core.cdOf c hc).mSlot]'hidxLt) = motA := by
    refine Option.some.inj ((List.getElem?_eq_getElem hidxLt).symm.trans ?_)
    rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), hmotGet]; rfl
  rw [hElemMot] at hmem0
  have hsplit : preVals.take (spec.nP + (core.cdOf c hc).mSlot) =
      preVals.take spec.nP ++ (preVals.drop spec.nP).take (core.cdOf c hc).mSlot := by
    rw [← List.take_append_drop spec.nP (preVals.take (spec.nP + (core.cdOf c hc).mSlot)),
      List.take_take, show min spec.nP (spec.nP + (core.cdOf c hc).mSlot) = spec.nP by omega,
      List.drop_take, Nat.add_sub_cancel_left]
  have hslotLen : ((preVals.drop spec.nP).take (core.cdOf c hc).mSlot).length = (core.cdOf c hc).mSlot := by
    rw [List.length_take, List.length_drop, hpreValsLen]; omega
  rw [hsplit, consList_append] at hmem0
  have hsem := (hmotSem ρ (preVals.take spec.nP) ((preVals.drop spec.nP).take (core.cdOf c hc).mSlot) hpFit hslotLen).2
  rw [hsem] at hmem0
  have hvalEq : (preVals.drop spec.nP).getD (core.cdOf c hc).mSlot pt =
      preVals[spec.nP + (core.cdOf c hc).mSlot]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]; rfl
  refine ⟨hpFit, ?_⟩
  simpa only [hvalEq] using hmem0

/-- Step 6c: Applying a motive value to fitting indices and major is `WellDenotedV` and in `univ ℓ`. -/
private theorem prefix_motAppInfo {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (core : PrefixSlotsCore u h φ rb)
    (c : Nat) (hc : c < w.g.cls.length) (ρ : Nat → V) (pVals : List V) (motVal : V)
    (σ : Nat → V) (motTm : AnnotTerm) (idxArgs : List AnnotTerm) (majTm : AnnotTerm)
    (is : List V) (majVal : V)
    (hmotMem :
      let cd := core.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      motVal ∈ˢ piTeleR 1 (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun js =>
        piR 1 (app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) js)) fun _ =>
          (univ (w.g.elim.eval φ) : V)))
    (hmotTmWd : WellDenotedV V σ motTm) (hmotTmVal : interp V σ motTm = motVal)
    (hidxLen : idxArgs.length = (core.cdOf c hc).ci.nIdx)
    (hidxWd : ∀ a ∈ idxArgs, WellDenotedV V σ a)
    (hidxVal : idxArgs.map (interp V σ) = is)
    (hisFit : SpineFit (consList pVals ρ) ((core.cdOf c hc).idxBs.map (·.2.2)) is)
    (hmajWd : WellDenotedV V σ majTm) (hmajVal : interp V σ majTm = majVal)
    (hmajMem :
      let cd := core.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      majVal ∈ˢ app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is)) :
    WellDenotedV V σ (AnnotTerm.mkAppN motTm (idxArgs ++ [majTm])) ∧
    interp V σ (AnnotTerm.mkAppN motTm (idxArgs ++ [majTm])) ∈ˢ (univ (w.g.elim.eval φ) : V) := by
  let cd := core.cdOf c hc
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  let psC := cd.dsAs.map (interp V (consList pVals ρ))
  let ℓ := w.g.elim.eval φ
  have hgo : ∀ (es : List AnnotTerm) (pre : List V) (fTm : AnnotTerm) (fVal : V)
      (args : List AnnotTerm) (js : List V) (B : List V → V),
      fVal ∈ˢ piTeleR 1 (teleOfFields (consList pre (consList pVals ρ)) es) B →
        WellDenotedV V σ fTm → interp V σ fTm = fVal →
        args.length = es.length → (∀ a ∈ args, WellDenotedV V σ a) → args.map (interp V σ) = js →
        SpineFit (consList pre (consList pVals ρ)) es js →
        WellDenotedV V σ (AnnotTerm.mkAppN fTm args) ∧
        interp V σ (AnnotTerm.mkAppN fTm args) ∈ˢ B js := by
      intro es
      induction es with
      | nil =>
        intro pre fTm fVal args js B hf hfw hfv hlen _ hval hsp
        cases args with
        | nil =>
          simp only [List.map_nil] at hval; subst hval
          exact ⟨hfw, hfv ▸ hf⟩
        | cons _ _ => simp at hlen
      | cons e es ih =>
        intro pre fTm fVal args js B hf hfw hfv hlen haw hval hsp
        cases args with
        | nil => simp at hlen
        | cons a args =>
          cases js with
          | nil => simp at hval
          | cons j js =>
            simp only [List.map_cons, List.cons.injEq] at hval
            obtain ⟨haVal, hargsVal⟩ := hval
            simp only [teleOfFields, piTeleR_cons, piR_pos Nat.one_ne_zero] at hf
            have haWd : WellDenotedV V σ a := haw a (.head _)
            have hjMem : j ∈ˢ interp V (consList pre (consList pVals ρ)) e := hsp.1
            have hfaWd : WellDenotedV V σ (.app fTm a) := by
              refine ⟨?_, ?_⟩
              · rw [WellDenoted_app]
                exact ⟨hfw.1, haWd.1, 1, interp V (consList pre (consList pVals ρ)) e,
                  fun x => piTeleR 1 (teleOfFields (cons x (consList pre (consList pVals ρ))) es) (fun ks => B (x :: ks)),
                  by rw [hfv, piR_pos Nat.one_ne_zero]; exact hf, haVal ▸ hjMem,
                  fun h0 => absurd h0 Nat.one_ne_zero⟩
              · rw [AnnotValid_app]; exact ⟨hfw.2, haWd.2⟩
            have hfaMem : app fVal j ∈ˢ
                piTeleR 1 (teleOfFields (consList (pre ++ [j]) (consList pVals ρ)) es) (fun ks => B (j :: ks)) := by
              simpa [consList_append, consList] using app_mem_of_mem_piSet hf hjMem
            have hnext := ih (pre ++ [j]) (.app fTm a) (app fVal j) args js (fun ks => B (j :: ks))
              hfaMem hfaWd (by rw [interp_app, hfv, haVal])
              (by simpa using hlen) (fun b hb => haw b (.tail _ hb)) hargsVal
              (by simpa [consList_append, consList] using hsp.2)
            exact hnext
  obtain ⟨hidxAppWd, hidxAppMem⟩ := hgo (cd.idxBs.map (·.2.2)) [] motTm motVal idxArgs is _
    (by simpa [consList] using hmotMem) hmotTmWd hmotTmVal (by rw [List.length_map, cd.hIdxLen]; exact hidxLen)
    hidxWd hidxVal (by simpa [consList] using hisFit)
  rw [AnnotTerm.mkAppN_append, AnnotTerm.mkAppN_cons, AnnotTerm.mkAppN_nil]
  rw [piR_pos Nat.one_ne_zero] at hidxAppMem
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [WellDenoted_app]
    exact ⟨hidxAppWd.1, hmajWd.1, 1,
      app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is),
      fun _ => (univ ℓ : V),
      by rw [piR_pos Nat.one_ne_zero]; exact hidxAppMem,
      hmajVal ▸ hmajMem, fun h0 => absurd h0 Nat.one_ne_zero⟩
  · rw [AnnotValid_app]; exact ⟨hidxAppWd.2, hmajWd.2⟩
  · rw [interp_app, hmajVal]
    exact app_mem_of_mem_piSet hidxAppMem hmajMem

/-- Step 7: Semantic characterization of minor slot `(c, j)`. -/
private theorem prefix_minSlot {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (core : PrefixSlotsCore u h φ rb)
    (c : Nat) (hc : c < w.g.cls.length) (j : Nat) (hj : j < (w.g.ctors.getD c []).length) :
    let cd := core.cdOf c hc
    let ctd := core.ctdOf c hc j hj
    let s := core.minSlotOf c hc j hj
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
    let ℓ := w.g.elim.eval φ
    let recs := (List.range ctd.x.nF).filterMap fun i =>
      match ctd.x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    ∃ minA, core.preBs[spec.nP + s]? = some (0, bit, minA) ∧
      ∀ (ρ : Nat → V) (preVals : List V),
        SpineFit ρ ((core.preBs.take (spec.nP + s)).map (·.2.2)) preVals →
        let pVals := preVals.take spec.nP
        let slotVs := preVals.drop spec.nP
        let σB := consList pVals ρ
        WellDenotedV V (consList preVals ρ) minA ∧
        interp V (consList preVals ρ) minA =
          piTeleR ℓ (teleOfFields σB (ctd.fBs.map (·.2.2))) (fun fs =>
            let recTys : List V := recs.map fun (i, t, tl) =>
              if hRec : i < ctd.x.nF ∧ t < w.g.cls.length ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
                let rfs := core.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
                let cdT := core.cdOf t hRec.2.1
                let motT := slotVs.getD cdT.mSlot pt
                piTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) (fun xs =>
                  appList motT
                    (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
                      [appList (fs.getD i pt) xs]))
              else pt
            recTys.foldr (fun A acc => piR ℓ A fun _ => acc)
              (appList (slotVs.getD cd.mSlot pt)
                (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψ cd.mc j fs]))) := by
  let m := u.mp.base2
  let K := w.g.cls.length
  let ℓ := w.g.elim.eval φ
  let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
  have hbitIff : bit = 0 ↔ ℓ = 0 := pwBit_zeronessOf φ w.g.elim
  let cd := core.cdOf c hc
  let ctd := core.ctdOf c hc j hj
  let s := core.minSlotOf c hc j hj
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  let recs := (List.range ctd.x.nF).filterMap fun i =>
    match ctd.x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  have hs : s < w.g.slots.length := (core.hMinSlotSpec c hc j hj).1
  obtain ⟨ihBs, hihBsLen, hihSpec, hminGet⟩ := core.hSlotMin c hc j hj
  let fBsS := ctd.fBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN s p.2)
  let conclMin := AnnotTerm.mkAppN
    (.bvar (spec.nP + s + ctd.x.nF + recs.length - 1 - (spec.nP + cd.mSlot)))
    ((ctd.resIdxAs.map (·.liftN s ctd.x.nF)).map (·.liftN recs.length 0) ++
      [AnnotTerm.mkAppN (m.acval ctd.x.cv.name ψ)
        (cd.dsAs.map (·.liftN (s + (ctd.x.nF + recs.length)) 0) ++
          (List.range ctd.x.nF).map fun i => AnnotTerm.bvar (ctd.x.nF + recs.length - 1 - i))])
  let minA := mkPisAV (fBsS ++ ihBs) conclMin
  refine ⟨minA, hminGet, fun ρ preVals hPreFit => ?_⟩
  let pVals := preVals.take spec.nP
  let slotVs := preVals.drop spec.nP
  let psC := cd.dsAs.map (interp V (consList pVals ρ))
  let σB := consList pVals ρ
  let σS := consList preVals ρ
  have hpreValsLen : preVals.length = spec.nP + s := by
    rw [hPreFit.length_eq, List.length_map, List.length_take, core.hPreLenEq]; omega
  have hslotVsLen : slotVs.length = s := by simp [slotVs, hpreValsLen]
  have hσSEq : σS = consList slotVs σB := by
    dsimp only [σS, σB, pVals, slotVs]
    rw [← consList_append, List.take_append_drop]
  have hmsCLt : cd.mSlot < s := (core.hMinSlotSpec c hc j hj).2.2.1
  obtain ⟨hpFit, hmotCMem⟩ := prefix_motValMem u h φ rb core s ρ preVals hPreFit (Nat.le_of_lt hs) c hc hmsCLt
  -- `SpineFit` correspondence for `fBsS` vs `ctd.fBs`
  have hSpFbsS : ∀ (k : Nat) (fs : List V),
      SpineFit σS ((fBsS.take k).map (·.2.2)) fs ↔
        SpineFit σB ((ctd.fBs.take k).map (·.2.2)) fs := by
    have go : ∀ (es : List (Nat × Nat × AnnotTerm)) (pre : List V) (fs : List V),
        SpineFit (consList pre σS)
          (((es.zipIdx pre.length).map fun p => (0, bit, p.1.2.2.liftN s p.2)).map (·.2.2)) fs ↔
        SpineFit (consList pre σB) (es.map (·.2.2)) fs := by
      intro es
      induction es with
      | nil => intro _ fs; cases fs <;> exact Iff.rfl
      | cons e es ih =>
        intro pre fs
        cases fs with
        | nil => exact Iff.rfl
        | cons y fs =>
          simp only [List.zipIdx_cons, List.map_cons, SpineFit]
          have hdomEq : interp V (consList pre σS) (e.2.2.liftN s pre.length) =
              interp V (consList pre σB) e.2.2 := by
            rw [hσSEq, ← hslotVsLen]; exact interp_liftN_consList_skip pre slotVs σB e.2.2
          rw [hdomEq]
          refine and_congr_right fun _ => ?_
          have hnext := ih (pre ++ [y]) fs
          have hlenP : (pre ++ [y]).length = pre.length + 1 := by simp
          rw [hlenP] at hnext
          simpa [consList_append, consList] using hnext
    intro k fs
    have htake : fBsS.take k = (ctd.fBs.take k).zipIdx.map fun p => (0, bit, p.1.2.2.liftN s p.2) := by
      dsimp only [fBsS]; rw [← List.map_take, take_zipIdx]
    rw [htake]; simpa [consList] using go (ctd.fBs.take k) [] fs
  have hSpFbsFull : ∀ fs : List V,
      SpineFit σS (fBsS.map (·.2.2)) fs ↔ SpineFit σB (ctd.fBs.map (·.2.2)) fs := by
    intro fs
    have := hSpFbsS ctd.fBs.length fs
    rwa [List.take_of_length_le (by simp [fBsS]), List.take_of_length_le (Nat.le_refl _)] at this
  have hRecValid : ∀ {rec : Nat × Nat × Nat}, rec ∈ recs →
      rec.1 < ctd.x.nF ∧ rec.2.1 < K ∧ ctd.x.kinds[rec.1]? = some (ClassField.recursive rec.2.1 rec.2.2) := by
    intro rec hrec
    obtain ⟨i, hiR, hfm⟩ := List.mem_filterMap.mp hrec
    have hi : i < ctd.x.nF := List.mem_range.mp hiR
    have hki : ctd.x.kinds[i]? = some (ctd.x.kinds[i]'(by rw [ctd.hRecChecked.1]; exact hi)) :=
      List.getElem?_eq_getElem (by rw [ctd.hRecChecked.1]; exact hi)
    have hkd : ctd.x.kinds.getD i ClassField.ordinary = ctd.x.kinds[i]'(by rw [ctd.hRecChecked.1]; exact hi) := by
      rw [List.getD_eq_getElem?_getD, hki]; rfl
    rw [hkd] at hfm
    cases hval : ctd.x.kinds[i]'(by rw [ctd.hRecChecked.1]; exact hi) with
    | ordinary => rw [hval] at hfm; simp at hfm
    | recursive t tl =>
      rw [hval] at hfm
      simp only [Option.some.injEq] at hfm; subst hfm
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hfieldsAll⟩ := ctd.hRecChecked
      have hfields := hfieldsAll i hi
      rw [hkd, hval] at hfields
      exact ⟨hi, hfields.1, hval ▸ hki⟩
  -- Semantic facts for each `ihBs[l]` at `consList ihVs (consList fs σS)`
  have hIhInfo : ∀ (l : Nat) (rec : Nat × Nat × Nat) (ihB : Nat × Nat × AnnotTerm),
      (hrec : recs[l]? = some rec) → ihBs[l]? = some ihB →
      ∀ (fs ihVs : List V), SpineFit σB (ctd.fBs.map (·.2.2)) fs → ihVs.length = l →
      let hRec := hRecValid (List.mem_of_getElem? hrec)
      let rfs := core.rfsOf c hc j hj rec.1 rec.2.1 rec.2.2 hRec.1 hRec.2.1 hRec.2.2
      let cdT := core.cdOf rec.2.1 hRec.2.1
      ihB.2.1 = bit ∧
      WellDenotedV V (consList ihVs (consList fs σS)) ihB.2.2 ∧
      interp V (consList ihVs (consList fs σS)) ihB.2.2 =
        piTeleR ℓ (teleOfFields (consList (fs.take rec.1) σB) (rfs.xBs0.map (·.2.2))) (fun xs =>
          appList (slotVs.getD cdT.mSlot pt)
            (rfs.idxAs0.map (interp V (consList xs (consList (fs.take rec.1) σB))) ++
              [appList (fs.getD rec.1 pt) xs])) := by
    intro l rec ihB hrec hih fs ihVs hFsFit hihLen
    have hRec := hRecValid (List.mem_of_getElem? hrec)
    let rfs := core.rfsOf c hc j hj rec.1 rec.2.1 rec.2.2 hRec.1 hRec.2.1 hRec.2.2
    let cdT := core.cdOf rec.2.1 hRec.2.1
    let ψT := Level.substFn φ cdT.cvC.levelParams cdT.ci.lvls
    have hihEq := hihSpec l rec ihB hrec hih hRec.1 hRec.2.1 hRec.2.2
    have hmsTLt : cdT.mSlot < s := (core.hMinSlotSpec c hc j hj).2.2.2.1 rec.1 rec.2.1 rec.2.2 hRec.2.2 hRec.2.1
    have hmotTMem := (prefix_motValMem u h φ rb core s ρ preVals hPreFit (Nat.le_of_lt hs) rec.2.1 hRec.2.1 hmsTLt).2
    have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
    have hfsTakeFit : SpineFit σB ((ctd.fBs.take rec.1).map (·.2.2)) (fs.take rec.1) := by
      have := spineFit_take (i := rec.1) hFsFit (by rw [List.length_map, ctd.hfBsLen]; exact Nat.le_of_lt hRec.1)
      rwa [← List.map_take] at this
    have hfsTakeLen : (fs.take rec.1).length = rec.1 := by
      rw [List.length_take, hfsLen, Nat.min_eq_left (Nat.le_of_lt hRec.1)]
    have hfsDropLen : (fs.drop rec.1).length = ctd.x.nF - rec.1 := by simp [hfsLen]
    obtain ⟨hTargWd, hTargEq⟩ := rfs.hFieldSem ρ pVals hpFit (fs.take rec.1) hfsTakeFit
    let σF := consList (fs.take rec.1) σB
    let σIh := consList ihVs (consList fs σS)
    have hshift2 : ∀ (pre : List V),
        shiftE s (rec.1 + pre.length) (shiftE (ctd.x.nF - rec.1 + l) pre.length (consList pre σIh)) =
          consList pre σF := by
      intro pre
      have h1 : consList pre σIh =
          consList pre (consList (fs.drop rec.1 ++ ihVs) (consList (fs.take rec.1) (consList slotVs σB))) := by
        dsimp only [σIh]
        rw [hσSEq, consList_append, ← consList_append (fs.take rec.1) (fs.drop rec.1), List.take_append_drop]
      have hlen1 : (fs.drop rec.1 ++ ihVs).length = ctd.x.nF - rec.1 + l := by
        simp [hfsDropLen, hihLen]
      rw [h1, ← hlen1, shiftE_consList_skip, ← consList_append (fs.take rec.1) pre]
      have hlen2 : (fs.take rec.1 ++ pre).length = rec.1 + pre.length := by simp [hfsTakeLen]
      rw [← hlen2, ← hslotVsLen, shiftE_consList_skip, consList_append]
    let xBsI := rfs.xBs0.zipIdx.map fun p =>
      (0, bit, (p.1.2.2.liftN s (rec.1 + p.2)).liftN (ctd.x.nF - rec.1 + l) p.2)
    let bodyI := AnnotTerm.mkAppN
      (.bvar (spec.nP + s + ctd.x.nF + l + rec.2.2 - 1 - (spec.nP + cdT.mSlot)))
      (rfs.idxAs0.map (fun a => (a.liftN s (rec.1 + rec.2.2)).liftN (ctd.x.nF - rec.1 + l) rec.2.2) ++
        [AnnotTerm.mkAppN (.bvar (ctd.x.nF - 1 - rec.1 + l + rec.2.2))
          ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))])
    have hSpXsI : ∀ (k : Nat) (xs : List V),
        SpineFit σIh ((xBsI.take k).map (·.2.2)) xs ↔
          SpineFit σF ((rfs.xBs0.take k).map (·.2.2)) xs := by
      have go : ∀ (es : List (Nat × Nat × AnnotTerm)) (pre : List V) (xs : List V),
          SpineFit (consList pre σIh)
            (((es.zipIdx pre.length).map fun p =>
              (0, bit, (p.1.2.2.liftN s (rec.1 + p.2)).liftN (ctd.x.nF - rec.1 + l) p.2)).map (·.2.2)) xs ↔
          SpineFit (consList pre σF) (es.map (·.2.2)) xs := by
        intro es
        induction es with
        | nil => intro _ xs; cases xs <;> exact Iff.rfl
        | cons e es ih =>
          intro pre xs
          cases xs with
          | nil => exact Iff.rfl
          | cons x xs =>
            simp only [List.zipIdx_cons, List.map_cons, SpineFit]
            have hdomEq : interp V (consList pre σIh)
                ((e.2.2.liftN s (rec.1 + pre.length)).liftN (ctd.x.nF - rec.1 + l) pre.length) =
                interp V (consList pre σF) e.2.2 := by
              rw [interp_liftN, interp_liftN, hshift2 pre]
            rw [hdomEq]
            refine and_congr_right fun _ => ?_
            have hnext := ih (pre ++ [x]) xs
            have hlenP : (pre ++ [x]).length = pre.length + 1 := by simp
            rw [hlenP] at hnext
            simpa [consList_append, consList] using hnext
      intro k xs
      have htake : xBsI.take k = (rfs.xBs0.take k).zipIdx.map fun p =>
          (0, bit, (p.1.2.2.liftN s (rec.1 + p.2)).liftN (ctd.x.nF - rec.1 + l) p.2) := by
        dsimp only [xBsI]; rw [← List.map_take, take_zipIdx]
      rw [htake]; simpa [consList] using go (rfs.xBs0.take k) [] xs
    have hSpXsFull : ∀ xs : List V,
        SpineFit σIh (xBsI.map (·.2.2)) xs ↔ SpineFit σF (rfs.xBs0.map (·.2.2)) xs := by
      intro xs
      have := hSpXsI rfs.xBs0.length xs
      rwa [List.take_of_length_le (by simp [xBsI]), List.take_of_length_le (Nat.le_refl _)] at this
    have hBodyInfo : ∀ xs : List V, SpineFit σF (rfs.xBs0.map (·.2.2)) xs →
        WellDenotedV V (consList xs σIh) bodyI ∧
        interp V (consList xs σIh) bodyI ∈ˢ (univ ℓ : V) ∧
        interp V (consList xs σIh) bodyI =
          appList (slotVs.getD cdT.mSlot pt)
            (rfs.idxAs0.map (interp V (consList xs σF)) ++ [appList (fs.getD rec.1 pt) xs]) := by
      intro xs hxs
      have hxsLen : xs.length = rec.2.2 := by rw [hxs.length_eq, List.length_map, rfs.hxBsLen]
      have hfMem : fs.getD rec.1 pt ∈ˢ
          interp V σF (mkPisAV rfs.xBs0 (AnnotTerm.mkAppN (m.acval cdT.ci.ind ψT)
            (cdT.dsAs.map (·.liftN (rec.1 + rec.2.2) 0) ++ rfs.idxAs0))) := by
        rw [← hTargEq]
        have h1 := spineFit_getElem_mem hFsFit rec.1
          (by rw [List.length_map, ctd.hfBsLen]; exact hRec.1) (by omega)
        have hqF : ctd.fBs[rec.1]? = some (ctd.fBs[rec.1]'(by rw [ctd.hfBsLen]; exact hRec.1)) :=
          List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; exact hRec.1)
        have hElemF : ((ctd.fBs.map (·.2.2))[rec.1]'(by rw [List.length_map, ctd.hfBsLen]; exact hRec.1)) =
            (ctd.fBs.getD rec.1 default).2.2 := by
          rw [List.getElem_map, List.getD_eq_getElem?_getD, hqF]; rfl
        rw [hElemF] at h1
        have hfsEq : fs.getD rec.1 pt = fs[rec.1]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rwa [hfsEq]
      have hLeafWd : WellDenotedV V (consList xs σF)
          (AnnotTerm.mkAppN (m.acval cdT.ci.ind ψT)
            (cdT.dsAs.map (·.liftN (rec.1 + rec.2.2) 0) ++ rfs.idxAs0)) :=
        (wellDenotedV_mkPisAV_elim hTargWd).2.1 xs hxs
      have hIdxAs0Wd : ∀ a ∈ rfs.idxAs0, WellDenotedV V (consList xs σF) a :=
        fun a ha => wellDenotedV_mkAppN_args hLeafWd a (List.mem_append_right _ ha)
      let isT := rfs.idxAs0.map (interp V (consList xs σF))
      let psCT := cdT.dsAs.map (interp V (consList pVals ρ))
      have hdsTLen : cdT.dsAs.length = cdT.ci.nPc := by
        rw [← denoteMetaSpine_length_eq cdT.hDsSp, cdT.hDsLen]
      have hidxAs0Len' : rfs.idxAs0.length = cdT.ci.nIdx := rfs.hidxAsLen
      have hLeafArgsVal : (cdT.dsAs.map (·.liftN (rec.1 + rec.2.2) 0) ++ rfs.idxAs0).map
          (interp V (consList xs σF)) = psCT ++ isT := by
        rw [List.map_append, List.map_map]
        congr 1
        apply List.map_congr_left
        intro d _
        have hconsF : consList xs σF = consList (fs.take rec.1 ++ xs) (consList pVals ρ) := by
          dsimp only [σF, σB]; rw [consList_append]
        have hlenF : (fs.take rec.1 ++ xs).length = rec.1 + rec.2.2 := by simp [hfsTakeLen, hxsLen]
        simp only [Function.comp_apply, hconsF, ← hlenF, interp_liftN, shiftE_consList]
      have hisTFit : SpineFit (consList pVals ρ) (cdT.idxBs.map (·.2.2)) isT := by
        have hIndEq : interp V (consList xs σF) (m.acval cdT.ci.ind ψT) =
            interp V ρ (m.acval cdT.ci.ind ψT) :=
          interp_congr_bvarsBelow (pre := []) (m.acval_erase _ _ ▸ m.cval_closed _ _)
        by_cases htk : rec.2.1 < spec.members.length
        · obtain ⟨mem, _, ci0, hmem0, _, hci0, _, hind0, _, _, hnPc0, hnIdx0, _, _⟩ :=
            h.member_classes rec.2.1 htk
          rw [cdT.hci] at hci0; cases hci0
          obtain ⟨hD0, hmc0, hψ0, hdsId⟩ := cdT.hRoot htk
          obtain ⟨mem', _, abSyn, hmem', _, _, _, habSynLen, habSynPos, _, _, hmemAc, _, hsynDrop⟩ :=
            rb.synOk rec.2.1 htk
          rw [hmem0] at hmem'; cases hmem'
          have hmemT : interp V (consList xs σF) (m.acval cdT.ci.ind ψT) ∈ˢ
              interp V ρ (mkPisAV abSyn (.sort (spec.resSort.eval φ))) := by
            have hψ0' : ψT = φ := hψ0
            rw [hIndEq, hind0, hψ0']; exact hmemAc ρ
          have hspAll := spineFit_of_wellDenoted_mkAppN_pi_gen (σ := ρ) (ab := abSyn)
            (ret := .sort (spec.resSort.eval φ))
            (by rw [List.length_append, List.length_map, hdsTLen, hidxAs0Len', habSynLen, hnPc0, hnIdx0])
            habSynPos hLeafWd.1 hmemT
          rw [hLeafArgsVal, ← List.take_append_drop spec.nP abSyn, List.map_append] at hspAll
          have hspSplit := (spineFit_append_iff
            (by rw [List.length_map, List.length_map, List.length_take, habSynLen, hdsTLen, hnPc0]; omega)).mp hspAll
          have hpValsLen : pVals.length = spec.nP := by
            rw [hpFit.length_eq, rb.hParamAsLen]
          have hpsCTEq : psCT = pVals := hdsId ρ pVals hpValsLen
          have hpFitD0 : SpineFit ρ (rb.D₀.params φ) pVals := (rb.hParamFit ρ pVals).mp hpFit
          have hisD0 : SpineFit (consList pVals ρ) (rb.D₀.ids rec.2.1 φ) isT :=
            ((hsynDrop ρ pVals hpFitD0).1 isT).mp (hpsCTEq ▸ hspSplit.2)
          refine ((cdT.hIdxOk ρ pVals hpFit).2.1 isT).mpr ?_
          rw [show cdT.dsAs.map (interp V (consList pVals ρ)) = pVals from hpsCTEq,
            hD0, hmc0, hψ0]; exact hisD0
        · obtain ⟨cvT, capsT, hfT, habT⟩ := cdT.hReads cdT.mc cdT.hmc
          rw [cdT.hInd, cdT.hFind] at hfT; cases hfT
          obtain ⟨taT, abT, htaT, hteqT, hmapT, hposT, _⟩ := habT ψT
          have hIdsTLen : (cdT.D.ids cdT.mc ψT).length = cdT.ci.nIdx := (cdT.hAux (by omega)).1.symm
          have hDparTLen : (cdT.D.params ψT).length = cdT.ci.nPc := by
            rw [← (cdT.hDsFit ρ pVals hpFit).2.length_eq, List.length_map, hdsTLen]
          have hparsTLen : (cdT.D.pars cdT.mc ψT).length = cdT.ci.nPc := by
            rw [cdT.hClause.parsLen cdT.mc cdT.hmc ψT, hDparTLen]
          have habTLen : abT.length = cdT.ci.nPc + cdT.ci.nIdx := by
            have := congrArg List.length hmapT; simpa [hparsTLen, hIdsTLen] using this
          have hmemT : interp V (consList xs σF) (m.acval cdT.ci.ind ψT) ∈ˢ
              interp V ρ (mkPisAV abT (.sort (cdT.D.w ψT))) := by
            rw [hIndEq, ← hteqT ρ]
            have hmemC := u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem cdT.hFind) ψT taT htaT ρ
            have hnm : (ConstantInfo.indInfo cdT.cvC cdT.capsC).name = cdT.ci.ind :=
              Ix.Kernel.Semantics.Env.find?_name cdT.hFind
            rwa [← hnm]
          have hspAll := spineFit_of_wellDenoted_mkAppN_pi_gen (σ := ρ) (ab := abT)
            (ret := .sort (cdT.D.w ψT))
            (by rw [List.length_append, List.length_map, hdsTLen, hidxAs0Len', habTLen]) hposT hLeafWd.1 hmemT
          rw [hLeafArgsVal, hmapT] at hspAll
          have hspSplit := (spineFit_append_iff (by simp [psCT, hdsTLen, hparsTLen])).mp hspAll
          exact ((cdT.hIdxOk ρ pVals hpFit).2.1 isT).mpr hspSplit.2
      let fAppTm := AnnotTerm.mkAppN (.bvar (ctd.x.nF - 1 - rec.1 + l + rec.2.2))
        ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))
      have hFvarVal : interp V (consList xs σIh) (.bvar (ctd.x.nF - 1 - rec.1 + l + rec.2.2)) =
          fs.getD rec.1 pt := by
        have hconsAll : consList xs σIh = consList (fs ++ ihVs ++ xs) σS := by
          dsimp only [σIh]; rw [consList_append, consList_append]
        rw [interp_bvar, hconsAll]
        have h1 := consList_getElem (fs ++ ihVs ++ xs) σS rec.1 (by simp [hfsLen]; omega)
        have hidxEq : (fs ++ ihVs ++ xs).length - 1 - rec.1 = ctd.x.nF - 1 - rec.1 + l + rec.2.2 := by
          simp [hfsLen, hihLen, hxsLen]; omega
        rw [hidxEq] at h1
        rw [h1, List.getElem_append_left (by simp [hfsLen]; omega),
          List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]; rfl
      have hXvarsVal : ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k)).map
          (interp V (consList xs σIh)) = xs := by
        rw [List.map_map]
        refine List.ext_getElem (by simp [hxsLen]) fun q hq1 hq2 => ?_
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply, interp_bvar]
        have h1 := consList_getElem xs σIh q (by omega)
        rwa [hxsLen] at h1
      have hfAppRes := wellDenotedV_mkAppN_of_mkPisAV_gen
        (ab := rfs.xBs0)
        (B := AnnotTerm.mkAppN (m.acval cdT.ci.ind ψT)
          (cdT.dsAs.map (·.liftN (rec.1 + rec.2.2) 0) ++ rfs.idxAs0))
        (τ := consList xs σIh) (ρ := σF)
        (f := .bvar (ctd.x.nF - 1 - rec.1 + l + rec.2.2))
        (args := (List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))
        (by simp [rfs.hxBsLen]) hTargWd ⟨trivial, trivial⟩ (hFvarVal.symm ▸ hfMem)
        (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact ⟨trivial, trivial⟩)
        (hXvarsVal.symm ▸ hxs)
      have hLeafValEq : interp V (consList xs σF)
          (AnnotTerm.mkAppN (m.acval cdT.ci.ind ψT)
            (cdT.dsAs.map (·.liftN (rec.1 + rec.2.2) 0) ++ rfs.idxAs0)) =
          app (cdT.D.carrier ψT (consList psCT ρ) cdT.mc) (tupW (cdT.D.u cdT.mc ψT) isT) := by
        have hconsF : consList xs σF = consList (fs.take rec.1 ++ xs) (consList pVals ρ) := by
          dsimp only [σF, σB]; rw [consList_append]
        have hlenF : (fs.take rec.1 ++ xs).length = rec.1 + rec.2.2 := by simp [hfsTakeLen, hxsLen]
        have hres := ind_app_wd_of_classDatum u h φ rb cdT (extra := fs.take rec.1 ++ xs)
          (idxArgs := rfs.idxAs0) hpFit hisTFit hidxAs0Len'
          (fun a ha => by rw [← hconsF]; exact hIdxAs0Wd a ha) (by rw [← hconsF])
        have hres2 := hres.2
        rwa [← hconsF, hlenF] at hres2
      have hFAppVal : interp V (consList xs σIh) fAppTm = appList (fs.getD rec.1 pt) xs := by
        dsimp only [fAppTm]; rw [interp_mkAppN, ← List.foldl_map, hFvarVal, hXvarsVal]; rfl
      have hFAppMem : appList (fs.getD rec.1 pt) xs ∈ˢ
          app (cdT.D.carrier ψT (consList psCT ρ) cdT.mc) (tupW (cdT.D.u cdT.mc ψT) isT) := by
        rw [← hFAppVal, ← hLeafValEq]; simpa [hXvarsVal] using hfAppRes.2
      have hMotVarVal : interp V (consList xs σIh)
          (.bvar (spec.nP + s + ctd.x.nF + l + rec.2.2 - 1 - (spec.nP + cdT.mSlot))) =
          slotVs.getD cdT.mSlot pt := by
        have hconsAll : consList xs σIh = consList (slotVs ++ fs ++ ihVs ++ xs) σB := by
          dsimp only [σIh]; rw [hσSEq, consList_append, consList_append, consList_append]
        rw [interp_bvar, hconsAll]
        have h1 := consList_getElem (slotVs ++ fs ++ ihVs ++ xs) σB cdT.mSlot (by simp [hslotVsLen]; omega)
        have hidxEq : (slotVs ++ fs ++ ihVs ++ xs).length - 1 - cdT.mSlot =
            spec.nP + s + ctd.x.nF + l + rec.2.2 - 1 - (spec.nP + cdT.mSlot) := by
          simp [hslotVsLen, hfsLen, hihLen, hxsLen]; omega
        rw [hidxEq] at h1
        rw [h1, List.getElem_append_left (by simp [hslotVsLen]; omega),
          List.getElem_append_left (by simp [hslotVsLen]; omega),
          List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]; rfl
      let idxArgsI := rfs.idxAs0.map (fun a => (a.liftN s (rec.1 + rec.2.2)).liftN (ctd.x.nF - rec.1 + l) rec.2.2)
      have hIdxArgsIWd : ∀ a ∈ idxArgsI, WellDenotedV V (consList xs σIh) a := by
        intro a ha
        obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
        have hsh := hshift2 xs
        rw [hxsLen] at hsh
        simp only [WellDenotedV, WellDenoted_liftN, AnnotValid_liftN, hsh]
        exact hIdxAs0Wd a0 ha0
      have hIdxArgsIVal : idxArgsI.map (interp V (consList xs σIh)) = isT := by
        dsimp only [idxArgsI, isT]
        rw [List.map_map]
        apply List.map_congr_left
        intro a0 _
        have hsh := hshift2 xs
        rw [hxsLen] at hsh
        simp only [Function.comp_apply, interp_liftN, hsh]
      have hAppMot := prefix_motAppInfo u h φ rb core rec.2.1 hRec.2.1 ρ pVals (slotVs.getD cdT.mSlot pt)
        (consList xs σIh)
        (.bvar (spec.nP + s + ctd.x.nF + l + rec.2.2 - 1 - (spec.nP + cdT.mSlot)))
        idxArgsI fAppTm isT (appList (fs.getD rec.1 pt) xs)
        hmotTMem ⟨trivial, trivial⟩ hMotVarVal
        (by rw [List.length_map, hidxAs0Len']) hIdxArgsIWd hIdxArgsIVal hisTFit
        hfAppRes.1 hFAppVal hFAppMem
      refine ⟨hAppMot.1, hAppMot.2, ?_⟩
      dsimp only [bodyI]
      rw [interp_mkAppN, ← List.foldl_map, List.map_append, List.map_singleton, hMotVarVal, hIdxArgsIVal, hFAppVal]
      rfl
    have hIhWd : WellDenotedV V σIh (mkPisAV xBsI bodyI) := by
      refine wellDenotedV_mkPisAV_uniform_bit hbitIff
        (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl)
        (fun q p hp pre hsp => ?_)
        (fun xs hxs => (hBodyInfo xs ((hSpXsFull xs).mp hxs)).1)
        (fun hℓ0 xs hxs => by
          have := (hBodyInfo xs ((hSpXsFull xs).mp hxs)).2.1
          rwa [hℓ0, univ_zero] at this)
      have hqLt : q < rec.2.2 := by
        have := (List.getElem?_eq_some_iff.mp hp).1; simpa [xBsI, rfs.hxBsLen] using this
      have hq : rfs.xBs0[q]? = some (rfs.xBs0[q]'(by rw [rfs.hxBsLen]; exact hqLt)) :=
        List.getElem?_eq_getElem (by rw [rfs.hxBsLen]; exact hqLt)
      have hpEq : p = (0, bit,
          ((rfs.xBs0[q]'(by rw [rfs.hxBsLen]; exact hqLt)).2.2.liftN s (rec.1 + q)).liftN (ctd.x.nF - rec.1 + l) q) := by
        dsimp only [xBsI] at hp
        rw [List.getElem?_map, List.getElem?_zipIdx, hq] at hp
        simp only [Nat.zero_add, Option.map_some, Option.some.injEq] at hp
        exact hp.symm
      rw [hpEq]
      have hsp' := (hSpXsI q pre).mp hsp
      have hpreLen : pre.length = q := by
        rw [hsp'.length_eq, List.length_map, List.length_take, rfs.hxBsLen]; omega
      have hsh := hshift2 pre
      rw [hpreLen] at hsh
      simp only [WellDenotedV, WellDenoted_liftN, AnnotValid_liftN, hsh]
      exact (wellDenotedV_mkPisAV_elim hTargWd).1 q _ hq pre hsp'
    have hIhVal : interp V σIh (mkPisAV xBsI bodyI) =
        piTeleR ℓ (teleOfFields σF (rfs.xBs0.map (·.2.2))) (fun xs =>
          appList (slotVs.getD cdT.mSlot pt)
            (rfs.idxAs0.map (interp V (consList xs σF)) ++ [appList (fs.getD rec.1 pt) xs])) := by
      rw [← piTeleR_teleOfFields_eq_mkPisAV (ℓ := ℓ) (fun d hd => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hbitIff)]
      have hTeleEq : ∀ (es : List (Nat × Nat × AnnotTerm)) (pre : List V) (B₁ B₂ : List V → V),
          (∀ xs, SpineFit (consList pre σF) (es.map (·.2.2)) xs → B₁ xs = B₂ xs) →
          piTeleR ℓ (teleOfFields (consList pre σIh)
            (((es.zipIdx pre.length).map fun p =>
              (0, bit, (p.1.2.2.liftN s (rec.1 + p.2)).liftN (ctd.x.nF - rec.1 + l) p.2)).map (·.2.2))) B₁ =
          piTeleR ℓ (teleOfFields (consList pre σF) (es.map (·.2.2))) B₂ := by
        intro es
        induction es with
        | nil => intro pre B₁ B₂ hB; exact hB [] trivial
        | cons e es ih =>
          intro pre B₁ B₂ hB
          simp only [List.zipIdx_cons]
          change piR ℓ (interp V (consList pre σIh)
              ((e.2.2.liftN s (rec.1 + pre.length)).liftN (ctd.x.nF - rec.1 + l) pre.length)) _ =
            piR ℓ (interp V (consList pre σF) e.2.2) _
          have hdomEq : interp V (consList pre σIh)
              ((e.2.2.liftN s (rec.1 + pre.length)).liftN (ctd.x.nF - rec.1 + l) pre.length) =
              interp V (consList pre σF) e.2.2 := by
            rw [interp_liftN, interp_liftN, hshift2 pre]
          rw [hdomEq]
          refine piR_congr fun x hx => ?_
          have hnext := ih (pre ++ [x]) (fun xs => B₁ (x :: xs)) (fun xs => B₂ (x :: xs))
            (fun xs hxs => hB (x :: xs) ⟨hx, by simpa [consList_append, consList] using hxs⟩)
          have hlenP : (pre ++ [x]).length = pre.length + 1 := by simp
          rw [hlenP] at hnext
          simpa [consList_append, consList] using hnext
      exact hTeleEq rfs.xBs0 [] _ _ fun xs hxs => (hBodyInfo xs hxs).2.2
    rw [hihEq]
    exact ⟨rfl, hIhWd, hIhVal⟩
  -- Conclusion of `minA` at `consList ihVs (consList fs σS)`
  have hConclInfo : ∀ (fs ihVs : List V), SpineFit σB (ctd.fBs.map (·.2.2)) fs →
      ihVs.length = recs.length →
      WellDenotedV V (consList ihVs (consList fs σS)) conclMin ∧
      interp V (consList ihVs (consList fs σS)) conclMin ∈ˢ (univ ℓ : V) ∧
      interp V (consList ihVs (consList fs σS)) conclMin =
        appList (slotVs.getD cd.mSlot pt)
          (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψ cd.mc j fs]) := by
    intro fs ihVs hFsFit hihLen
    have hfsLen : fs.length = ctd.x.nF := by rw [hFsFit.length_eq, List.length_map, ctd.hfBsLen]
    let τ := consList ihVs (consList fs σS)
    have hτEq : τ = consList (slotVs ++ fs ++ ihVs) σB := by
      dsimp only [τ]; rw [hσSEq, consList_append, consList_append]
    have hτLen : (slotVs ++ fs ++ ihVs).length = s + (ctd.x.nF + recs.length) := by
      simp [hslotVsLen, hfsLen, hihLen]
    have hResArgsWd0 : ∀ a ∈ ctd.resIdxAs, WellDenotedV V (consList fs σB) a := by
      have hwdBody := (wellDenotedV_mkPisAV_elim (ctd.hSem ρ pVals hpFit).1).2.1 fs hFsFit
      exact fun a ha => wellDenotedV_mkAppN_args hwdBody a (List.mem_append_right _ ha)
    have hShiftRes : shiftE s ctd.x.nF (shiftE recs.length 0 τ) = consList fs σB := by
      dsimp only [τ]
      rw [← hihLen, shiftE_consList, hσSEq, ← hfsLen, ← hslotVsLen, shiftE_consList_skip]
    let resIdxArgs := (ctd.resIdxAs.map (·.liftN s ctd.x.nF)).map (·.liftN recs.length 0)
    have hResIdxWd : ∀ a ∈ resIdxArgs, WellDenotedV V τ a := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hb
      simp only [WellDenotedV, WellDenoted_liftN, AnnotValid_liftN, hShiftRes]
      exact hResArgsWd0 a0 ha0
    have hResIdxVal : resIdxArgs.map (interp V τ) = ctd.resIdxAs.map (interp V (consList fs σB)) := by
      dsimp only [resIdxArgs]
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro a0 _
      simp only [Function.comp_apply, interp_liftN, hShiftRes]
    obtain ⟨_, hResFitD, hHF, _⟩ := (ctd.hSem ρ pVals hpFit).2.2.2.1 fs hFsFit
    have hResFitIdx : SpineFit σB (cd.idxBs.map (·.2.2)) (ctd.resIdxAs.map (interp V (consList fs σB))) :=
      ((cd.hIdxOk ρ pVals hpFit).2.1 _).mpr hResFitD
    let fArgsC := (List.range ctd.x.nF).map fun i => AnnotTerm.bvar (ctd.x.nF + recs.length - 1 - i)
    let ctorTm := AnnotTerm.mkAppN (m.acval ctd.x.cv.name ψ)
      (cd.dsAs.map (·.liftN (s + (ctd.x.nF + recs.length)) 0) ++ fArgsC)
    have hfArgsVal : fArgsC.map (interp V τ) = fs := by
      dsimp only [fArgsC]
      rw [List.map_map]
      refine List.ext_getElem (by simp [hfsLen]) fun q hq1 hq2 => ?_
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, interp_bvar, τ]
      have h1 : consList ihVs (consList fs σS) = consList (fs ++ ihVs) σS := by rw [consList_append]
      rw [h1]
      have h2 := consList_getElem (fs ++ ihVs) σS q (by simp [hfsLen]; omega)
      have hidx : (fs ++ ihVs).length - 1 - q = ctd.x.nF + recs.length - 1 - q := by
        simp [hfsLen, hihLen]
      rw [hidx] at h2
      rw [h2, List.getElem_append_left (by omega)]
    have hCtorRes := ctor_app_wd_of_ctorDatum u h φ rb cd ctd (core.hCtorsLen c hc ▸ hj)
      (extra := slotVs ++ fs ++ ihVs) (fArgs := fArgsC)
      hpFit hFsFit (by simp [fArgsC])
      (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact ⟨trivial, trivial⟩)
      (by rw [← hτEq]; exact hfArgsVal)
    have hCtorWd : WellDenotedV V τ ctorTm := by
      have h1 := hCtorRes.1; rwa [← hτEq, hτLen] at h1
    have hCtorVal : interp V τ ctorTm = cd.D.inj ψ cd.mc j fs := by
      have h1 := hCtorRes.2; rwa [← hτEq, hτLen] at h1
    have hInjMem : cd.D.inj ψ cd.mc j fs ∈ˢ
        app (cd.D.carrier ψ (consList psC ρ) cd.mc)
          (tupW (cd.D.u cd.mc ψ) (ctd.resIdxAs.map (interp V (consList fs σB)))) := by
      have hsatP : Sat V (cd.D.params ψ).reverse (consList psC ρ) :=
        sat_reverse_of_spineFit (cd.hDsFit ρ pVals hpFit).2
      have hmcN : cd.mc < cd.D.N := cd.hDwid ▸ cd.hmc
      have htMem : tupW (cd.D.u cd.mc ψ) (ctd.resIdxAs.map (interp V (consList fs σB))) ∈ˢ
          cd.D.idx ψ (consList psC ρ) cd.mc := tupW_mem hResFitD
      rw [← cd.hClause.carrier_eq hsatP hmcN]
      exact (cd.hClause.fibre ψ (consList psC ρ) hsatP _ (lfpTuple_mem _ _ _ _) cd.mc hmcN _ htMem _).mpr
        ⟨j, fs, hHF, rfl⟩
    have hMotVarC : interp V τ (.bvar (spec.nP + s + ctd.x.nF + recs.length - 1 - (spec.nP + cd.mSlot))) =
        slotVs.getD cd.mSlot pt := by
      rw [interp_bvar, hτEq]
      have h1 := consList_getElem (slotVs ++ fs ++ ihVs) σB cd.mSlot (by simp [hslotVsLen]; omega)
      have hidx : (slotVs ++ fs ++ ihVs).length - 1 - cd.mSlot =
          spec.nP + s + ctd.x.nF + recs.length - 1 - (spec.nP + cd.mSlot) := by
        simp [hslotVsLen, hfsLen, hihLen]; omega
      rw [hidx] at h1
      rw [h1, List.getElem_append_left (by simp [hslotVsLen]; omega),
        List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]; rfl
    have hAppMot := prefix_motAppInfo u h φ rb core c hc ρ pVals (slotVs.getD cd.mSlot pt) τ
      (.bvar (spec.nP + s + ctd.x.nF + recs.length - 1 - (spec.nP + cd.mSlot)))
      resIdxArgs ctorTm (ctd.resIdxAs.map (interp V (consList fs σB))) (cd.D.inj ψ cd.mc j fs)
      hmotCMem ⟨trivial, trivial⟩ hMotVarC
      (by simp [resIdxArgs, ctd.hResIdxLen]) hResIdxWd hResIdxVal hResFitIdx
      hCtorWd hCtorVal hInjMem
    refine ⟨hAppMot.1, hAppMot.2, ?_⟩
    dsimp only [conclMin]
    rw [interp_mkAppN, ← List.foldl_map, List.map_append, List.map_singleton, hMotVarC, hResIdxVal, hCtorVal]
    rfl
  -- Assemble `WellDenotedV` and `interp` of `minA`
  have hfBsSLen : fBsS.length = ctd.x.nF := by simp [fBsS, ctd.hfBsLen]
  have hMinAllBit : ∀ p ∈ fBsS ++ ihBs, p.2.1 = bit := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp h2
      have hlR : l < recs.length := hihBsLen ▸ hl
      have hih := hihSpec l (recs[l]'hlR) (ihBs[l]'hl) (List.getElem?_eq_getElem hlR) (List.getElem?_eq_getElem hl)
      have hRec := hRecValid (List.getElem_mem hlR)
      rw [hih hRec.1 hRec.2.1 hRec.2.2]
  have hMinWd : WellDenotedV V σS minA := by
    dsimp only [minA]
    refine wellDenotedV_mkPisAV_uniform_bit hbitIff hMinAllBit
      (fun idx p hp pre hsp => ?_)
      (fun allVs hall => ?_)
      (fun hℓ0 allVs hall => ?_)
    · by_cases hi : idx < ctd.x.nF
      · rw [List.getElem?_append_left (by rw [hfBsSLen]; exact hi)] at hp
        rw [List.take_append_of_le_length (by rw [hfBsSLen]; exact Nat.le_of_lt hi)] at hsp
        have hsp' := (hSpFbsS idx pre).mp hsp
        have hq : ctd.fBs[idx]? = some (ctd.fBs[idx]'(by rw [ctd.hfBsLen]; exact hi)) :=
          List.getElem?_eq_getElem (by rw [ctd.hfBsLen]; exact hi)
        have hpEq : p = (0, bit, (ctd.fBs[idx]'(by rw [ctd.hfBsLen]; exact hi)).2.2.liftN s idx) := by
          dsimp only [fBsS] at hp
          rw [List.getElem?_map, List.getElem?_zipIdx, hq] at hp
          simp only [Nat.zero_add, Option.map_some, Option.some.injEq] at hp
          exact hp.symm
        rw [hpEq]
        have hpreLen : pre.length = idx := by
          rw [hsp'.length_eq, List.length_map, List.length_take, ctd.hfBsLen]; omega
        have hwd0 := (wellDenotedV_mkPisAV_elim (ctd.hSem ρ pVals hpFit).1).1 idx _ hq pre hsp'
        have hwd1 := (wellDenotedV_liftN_consList_skip pre slotVs σB
          (ctd.fBs[idx]'(by rw [ctd.hfBsLen]; exact hi)).2.2).mpr hwd0
        rw [hslotVsLen, hpreLen, ← hσSEq] at hwd1
        exact hwd1
      · rw [List.getElem?_append_right (by rw [hfBsSLen]; omega), hfBsSLen] at hp
        let l := idx - ctd.x.nF
        have hlR : l < recs.length := by
          rw [← hihBsLen]; exact (List.getElem?_eq_some_iff.mp hp).1
        have htakeSp : (fBsS ++ ihBs).take idx = fBsS ++ ihBs.take l := by
          rw [List.take_append, List.take_of_length_le (by rw [hfBsSLen]; omega), hfBsSLen]
        rw [htakeSp] at hsp
        have hpreLen : pre.length = ctd.x.nF + l := by
          have := hsp.length_eq
          rw [List.length_map, List.length_append, hfBsSLen, List.length_take, hihBsLen,
            Nat.min_eq_left (Nat.le_of_lt hlR)] at this
          exact this
        have hihLen : (pre.drop ctd.x.nF).length = l := by simp [hpreLen]
        have hspTake : SpineFit σS (fBsS.map (·.2.2)) (pre.take ctd.x.nF) := by
          have h1 := spineFit_take (i := ctd.x.nF) hsp
            (by rw [List.length_map, List.length_append, hfBsSLen]; exact Nat.le_add_right _ _)
          rwa [List.map_append, List.take_append_of_le_length (by simp [hfBsSLen]),
            List.take_of_length_le (by simp [hfBsSLen])] at h1
        have hFsFit : SpineFit σB (ctd.fBs.map (·.2.2)) (pre.take ctd.x.nF) :=
          (hSpFbsFull (pre.take ctd.x.nF)).mp hspTake
        have hconsSplit : consList pre σS = consList (pre.drop ctd.x.nF) (consList (pre.take ctd.x.nF) σS) := by
          rw [← consList_append (pre.take ctd.x.nF) (pre.drop ctd.x.nF) σS, List.take_append_drop]
        rw [hconsSplit]
        exact (hIhInfo l (recs[l]'hlR) p (List.getElem?_eq_getElem hlR) hp
          (pre.take ctd.x.nF) (pre.drop ctd.x.nF) hFsFit hihLen).2.1
    · have hallLen : allVs.length = ctd.x.nF + recs.length := by
        rw [hall.length_eq, List.length_map, List.length_append, hfBsSLen, hihBsLen]
      have hFsFit : SpineFit σB (ctd.fBs.map (·.2.2)) (allVs.take ctd.x.nF) := by
        have h1 := spineFit_take (i := ctd.x.nF) hall
          (by rw [List.length_map, List.length_append, hfBsSLen]; exact Nat.le_add_right _ _)
        rw [List.map_append, List.take_append_of_le_length (by simp [hfBsSLen]),
          List.take_of_length_le (by simp [hfBsSLen])] at h1
        exact (hSpFbsFull _).mp h1
      have hconsSplit : consList allVs σS = consList (allVs.drop ctd.x.nF) (consList (allVs.take ctd.x.nF) σS) := by
        rw [← consList_append (allVs.take ctd.x.nF) (allVs.drop ctd.x.nF) σS, List.take_append_drop]
      rw [hconsSplit]
      exact (hConclInfo (allVs.take ctd.x.nF) (allVs.drop ctd.x.nF) hFsFit (by simp [hallLen])).1
    · have hallLen : allVs.length = ctd.x.nF + recs.length := by
        rw [hall.length_eq, List.length_map, List.length_append, hfBsSLen, hihBsLen]
      have hFsFit : SpineFit σB (ctd.fBs.map (·.2.2)) (allVs.take ctd.x.nF) := by
        have h1 := spineFit_take (i := ctd.x.nF) hall
          (by rw [List.length_map, List.length_append, hfBsSLen]; exact Nat.le_add_right _ _)
        rw [List.map_append, List.take_append_of_le_length (by simp [hfBsSLen]),
          List.take_of_length_le (by simp [hfBsSLen])] at h1
        exact (hSpFbsFull _).mp h1
      have hconsSplit : consList allVs σS = consList (allVs.drop ctd.x.nF) (consList (allVs.take ctd.x.nF) σS) := by
        rw [← consList_append (allVs.take ctd.x.nF) (allVs.drop ctd.x.nF) σS, List.take_append_drop]
      rw [hconsSplit]
      have h1 := (hConclInfo (allVs.take ctd.x.nF) (allVs.drop ctd.x.nF) hFsFit (by simp [hallLen])).2.1
      rwa [hℓ0, univ_zero] at h1
  refine ⟨hMinWd, ?_⟩
  dsimp only [minA]
  rw [mkPisAV_append, ← piTeleR_teleOfFields_eq_mkPisAV (ℓ := ℓ) (fun d hd => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hbitIff)]
  have hTeleEq : ∀ (es : List (Nat × Nat × AnnotTerm)) (pre : List V) (B₁ B₂ : List V → V),
      (∀ fs, SpineFit (consList pre σB) (es.map (·.2.2)) fs → B₁ fs = B₂ fs) →
      piTeleR ℓ (teleOfFields (consList pre σS)
        (((es.zipIdx pre.length).map fun p => (0, bit, p.1.2.2.liftN s p.2)).map (·.2.2))) B₁ =
      piTeleR ℓ (teleOfFields (consList pre σB) (es.map (·.2.2))) B₂ := by
    intro es
    induction es with
    | nil => intro pre B₁ B₂ hB; exact hB [] trivial
    | cons e es ih =>
      intro pre B₁ B₂ hB
      simp only [List.zipIdx_cons]
      change piR ℓ (interp V (consList pre σS) (e.2.2.liftN s pre.length)) _ =
        piR ℓ (interp V (consList pre σB) e.2.2) _
      have hdomEq : interp V (consList pre σS) (e.2.2.liftN s pre.length) =
          interp V (consList pre σB) e.2.2 := by
        rw [hσSEq, ← hslotVsLen]; exact interp_liftN_consList_skip pre slotVs σB e.2.2
      rw [hdomEq]
      refine piR_congr fun y hy => ?_
      have hnext := ih (pre ++ [y]) (fun fs => B₁ (y :: fs)) (fun fs => B₂ (y :: fs))
        (fun fs hfs => hB (y :: fs) ⟨hy, by simpa [consList_append, consList] using hfs⟩)
      have hlenP : (pre ++ [y]).length = pre.length + 1 := by simp
      rw [hlenP] at hnext
      simpa [consList_append, consList] using hnext
  refine hTeleEq ctd.fBs [] _ _ fun fs hFsFit => ?_
  let fRec : Nat × Nat × Nat → V := fun (i, t, tl) =>
    if hRec : i < ctd.x.nF ∧ t < K ∧ ctd.x.kinds[i]? = some (ClassField.recursive t tl) then
      let rfs := core.rfsOf c hc j hj i t tl hRec.1 hRec.2.1 hRec.2.2
      let cdT := core.cdOf t hRec.2.1
      let motT := slotVs.getD cdT.mSlot pt
      piTeleR ℓ (teleOfFields (consList (fs.take i) σB) (rfs.xBs0.map (·.2.2))) (fun xs =>
        appList motT
          (rfs.idxAs0.map (interp V (consList xs (consList (fs.take i) σB))) ++
            [appList (fs.getD i pt) xs]))
    else pt
  let conclVal : V := appList (slotVs.getD cd.mSlot pt)
    (ctd.resIdxAs.map (interp V (consList fs σB)) ++ [cd.D.inj ψ cd.mc j fs])
  have hFoldEq : ∀ (rem : Nat) (k : Nat) (ihVs : List V),
      k + rem = recs.length → ihVs.length = k →
      interp V (consList ihVs (consList fs σS)) (mkPisAV (ihBs.drop k) conclMin) =
        ((recs.drop k).map fRec).foldr (fun A acc => piR ℓ A fun _ => acc) conclVal := by
    intro rem
    induction rem with
    | zero =>
      intro k ihVs hk hihLen
      have hkEq : k = recs.length := by omega
      subst hkEq
      rw [List.drop_eq_nil_of_le (by rw [hihBsLen]; exact Nat.le_refl _), List.drop_eq_nil_of_le (Nat.le_refl _)]
      exact (hConclInfo fs ihVs hFsFit hihLen).2.2
    | succ rem ih =>
      intro k ihVs hk hihLen
      have hkR : k < recs.length := by omega
      have hkI : k < ihBs.length := hihBsLen.symm ▸ hkR
      rw [List.drop_eq_getElem_cons hkI, List.drop_eq_getElem_cons hkR]
      simp only [mkPisAV, interp_pi, List.map_cons, List.foldr_cons]
      have hInfo := hIhInfo k (recs[k]'hkR) (ihBs[k]'hkI)
        (List.getElem?_eq_getElem hkR) (List.getElem?_eq_getElem hkI) fs ihVs hFsFit hihLen
      have hRec := hRecValid (List.getElem_mem hkR)
      have hdomEq : interp V (consList ihVs (consList fs σS)) (ihBs[k]'hkI).2.2 = fRec (recs[k]'hkR) := by
        dsimp only [fRec]; rw [dif_pos hRec]; exact hInfo.2.2
      rw [hdomEq, hInfo.1]
      have hstep : ∀ v, v ∈ˢ fRec (recs[k]'hkR) →
          interp V (cons v (consList ihVs (consList fs σS))) (mkPisAV (ihBs.drop (k + 1)) conclMin) =
            ((recs.drop (k + 1)).map fRec).foldr (fun A acc => piR ℓ A fun _ => acc) conclVal := by
        intro v _
        have hnext := ih (k + 1) (ihVs ++ [v]) (by omega) (by simp [hihLen])
        simpa [consList_append, consList] using hnext
      by_cases hℓ : ℓ = 0
      · have hb0 : bit = 0 := hbitIff.mpr hℓ
        rw [hℓ] at hstep
        rw [hb0, hℓ]; exact piR_congr hstep
      · have hbpos : bit ≠ 0 := fun h0 => hℓ (hbitIff.mp h0)
        rw [piR_pos hbpos, piR_pos hℓ]; exact piSet_congr hstep
  have h0 := hFoldEq recs.length 0 [] (Nat.zero_add _) rfl
  rw [List.drop_zero, List.drop_zero, consList_nil] at h0
  exact h0

/-- Step 8: Every binder domain in `core.preBs` is `WellDenotedV`. -/
private theorem prefix_preDomWd {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (core : PrefixSlotsCore u h φ rb)
    (i : Nat) (p : Nat × Nat × AnnotTerm) (hp : core.preBs[i]? = some p)
    (ρ : Nat → V) (preVals : List V)
    (hsp : SpineFit ρ ((core.preBs.take i).map (·.2.2)) preVals) :
    WellDenotedV V (consList preVals ρ) p.2.2 := by
  by_cases hi : i < spec.nP
  · rw [core.hPrePar i hi, Option.some.injEq] at hp; subst hp
    have hfv : w.g.params[i]? = some (w.g.params[i]'(by rw [h.g_params_len]; exact hi)) :=
      List.getElem?_eq_getElem (by rw [h.g_params_len]; exact hi)
    have hpa : rb.paramAs[i]? = some (rb.paramAs[i]'(by rw [rb.hParamAsLen]; exact hi)) :=
      List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; exact hi)
    have hpaD : rb.paramAs.getD i default = rb.paramAs[i]'(by rw [rb.hParamAsLen]; exact hi) := by
      rw [List.getD_eq_getElem?_getD, hpa]; rfl
    rw [hpaD]
    have hTakeEq : (core.preBs.take i).map (·.2.2) = rb.paramAs.take i := by
      refine List.ext_getElem (by rw [List.length_map, List.length_take, List.length_take, core.hPreLenEq, rb.hParamAsLen]; omega) fun q hq1 hq2 => ?_
      have hq : q < i := by simp [rb.hParamAsLen] at hq2; omega
      have h1 : ((core.preBs.take i).map (·.2.2))[q]? = some (rb.paramAs.getD q default) := by
        rw [List.getElem?_map, List.getElem?_take_of_lt hq, core.hPrePar q (by omega)]; rfl
      have h2 := List.getElem?_eq_getElem hq1
      have hEq := Option.some.inj (h2.symm.trans h1)
      rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rb.hParamAsLen]; omega),
        Option.getD_some, List.getElem_take]
    rw [hTakeEq] at hsp
    exact (rb.hParamsFvs i _ _ hfv hpa).2.2.2.2.2 (consList preVals ρ) (sat_reverse_of_spineFit hsp)
  · have hs : i - spec.nP < w.g.slots.length := by
      have := (List.getElem?_eq_some_iff.mp hp).1; rw [core.hPreLenEq] at this; omega
    have hiEq : spec.nP + (i - spec.nP) = i := by omega
    let s := i - spec.nP
    cases hsl : w.g.slots[s]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hsl) (by omega)
    | some sl =>
      cases sl with
      | motive key =>
        let c0 := ((List.range s).filter fun s' =>
          match w.g.slots.getD s' default with | .motive _ => true | _ => false).length
        obtain ⟨hms0, hc0Lt0⟩ := motiveSlot_of_prefix_count w.g.slots s hs key hsl
        have hc0Lt : c0 < w.g.cls.length := by rw [← h.motive_count]; exact hc0Lt0
        have hmsEq : (core.cdOf c0 hc0Lt).mSlot = s := Option.some.inj ((core.cdOf c0 hc0Lt).hMSlot.symm.trans hms0)
        obtain ⟨motA, hmotGet, hmotSem⟩ := prefix_motSlot u h φ rb core c0 hc0Lt
        rw [hmsEq, hiEq] at hmotGet
        rw [hmotGet, Option.some.injEq] at hp; subst hp
        have hpreLen : preVals.length = spec.nP + s := by
          rw [hsp.length_eq, List.length_map, List.length_take, core.hPreLenEq]; omega
        have hpFit : SpineFit ρ rb.paramAs (preVals.take spec.nP) := by
          have h1 := spineFit_take (i := spec.nP) hsp (by rw [List.length_map, List.length_take, core.hPreLenEq]; omega)
          have hTakeEq : (((core.preBs.take i).map (·.2.2)).take spec.nP) = rb.paramAs := by
            refine List.ext_getElem (by rw [List.length_take, List.length_map, List.length_take, core.hPreLenEq, rb.hParamAsLen]; omega) fun q hq1 hq2 => ?_
            have hq : q < spec.nP := by rw [rb.hParamAsLen] at hq2; exact hq2
            have h2 : (((core.preBs.take i).map (·.2.2)).take spec.nP)[q]? = some (rb.paramAs.getD q default) := by
              rw [List.getElem?_take_of_lt hq, List.getElem?_map, List.getElem?_take_of_lt (by omega),
                core.hPrePar q hq]; rfl
            have hEq := Option.some.inj ((List.getElem?_eq_getElem hq1).symm.trans h2)
            rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq2]; rfl
          rwa [hTakeEq] at h1
        have hsplit : consList preVals ρ = consList (preVals.drop spec.nP) (consList (preVals.take spec.nP) ρ) := by
          rw [← consList_append, List.take_append_drop]
        rw [hsplit]
        exact (hmotSem ρ (preVals.take spec.nP) (preVals.drop spec.nP) hpFit (by simp [hpreLen, hmsEq])).1
      | minor c0 C0 ihs0 =>
        obtain ⟨hc0, j0, hj0, hsEq0⟩ := core.hMinorSlotBack s hs c0 C0 ihs0 hsl
        obtain ⟨minA, hminGet, hminSem⟩ := prefix_minSlot u h φ rb core c0 hc0 j0 hj0
        rw [hsEq0, hiEq] at hminGet
        rw [hminGet, Option.some.injEq] at hp; subst hp
        have hsp' : SpineFit ρ ((core.preBs.take (spec.nP + core.minSlotOf c0 hc0 j0 hj0)).map (·.2.2)) preVals := by
          rwa [hsEq0, hiEq]
        exact (hminSem ρ preVals hsp').1

/-- Step 9: Read `classGenRecTy w.g c` and discharge all 3 Type Arms for class `c`. -/
private theorem prefix_recTy_one {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (core : PrefixSlotsCore u h φ rb) (c : Nat) (hc : c < w.g.cls.length) :
    let cd := core.cdOf c hc
    let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
    let ℓ := w.g.elim.eval φ
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
    ∃ (gty : Expr md) (gtyA : AnnotTerm) (uC : Nat),
      Ix.Kernel.classGenRecTy w.g c = some gty ∧
      gty.hasFvar = false ∧
      gty.looseBVarsBounded 0 = true ∧
      denoteMeta u.mp.base2.acval env φ 0 gty = some gtyA ∧
      Term.bvarsBelow 0 gtyA.erase ∧
      gtyA = mkPisAV
        (core.preBs ++
         (cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN w.g.slots.length p.2)) ++
         [(0, bit, AnnotTerm.mkAppN (u.mp.base2.acval cd.ci.ind ψ)
           (cd.dsAs.map (·.liftN (w.g.slots.length + cd.ci.nIdx) 0) ++
             (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i)))])
        (AnnotTerm.mkAppN
          (.bvar (core.preBs.length + cd.ci.nIdx - (spec.nP + cd.mSlot)))
          ((List.range cd.ci.nIdx).map (fun i => AnnotTerm.bvar (cd.ci.nIdx - i)) ++ [.bvar 0])) ∧
      (∀ ρ : Nat → V, WellDenotedV V ρ gtyA) ∧
      (∀ ρ : Nat → V, interp V ρ gtyA ∈ˢ (univ uC : V)) ∧
      (∀ ρ : Nat → V,
        interp V ρ gtyA =
          piTeleR ℓ (teleOfFields ρ (core.preBs.map (·.2.2))) (fun preVals =>
            let pVals := preVals.take spec.nP
            let slotVs := preVals.drop spec.nP
            let psC := cd.dsAs.map (interp V (consList pVals ρ))
            let ρc := consList psC ρ
            piTeleR ℓ (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
              piR ℓ (app (cd.D.carrier ψ ρc cd.mc) (tupW (cd.D.u cd.mc ψ) is)) (fun y =>
                appList (slotVs.getD cd.mSlot pt) (is ++ [y]))))) ∧
      (∃ r tyRA, spec.recs[c]? = some r ∧
        denoteMeta u.mp.base2.acval env φ 0 r.cv.type = some tyRA ∧
        ∀ ρ : Nat → V, WellDenotedV V ρ tyRA ∧ interp V ρ tyRA = interp V ρ gtyA) := by
  let m := u.mp.base2
  let ℓ := w.g.elim.eval φ
  let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
  have hbitIff : bit = 0 ↔ ℓ = 0 := pwBit_zeronessOf φ w.g.elim
  let cd := core.cdOf c hc
  let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
  obtain ⟨r, ci0, cvRi, xs0, gty, hrGet, hci0, _, _, _, _, _, _, hCvRi, hgty, hTypeArms, _, _⟩ :=
    h.recs_ok c hc
  rw [cd.hci] at hci0; cases hci0
  have hinst : Ix.Kernel.instPisWith cd.ci.ds (w.g.formerTys.getD c default) = some cd.instTy := by
    rw [List.getD_eq_getElem?_getD, cd.hFormerTy, Option.getD_some, ← uInstPisWith_eq_instPisWith]
    exact cd.hInstTy
  have hpreLenSpec : w.g.pre.length = spec.nP + w.g.slots.length := core.hPreLen.trans core.hPreLenEq
  have hinstDenP : denoteMeta m.acval env φ w.g.pre.length cd.instTy =
      some (mkPisAV (cd.idxBs.zipIdx.map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN w.g.slots.length p.2))
        (.sort (spec.resSort.eval φ))) := by
    rw [hpreLenSpec, denoteMeta_weaken_add_acval m.acval_closed w.g.slots.length cd.hInstTyW,
      cd.hInstDen, Option.map_some]
    congr 1
    simpa [AnnotTerm.liftN] using liftN_mkPisAV cd.idxBs (.sort (spec.resSort.eval φ)) w.g.slots.length 0
  have hdsSpP : DenoteMetaSpine m.acval env φ w.g.pre.length cd.ci.ds
      (cd.dsAs.map (·.liftN w.g.slots.length 0)) := by
    rw [hpreLenSpec]
    have go : ∀ {es : List (Expr md)} {as : List AnnotTerm},
        (∀ e ∈ es, Expr.WScoped spec.nP e) →
        DenoteMetaSpine m.acval env φ spec.nP es as →
        DenoteMetaSpine m.acval env φ (spec.nP + w.g.slots.length) es
          (as.map (·.liftN w.g.slots.length 0)) := by
      intro es as hws hsp
      induction hsp with
      | nil => exact .nil
      | cons hd hrest ih =>
        refine .cons ?_ (ih fun e he => hws e (.tail _ he))
        rw [denoteMeta_weaken_add_acval m.acval_closed w.g.slots.length (hws _ (.head _)), hd]; rfl
    exact go (fun d hd => (cd.hDsW d hd).1) cd.hDsSp
  obtain ⟨idxBsP, _, hidxPLen, htyPEq, hgtyDen0⟩ :=
    denoteMeta_classGenRecTy m.acval_closed cd.hci cd.hFind cd.hLvlsLen cd.hMSlot hgty
      core.hPreLen (fun i b p hb hp =>
        let ⟨h1, h2, _, h3, h4⟩ := core.hPreOk i b p hb hp
        ⟨h1, h2, h3, h4⟩)
      hinst cd.hInstTyLb hinstDenP
      (fun d hd => ⟨(cd.hDsW d hd).1.mono (by omega), (cd.hDsW d hd).2.1⟩) hdsSpP
  obtain ⟨hidxEqP, _⟩ := mkPisAV_eq_inv
    (by rw [List.length_map, List.length_zipIdx, cd.hIdxLen, hidxPLen]) htyPEq
  rw [← hidxEqP] at hgtyDen0
  have hmapIdxP : (cd.idxBs.zipIdx.map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN w.g.slots.length p.2)).map
      (fun p => (0, bit, p.2.2)) =
      cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN w.g.slots.length p.2) := by
    simp [List.map_map, Function.comp_def]
  have hmapDsP : (cd.dsAs.map (·.liftN w.g.slots.length 0)).map (·.liftN cd.ci.nIdx 0) =
      cd.dsAs.map (·.liftN (w.g.slots.length + cd.ci.nIdx) 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a _; simp only [Function.comp_apply, AnnotTerm.liftN_liftN, Nat.add_comm]
  rw [hmapIdxP, hmapDsP, core.hPreLen, h.g_nP] at hgtyDen0
  let idxBsR := cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN w.g.slots.length p.2)
  let majAR := AnnotTerm.mkAppN (m.acval cd.ci.ind ψ)
    (cd.dsAs.map (·.liftN (w.g.slots.length + cd.ci.nIdx) 0) ++
      (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i))
  let bodyR := AnnotTerm.mkAppN
    (.bvar (core.preBs.length + cd.ci.nIdx - (spec.nP + cd.mSlot)))
    ((List.range cd.ci.nIdx).map (fun i => AnnotTerm.bvar (cd.ci.nIdx - i)) ++ [.bvar 0])
  let gtyA := mkPisAV (core.preBs ++ idxBsR ++ [(0, bit, majAR)]) bodyR
  have hgtySyn : gty.hasFvar = false ∧ gty.looseBVarsBounded 0 = true := by
    rcases hTypeArms with ⟨cvG, _, _, _, ⟨_, ⟨_, _, _, _, hlbG, hnfG, _, _, _, _⟩, _⟩, _⟩ | ⟨hnfG, hlbG, _⟩
    · exact ⟨hnfG, hlbG⟩
    · exact ⟨hnfG, hlbG⟩
  have hbvGtyA : Term.bvarsBelow 0 gtyA.erase :=
    denoteMeta_bvarsBelow m (Expr.WScoped.of_not_hasFvar hgtySyn.1) hgtySyn.2 hgtyDen0
  have hGtyASem : ∀ ρ : Nat → V,
      WellDenotedV V ρ gtyA ∧
      interp V ρ gtyA =
        piTeleR ℓ (teleOfFields ρ (core.preBs.map (·.2.2))) (fun preVals =>
          let pVals := preVals.take spec.nP
          let slotVs := preVals.drop spec.nP
          let psC := cd.dsAs.map (interp V (consList pVals ρ))
          let ρc := consList psC ρ
          piTeleR ℓ (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
            piR ℓ (app (cd.D.carrier ψ ρc cd.mc) (tupW (cd.D.u cd.mc ψ) is)) (fun y =>
              appList (slotVs.getD cd.mSlot pt) (is ++ [y])))) := by
    intro ρ
    have hTailInfo : ∀ preVals : List V, SpineFit ρ (core.preBs.map (·.2.2)) preVals →
        let pVals := preVals.take spec.nP
        let slotVs := preVals.drop spec.nP
        let psC := cd.dsAs.map (interp V (consList pVals ρ))
        let ρc := consList psC ρ
        WellDenotedV V (consList preVals ρ) (mkPisAV (idxBsR ++ [(0, bit, majAR)]) bodyR) ∧
        (ℓ = 0 → interp V (consList preVals ρ) (mkPisAV (idxBsR ++ [(0, bit, majAR)]) bodyR) ∈ˢ (univZero : V)) ∧
        interp V (consList preVals ρ) (mkPisAV (idxBsR ++ [(0, bit, majAR)]) bodyR) =
          piTeleR ℓ (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
            piR ℓ (app (cd.D.carrier ψ ρc cd.mc) (tupW (cd.D.u cd.mc ψ) is)) (fun y =>
              appList (slotVs.getD cd.mSlot pt) (is ++ [y]))) := by
      intro preVals hPreFit
      let pVals := preVals.take spec.nP
      let slotVs := preVals.drop spec.nP
      let psC := cd.dsAs.map (interp V (consList pVals ρ))
      let σB := consList pVals ρ
      let σP := consList preVals ρ
      have hPreFit' : SpineFit ρ ((core.preBs.take (spec.nP + w.g.slots.length)).map (·.2.2)) preVals := by
        rwa [List.take_of_length_le (by rw [core.hPreLenEq]; exact Nat.le_refl _)]
      obtain ⟨hpFit, hmotMem⟩ := prefix_motValMem u h φ rb core w.g.slots.length ρ preVals hPreFit' (Nat.le_refl _) c hc cd.hMSlotLt
      have hpreValsLen : preVals.length = spec.nP + w.g.slots.length := by
        rw [hPreFit.length_eq, List.length_map, core.hPreLenEq]
      have hslotVsLen : slotVs.length = w.g.slots.length := by simp [slotVs, hpreValsLen]
      have hσPEq : σP = consList slotVs σB := by
        dsimp only [σP, σB, pVals, slotVs]; rw [← consList_append, List.take_append_drop]
      have hSpIdxR : ∀ (k : Nat) (is : List V),
          SpineFit σP ((idxBsR.take k).map (·.2.2)) is ↔
            SpineFit σB ((cd.idxBs.take k).map (·.2.2)) is := by
        have go : ∀ (es : List (Nat × Nat × AnnotTerm)) (pre : List V) (is : List V),
            SpineFit (consList pre σP)
              (((es.zipIdx pre.length).map fun p => (0, bit, p.1.2.2.liftN w.g.slots.length p.2)).map (·.2.2)) is ↔
            SpineFit (consList pre σB) (es.map (·.2.2)) is := by
          intro es
          induction es with
          | nil => intro _ is; cases is <;> exact Iff.rfl
          | cons e es ih =>
            intro pre is
            cases is with
            | nil => exact Iff.rfl
            | cons y is =>
              simp only [List.zipIdx_cons, List.map_cons, SpineFit]
              have hdomEq : interp V (consList pre σP) (e.2.2.liftN w.g.slots.length pre.length) =
                  interp V (consList pre σB) e.2.2 := by
                rw [hσPEq, ← hslotVsLen]; exact interp_liftN_consList_skip pre slotVs σB e.2.2
              rw [hdomEq]
              refine and_congr_right fun _ => ?_
              have hnext := ih (pre ++ [y]) is
              have hlenP : (pre ++ [y]).length = pre.length + 1 := by simp
              rw [hlenP] at hnext
              simpa [consList_append, consList] using hnext
        intro k is
        have htake : idxBsR.take k = (cd.idxBs.take k).zipIdx.map fun p =>
            (0, bit, p.1.2.2.liftN w.g.slots.length p.2) := by
          dsimp only [idxBsR]; rw [← List.map_take, take_zipIdx]
        rw [htake]; simpa [consList] using go (cd.idxBs.take k) [] is
      have hSpIdxFull : ∀ is : List V,
          SpineFit σP (idxBsR.map (·.2.2)) is ↔ SpineFit σB (cd.idxBs.map (·.2.2)) is := by
        intro is
        have := hSpIdxR cd.idxBs.length is
        rwa [List.take_of_length_le (by simp [idxBsR]), List.take_of_length_le (Nat.le_refl _)] at this
      have hMajR : ∀ is : List V, SpineFit σB (cd.idxBs.map (·.2.2)) is →
          WellDenotedV V (consList is σP) majAR ∧
          interp V (consList is σP) majAR =
            app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is) := by
        intro is his
        have hisLen : is.length = cd.ci.nIdx := by rw [his.length_eq, List.length_map, cd.hIdxLen]
        have hconsEq : consList is σP = consList (slotVs ++ is) σB := by
          rw [hσPEq, consList_append]
        have hlenExt : (slotVs ++ is).length = w.g.slots.length + cd.ci.nIdx := by
          simp [hslotVsLen, hisLen]
        have hres := ind_app_wd_of_classDatum u h φ rb cd (extra := slotVs ++ is)
          (idxArgs := (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i))
          hpFit his (by simp)
          (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact ⟨trivial, trivial⟩)
          (by
            rw [List.map_map]
            refine List.ext_getElem (by simp [hisLen]) fun q hq1 hq2 => ?_
            simp only [List.getElem_map, List.getElem_range, Function.comp_apply, interp_bvar]
            rw [← hconsEq]
            have h1 := consList_getElem is σP q (by omega)
            rwa [hisLen] at h1)
        have hres1 := hres.1; have hres2 := hres.2
        exact ⟨by rwa [← hconsEq, hlenExt] at hres1, by rwa [← hconsEq, hlenExt] at hres2⟩
      have hBodyR : ∀ (is : List V) (y : V), SpineFit σB (cd.idxBs.map (·.2.2)) is →
          y ∈ˢ app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is) →
          WellDenotedV V (cons y (consList is σP)) bodyR ∧
          interp V (cons y (consList is σP)) bodyR ∈ˢ (univ ℓ : V) ∧
          interp V (cons y (consList is σP)) bodyR = appList (slotVs.getD cd.mSlot pt) (is ++ [y]) := by
        intro is y his hy
        have hisLen : is.length = cd.ci.nIdx := by rw [his.length_eq, List.length_map, cd.hIdxLen]
        let τ := cons y (consList is σP)
        have hτEq : τ = consList (slotVs ++ is ++ [y]) σB := by
          dsimp only [τ]; rw [hσPEq, consList_append, consList_append]; rfl
        have hMotVar : interp V τ (.bvar (core.preBs.length + cd.ci.nIdx - (spec.nP + cd.mSlot))) =
            slotVs.getD cd.mSlot pt := by
          have hmsLtS : cd.mSlot < w.g.slots.length := cd.hMSlotLt
          rw [interp_bvar, hτEq]
          have h1 := consList_getElem (slotVs ++ is ++ [y]) σB cd.mSlot (by simp [hslotVsLen]; omega)
          have hidx : (slotVs ++ is ++ [y]).length - 1 - cd.mSlot =
              core.preBs.length + cd.ci.nIdx - (spec.nP + cd.mSlot) := by
            simp [hslotVsLen, hisLen, core.hPreLenEq]; omega
          rw [hidx] at h1
          rw [h1, List.getElem_append_left (by simp [hslotVsLen]; omega),
            List.getElem_append_left (by omega), List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega)]; rfl
        have hIdxVars : ((List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - i)).map
            (interp V τ) = is := by
          rw [List.map_map]
          refine List.ext_getElem (by simp [hisLen]) fun q hq1 hq2 => ?_
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply, interp_bvar, τ]
          have hidx : cd.ci.nIdx - q = (cd.ci.nIdx - 1 - q) + 1 := by omega
          rw [hidx, cons_succ]
          have h1 := consList_getElem is σP q (by omega)
          rwa [hisLen] at h1
        have hApp := prefix_motAppInfo u h φ rb core c hc ρ pVals (slotVs.getD cd.mSlot pt) τ
          (.bvar (core.preBs.length + cd.ci.nIdx - (spec.nP + cd.mSlot)))
          ((List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - i))
          (.bvar 0) is y hmotMem ⟨trivial, trivial⟩ hMotVar
          (by rw [List.length_map, List.length_range]) (fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact ⟨trivial, trivial⟩)
          hIdxVars his ⟨trivial, trivial⟩ (by simp [τ]) hy
        refine ⟨hApp.1, hApp.2, ?_⟩
        dsimp only [bodyR]
        rw [interp_mkAppN, ← List.foldl_map, List.map_append, List.map_singleton, hMotVar, hIdxVars]
        rfl
      have hlenI : idxBsR.length = cd.ci.nIdx := by simp [idxBsR, cd.hIdxLen]
      have hTailWd : WellDenotedV V σP (mkPisAV (idxBsR ++ [(0, bit, majAR)]) bodyR) := by
        refine wellDenotedV_mkPisAV_uniform_bit hbitIff
          (fun p hp => by
            rcases List.mem_append.mp hp with h1 | h2
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
            · simp only [List.mem_singleton] at h2; subst h2; rfl)
          (fun q p hp pre hsp => ?_)
          (fun xs hxs => ?_)
          (fun hℓ0 xs hxs => ?_)
        · by_cases hq : q < cd.ci.nIdx
          · rw [List.getElem?_append_left (by rw [hlenI]; exact hq)] at hp
            rw [List.take_append_of_le_length (by rw [hlenI]; exact Nat.le_of_lt hq)] at hsp
            have hsp' := (hSpIdxR q pre).mp hsp
            have hqG : cd.idxBs[q]? = some (cd.idxBs[q]'(by rw [cd.hIdxLen]; exact hq)) :=
              List.getElem?_eq_getElem (by rw [cd.hIdxLen]; exact hq)
            have hpEq : p = (0, bit, (cd.idxBs[q]'(by rw [cd.hIdxLen]; exact hq)).2.2.liftN w.g.slots.length q) := by
              dsimp only [idxBsR] at hp
              rw [List.getElem?_map, List.getElem?_zipIdx, hqG] at hp
              simp only [Nat.zero_add, Option.map_some, Option.some.injEq] at hp
              exact hp.symm
            rw [hpEq]
            have hpreLen : pre.length = q := by
              rw [hsp'.length_eq, List.length_map, List.length_take, cd.hIdxLen]; omega
            rw [hσPEq]
            have hwd0 := (wellDenotedV_mkPisAV_elim (cd.hIdxOk ρ pVals hpFit).1).1 q _ hqG pre hsp'
            have hwd1 := (wellDenotedV_liftN_consList_skip pre slotVs σB (cd.idxBs[q]'(by rw [cd.hIdxLen]; exact hq)).2.2).mpr hwd0
            rwa [hslotVsLen, hpreLen] at hwd1
          · rw [List.getElem?_append_right (by rw [hlenI]; omega), hlenI] at hp
            have hqEq : q = cd.ci.nIdx := by
              have := (List.getElem?_eq_some_iff.mp hp).1; simp at this; omega
            subst hqEq
            rw [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
            rw [List.take_append_of_le_length (by rw [hlenI]; exact Nat.le_refl _),
              List.take_of_length_le (by rw [hlenI]; exact Nat.le_refl _)] at hsp
            exact (hMajR pre ((hSpIdxFull pre).mp hsp)).1
        · have hxsLen : xs.length = cd.ci.nIdx + 1 := by
            rw [hxs.length_eq, List.length_map, List.length_append, hlenI]; rfl
          have hxsSplit : xs = xs.take cd.ci.nIdx ++ [xs[cd.ci.nIdx]'(by omega)] := by
            have h1 := (List.take_append_drop cd.ci.nIdx xs).symm
            have h2 : xs.drop cd.ci.nIdx = [xs[cd.ci.nIdx]'(by omega)] := by
              rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
            rw [h2] at h1; exact h1
          have hxs' : SpineFit σP (idxBsR.map (·.2.2) ++ [(0, bit, majAR).2.2])
              (xs.take cd.ci.nIdx ++ [xs[cd.ci.nIdx]'(by omega)]) := by
            have h1 : SpineFit σP ((idxBsR ++ [(0, bit, majAR)]).map fun p : Nat × Nat × AnnotTerm => p.2.2)
                (xs.take cd.ci.nIdx ++ [xs[cd.ci.nIdx]'(by omega)]) := hxsSplit ▸ hxs
            simpa [List.map_append] using h1
          have hsp2 := (spineFit_append_iff (by simp [hxsLen, hlenI])).mp hxs'
          have hisFit := (hSpIdxFull (xs.take cd.ci.nIdx)).mp hsp2.1
          have hyMem : xs[cd.ci.nIdx]'(by omega) ∈ˢ
              app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) (xs.take cd.ci.nIdx)) := by
            rw [← (hMajR _ hisFit).2]; exact hsp2.2.1
          have hcons : consList xs σP = cons (xs[cd.ci.nIdx]'(by omega)) (consList (xs.take cd.ci.nIdx) σP) := by
            calc consList xs σP = consList (xs.take cd.ci.nIdx ++ [xs[cd.ci.nIdx]'(by omega)]) σP :=
                  congrArg (fun l => consList l σP) hxsSplit
              _ = cons (xs[cd.ci.nIdx]'(by omega)) (consList (xs.take cd.ci.nIdx) σP) := by
                  rw [consList_append]; rfl
          rw [hcons]
          exact (hBodyR _ _ hisFit hyMem).1
        · have hxsLen : xs.length = cd.ci.nIdx + 1 := by
            rw [hxs.length_eq, List.length_map, List.length_append, hlenI]; rfl
          have hxsSplit : xs = xs.take cd.ci.nIdx ++ [xs[cd.ci.nIdx]'(by omega)] := by
            have h1 := (List.take_append_drop cd.ci.nIdx xs).symm
            have h2 : xs.drop cd.ci.nIdx = [xs[cd.ci.nIdx]'(by omega)] := by
              rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
            rw [h2] at h1; exact h1
          have hxs' : SpineFit σP (idxBsR.map (·.2.2) ++ [(0, bit, majAR).2.2])
              (xs.take cd.ci.nIdx ++ [xs[cd.ci.nIdx]'(by omega)]) := by
            have h1 : SpineFit σP ((idxBsR ++ [(0, bit, majAR)]).map fun p : Nat × Nat × AnnotTerm => p.2.2)
                (xs.take cd.ci.nIdx ++ [xs[cd.ci.nIdx]'(by omega)]) := hxsSplit ▸ hxs
            simpa [List.map_append] using h1
          have hsp2 := (spineFit_append_iff (by simp [hxsLen, hlenI])).mp hxs'
          have hisFit := (hSpIdxFull (xs.take cd.ci.nIdx)).mp hsp2.1
          have hyMem : xs[cd.ci.nIdx]'(by omega) ∈ˢ
              app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) (xs.take cd.ci.nIdx)) := by
            rw [← (hMajR _ hisFit).2]; exact hsp2.2.1
          have hcons : consList xs σP = cons (xs[cd.ci.nIdx]'(by omega)) (consList (xs.take cd.ci.nIdx) σP) := by
            calc consList xs σP = consList (xs.take cd.ci.nIdx ++ [xs[cd.ci.nIdx]'(by omega)]) σP :=
                  congrArg (fun l => consList l σP) hxsSplit
              _ = cons (xs[cd.ci.nIdx]'(by omega)) (consList (xs.take cd.ci.nIdx) σP) := by
                  rw [consList_append]; rfl
          rw [hcons]
          have h1 := (hBodyR _ _ hisFit hyMem).2.1
          rwa [hℓ0, univ_zero] at h1
      have hTailZero : ℓ = 0 →
          interp V σP (mkPisAV (idxBsR ++ [(0, bit, majAR)]) bodyR) ∈ˢ (univZero : V) := by
        intro hℓ0
        have hb0 : bit = 0 := hbitIff.mpr hℓ0
        cases hI : idxBsR with
        | nil =>
          simp only [List.nil_append, mkPisAV, interp_pi, hb0]; exact piR_zero_mem_univZero
        | cons d ds =>
          have hd0 : d.2.1 = 0 := by
            have hmem : d ∈ idxBsR := by rw [hI]; exact .head _
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem; exact hb0
          simp only [List.cons_append, mkPisAV, interp_pi, hd0]; exact piR_zero_mem_univZero
      have hTailVal : interp V σP (mkPisAV (idxBsR ++ [(0, bit, majAR)]) bodyR) =
          piTeleR ℓ (teleOfFields σB (cd.idxBs.map (·.2.2))) (fun is =>
            piR ℓ (app (cd.D.carrier ψ (consList psC ρ) cd.mc) (tupW (cd.D.u cd.mc ψ) is)) (fun y =>
              appList (slotVs.getD cd.mSlot pt) (is ++ [y]))) := by
        rw [mkPisAV_append, ← piTeleR_teleOfFields_eq_mkPisAV (ℓ := ℓ) (fun d hd => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; exact hbitIff)]
        have hTeleEq : ∀ (es : List (Nat × Nat × AnnotTerm)) (pre : List V) (B₁ B₂ : List V → V),
            (∀ is, SpineFit (consList pre σB) (es.map (·.2.2)) is → B₁ is = B₂ is) →
            piTeleR ℓ (teleOfFields (consList pre σP)
              (((es.zipIdx pre.length).map fun p =>
                (0, bit, p.1.2.2.liftN w.g.slots.length p.2)).map (·.2.2))) B₁ =
            piTeleR ℓ (teleOfFields (consList pre σB) (es.map (·.2.2))) B₂ := by
          intro es
          induction es with
          | nil => intro pre B₁ B₂ hB; exact hB [] trivial
          | cons e es ih =>
            intro pre B₁ B₂ hB
            simp only [List.zipIdx_cons]
            change piR ℓ (interp V (consList pre σP) (e.2.2.liftN w.g.slots.length pre.length)) _ =
              piR ℓ (interp V (consList pre σB) e.2.2) _
            have hdomEq : interp V (consList pre σP) (e.2.2.liftN w.g.slots.length pre.length) =
                interp V (consList pre σB) e.2.2 := by
              rw [hσPEq, ← hslotVsLen]; exact interp_liftN_consList_skip pre slotVs σB e.2.2
            rw [hdomEq]
            refine piR_congr fun y hy => ?_
            have hnext := ih (pre ++ [y]) (fun is => B₁ (y :: is)) (fun is => B₂ (y :: is))
              (fun is his => hB (y :: is) ⟨hy, by simpa [consList_append, consList] using his⟩)
            have hlenP : (pre ++ [y]).length = pre.length + 1 := by simp
            rw [hlenP] at hnext
            simpa [consList_append, consList] using hnext
        refine hTeleEq cd.idxBs [] _ _ fun is his => ?_
        simp only [mkPisAV, interp_pi, (hMajR is his).2]
        by_cases hℓ : ℓ = 0
        · have hb0 : bit = 0 := hbitIff.mpr hℓ
          rw [hb0, hℓ]
          exact piR_congr fun y hy => (hBodyR is y his hy).2.2
        · have hbpos : bit ≠ 0 := fun h0 => hℓ (hbitIff.mp h0)
          rw [piR_pos hbpos, piR_pos hℓ]
          exact piSet_congr fun y hy => (hBodyR is y his hy).2.2
      exact ⟨hTailWd, hTailZero, hTailVal⟩
    have hPreAllBit : ∀ p ∈ core.preBs, p.2.1 = bit := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hb : w.g.pre[i]? = some (w.g.pre[i]'(by rw [core.hPreLen]; exact hi)) :=
        List.getElem?_eq_getElem (by rw [core.hPreLen]; exact hi)
      exact (core.hPreOk i _ _ hb (List.getElem?_eq_getElem hi)).2.2.1
    have hGtyWd : WellDenotedV V ρ gtyA := by
      dsimp only [gtyA]
      rw [List.append_assoc, mkPisAV_append]
      exact wellDenotedV_mkPisAV_uniform_bit hbitIff hPreAllBit
        (fun i p hp pre hsp => prefix_preDomWd u h φ rb core i p hp ρ pre hsp)
        (fun preVals hsp => (hTailInfo preVals hsp).1)
        (fun hℓ0 preVals hsp => (hTailInfo preVals hsp).2.1 hℓ0)
    have hGtyVal : interp V ρ gtyA =
        piTeleR ℓ (teleOfFields ρ (core.preBs.map (·.2.2))) (fun preVals =>
          let pVals := preVals.take spec.nP
          let slotVs := preVals.drop spec.nP
          let psC := cd.dsAs.map (interp V (consList pVals ρ))
          let ρc := consList psC ρ
          piTeleR ℓ (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
            piR ℓ (app (cd.D.carrier ψ ρc cd.mc) (tupW (cd.D.u cd.mc ψ) is)) (fun y =>
              appList (slotVs.getD cd.mSlot pt) (is ++ [y])))) := by
      dsimp only [gtyA]
      rw [List.append_assoc, mkPisAV_append, ← piTeleR_teleOfFields_eq_mkPisAV (ℓ := ℓ) (fun d hd => by
        rw [hPreAllBit d hd]; exact hbitIff)]
      refine piTeleR_congr ℓ (teleOfFields ρ (core.preBs.map (·.2.2))) fun preVals hsp => ?_
      exact (hTailInfo preVals ((fitsS_teleOfFields (V := V) (ρ := ρ)).mp hsp)).2.2
    exact ⟨hGtyWd, hGtyVal⟩
  let hJ := judgeSoundW_rulesJW u.mp
  have hCvRead : ∀ {cv0 cvA : ConstantVal md},
      ConstantValCheckJ (rulesJW (md := md)).toJudgements env cv0 cvA →
      ∃ (tyA : AnnotTerm) (uL : Level),
        cvA.type.hasFvar = false ∧ cvA.type.looseBVarsBounded 0 = true ∧
        denoteMeta m.acval env φ 0 cvA.type = some tyA ∧
        Term.bvarsBelow 0 tyA.erase ∧
        ∀ ρ : Nat → V, WellDenotedV V ρ tyA ∧ interp V ρ tyA ∈ˢ (univ (uL.eval φ) : V) := by
    intro cv0 cvA hchk
    obtain ⟨hnfA, _, _, hlbA⟩ := ConstantValCheckJ.typeWF (judgeFrames_rulesJ env) hchk
    obtain ⟨type', ⟨_, _, _, _, _, _, _, _, _, stype, uL, hinf, hsort⟩, hcvEq⟩ := hchk
    have htyEq : cvA.type = type' := by rw [hcvEq]
    rw [← htyEq] at hinf
    have hwsA : Expr.WScoped 0 cvA.type := Expr.WScoped.of_not_hasFvar hnfA
    have hlvA : Expr.LeavesBounded cvA.type := fun l hl => by
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfA] at hl; exact nomatch hl
    have hctxA : CtxOk m φ 0 [] cvA.type := ⟨rfl, fun l hl => by
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfA] at hl; exact nomatch hl⟩
    obtain ⟨tyA, htyDen⟩ := hJ.accepted φ hinf hwsA hlbA hlvA
    have hSort := sortRowJ (sortClaim_rulesJ_of u.mp φ) hinf hsort hwsA hlbA hlvA hctxA htyDen
    exact ⟨tyA, uL, hnfA, hlbA, htyDen, denoteMeta_bvarsBelow m hwsA hlbA htyDen, fun ρ => hSort ρ (Sat_nil V ρ)⟩
  have hArmsOut : ∃ (uC : Nat) (tyRA : AnnotTerm),
      (∀ ρ : Nat → V, interp V ρ gtyA ∈ˢ (univ uC : V)) ∧
      denoteMeta m.acval env φ 0 r.cv.type = some tyRA ∧
      ∀ ρ : Nat → V, WellDenotedV V ρ tyRA ∧ interp V ρ tyRA = interp V ρ gtyA := by
    rcases hTypeArms with ⟨cvG, _, _, _, hCvG, hEqOrDe, _, hrEqG⟩ | ⟨_, _, _, _, hWrap, hLf, hrEqRi⟩
    · obtain ⟨tyGA, uG, hnfG, hlbG, htyGDen, hbvG, htyGSem⟩ := hCvRead hCvG
      have hEqG : ∀ ρ : Nat → V, interp V ρ tyGA = interp V ρ gtyA := by
        rcases hEqOrDe with hpw | ⟨hde, _⟩
        · have hdenEq : tyGA = gtyA :=
            Option.some.inj (htyGDen.symm.trans ((denoteMeta_of_exprEqPW hpw.symm).trans hgtyDen0))
          intro ρ; rw [hdenEq]
        · intro ρ
          have hfa : Rules.Frame 0 gty := ⟨Expr.WScoped.of_not_hasFvar hgtySyn.1, hgtySyn.2, fun l hl => by
            rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hgtySyn.1] at hl; exact nomatch hl⟩
          have hfb : Rules.Frame 0 cvG.type := ⟨Expr.WScoped.of_not_hasFvar hnfG, hlbG, fun l hl => by
            rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfG] at hl; exact nomatch hl⟩
          have hdeEq := defeq_pointwise_of_envModelM u.mp (σ := fun _ => pt) hde hfa hfb hgtyDen0 htyGDen
            (hGtyASem _).1 (htyGSem _).1 (fun l hl => by
              rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hgtySyn.1,
                Expr.fvarLeaves_eq_nil_of_not_hasFvar hnfG] at hl; exact nomatch hl)
          have h1 := interp_fvar_frame_eq_consList hbvGtyA (fun _ => pt) ρ
          have h2 := interp_fvar_frame_eq_consList hbvG (fun _ => pt) ρ
          simp only [List.range_zero, List.map_nil, consList_nil] at h1 h2
          exact (h2.symm.trans (hdeEq.symm.trans h1))
      refine ⟨uG.eval φ, tyGA, fun ρ => by rw [← hEqG ρ]; exact (htyGSem ρ).2,
        hrEqG ▸ htyGDen, fun ρ => ⟨(htyGSem ρ).1, hEqG ρ⟩⟩
    · obtain ⟨tyRiA, uRi, _, _, htyRiDen, _, htyRiSem⟩ := hCvRead hCvRi
      obtain ⟨da, hdaDen, hAW⟩ := wrapRel_read (fun _ _ h => h) u.mp.defn_reads hWrap hLf hgtyDen0
      have hdaEq : da = tyRiA := Option.some.inj (hdaDen.symm.trans htyRiDen)
      rw [hdaEq] at hAW
      have hEqRi : ∀ ρ : Nat → V, interp V ρ tyRiA = interp V ρ gtyA := fun ρ =>
        (hAW.sem ρ (hGtyASem ρ).1).2.symm
      refine ⟨uRi.eval φ, tyRiA, fun ρ => by rw [← hEqRi ρ]; exact (htyRiSem ρ).2,
        hrEqRi ▸ htyRiDen, fun ρ => ⟨(htyRiSem ρ).1, hEqRi ρ⟩⟩
  obtain ⟨uC, tyRA, huC, htyRADen, htyRASem⟩ := hArmsOut
  exact ⟨gty, gtyA, uC, hgty, hgtySyn.1, hgtySyn.2, hgtyDen0, hbvGtyA, rfl,
    fun ρ => (hGtyASem ρ).1, huC, fun ρ => (hGtyASem ρ).2, ⟨r, tyRA, hrGet, htyRADen, htyRASem⟩⟩

/-- Construct `PrefixAndRecTyData` for every `u`, `h`, `φ`, `rb`. -/
theorem prefixAndRecTyData_exists_of {μ : CheckMode} {env env₂ : Env md}
    {spec : UniformBlockSpec md} {w : UniformRecsWitness md}
    (u : EnvModelU V μ env) (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ w)
    (φ : LevelParam → Nat) (rb : RootBlockData u h φ)
    (hCls : ∀ {c : Nat}, c < w.g.cls.length → Nonempty (ClassDatum u h φ rb c))
    (hCtor : ∀ {c : Nat}, c < w.g.cls.length → (cd : ClassDatum u h φ rb c) → ∀ {j : Nat},
      j < cd.D.nctors cd.mc → Nonempty (CtorDatum u h φ rb cd j))
    (hRfs : ∀ {c : Nat}, c < w.g.cls.length → (cd : ClassDatum u h φ rb c) →
      ∀ {j : Nat} (ctd : CtorDatum u h φ rb cd j) {i t tl : Nat}, i < ctd.x.nF →
      ctd.x.kinds[i]? = some (ClassField.recursive t tl) →
      (cdT : ClassDatum u h φ rb t) →
      Nonempty (RecFieldSem u h φ rb cd ctd i t tl cdT)) :
    Nonempty (PrefixAndRecTyData u h φ rb) := by
  let core : PrefixSlotsCore u h φ rb := Classical.choice (prefixSlotsCore_exists_of u h φ rb hCls hCtor hRfs)
  let K := w.g.cls.length
  have hRecOne : ∀ c (hc : c < K),
      let cd := core.cdOf c hc
      let ψ := Level.substFn φ cd.cvC.levelParams cd.ci.lvls
      let ℓ := w.g.elim.eval φ
      let bit := pwBit φ (Ix.Kernel.Level.zeronessOf w.g.elim)
      ∃ (gty : Expr md) (gtyA : AnnotTerm) (uC : Nat),
        Ix.Kernel.classGenRecTy w.g c = some gty ∧
        gty.hasFvar = false ∧
        gty.looseBVarsBounded 0 = true ∧
        denoteMeta u.mp.base2.acval env φ 0 gty = some gtyA ∧
        Term.bvarsBelow 0 gtyA.erase ∧
        gtyA = mkPisAV
          (core.preBs ++
           (cd.idxBs.zipIdx.map fun p => (0, bit, p.1.2.2.liftN w.g.slots.length p.2)) ++
           [(0, bit, AnnotTerm.mkAppN (u.mp.base2.acval cd.ci.ind ψ)
             (cd.dsAs.map (·.liftN (w.g.slots.length + cd.ci.nIdx) 0) ++
               (List.range cd.ci.nIdx).map fun i => AnnotTerm.bvar (cd.ci.nIdx - 1 - i)))])
          (AnnotTerm.mkAppN
            (.bvar (core.preBs.length + cd.ci.nIdx - (spec.nP + cd.mSlot)))
            ((List.range cd.ci.nIdx).map (fun i => AnnotTerm.bvar (cd.ci.nIdx - i)) ++ [.bvar 0])) ∧
        (∀ ρ : Nat → V, WellDenotedV V ρ gtyA) ∧
        (∀ ρ : Nat → V, interp V ρ gtyA ∈ˢ (univ uC : V)) ∧
        (∀ ρ : Nat → V,
          interp V ρ gtyA =
            piTeleR ℓ (teleOfFields ρ (core.preBs.map (·.2.2))) (fun preVals =>
              let pVals := preVals.take spec.nP
              let slotVs := preVals.drop spec.nP
              let psC := cd.dsAs.map (interp V (consList pVals ρ))
              let ρc := consList psC ρ
              piTeleR ℓ (teleOfFields (consList pVals ρ) (cd.idxBs.map (·.2.2))) (fun is =>
                piR ℓ (app (cd.D.carrier ψ ρc cd.mc) (tupW (cd.D.u cd.mc ψ) is)) (fun y =>
                  appList (slotVs.getD cd.mSlot pt) (is ++ [y]))))) ∧
        (∃ r tyRA, spec.recs[c]? = some r ∧
          denoteMeta u.mp.base2.acval env φ 0 r.cv.type = some tyRA ∧
          ∀ ρ : Nat → V, WellDenotedV V ρ tyRA ∧ interp V ρ tyRA = interp V ρ gtyA) :=
    fun c hc => prefix_recTy_one u h φ rb core c hc
  let gtyOf : (c : Nat) → c < K → Expr md := fun c hc => (hRecOne c hc).choose
  let gtyAOf : (c : Nat) → c < K → AnnotTerm := fun c hc => (hRecOne c hc).choose_spec.choose
  let uOf : (c : Nat) → c < K → Nat := fun c hc => (hRecOne c hc).choose_spec.choose_spec.choose
  let sUniv : Nat := (List.range K).foldl
    (fun acc c => if hc : c < K then Nat.max acc (uOf c hc) else acc) 0
  have huLe : ∀ c (hc : c < K), uOf c hc ≤ sUniv := by
    have hfold_ge : ∀ (l : List Nat) (init : Nat),
        init ≤ l.foldl (fun acc c => if hc : c < K then Nat.max acc (uOf c hc) else acc) init ∧
        ∀ x ∈ l, ∀ (hx : x < K),
          uOf x hx ≤ l.foldl (fun acc c => if hc : c < K then Nat.max acc (uOf c hc) else acc) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
      | cons a l ih =>
        intro init
        simp only [List.foldl_cons]
        let init' := if ha : a < K then Nat.max init (uOf a ha) else init
        have hstep : init ≤ init' := by
          dsimp only [init']
          split
          · exact Nat.le_max_left _ _
          · exact Nat.le_refl _
        obtain ⟨h1, h2⟩ := ih init'
        refine ⟨Nat.le_trans hstep h1, fun x hx hxLt => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hmax : uOf x hxLt ≤ init' := by dsimp only [init']; rw [dif_pos hxLt]; exact Nat.le_max_right _ _
          exact Nat.le_trans hmax h1
        · exact h2 x hx' hxLt
    intro c hc
    exact (hfold_ge (List.range K) 0).2 c (List.mem_range.mpr hc) hc
  refine ⟨{
    cdOf := core.cdOf
    hCtorsLen := core.hCtorsLen
    ctdOf := core.ctdOf
    rfsOf := core.rfsOf
    minSlotOf := core.minSlotOf
    hMinSlotOf := fun c hc j hj =>
      let ⟨h1, h2, h3, h4, _⟩ := core.hMinSlotSpec c hc j hj; ⟨h1, h2, h3, h4⟩
    hFindCtor := core.hFindCtor
    preBs := core.preBs
    hPreLen := core.hPreLen
    hPreLenEq := core.hPreLenEq
    hPreOk := core.hPreOk
    hPrePar := core.hPrePar
    hMotSlot := fun c hc => prefix_motSlot u h φ rb core c hc
    hMinSlot := fun c hc j hj => prefix_minSlot u h φ rb core c hc j hj
    gtyOf := gtyOf
    gtyAOf := gtyAOf
    sUniv := sUniv
    hRecTy := fun c hc => by
      obtain ⟨h1, h2, h3, h4, h5, _, h6, h7, h8, h9⟩ := (hRecOne c hc).choose_spec.choose_spec.choose_spec
      exact ⟨h1, h2, h3, h4, h5, h6, fun ρ => univ_mono (huLe c hc) _ (h7 ρ), h8, h9⟩
    hGtyAShape := fun c hc => (hRecOne c hc).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  }⟩


end PrefixAndRecTySection

end Ix.Kernel.Model.Uniform
