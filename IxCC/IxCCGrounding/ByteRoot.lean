import IxCCGrounding.PcProp
import IxCCGrounding.RootCheckExt
import IxCCGrounding.WordCanon
import IxCCGrounding.WordCheck

/-!
# Root soundness for `ByteArray`-input roots (`IxCCGrounding.ByteRoot`)

Extends the Pc-Prop grounding theorem (`IxCCGrounding.PcProp.rootSound_678AGpWPP_of_check`)
from `Nat`/enumeration argument lists (`FoArgs`) to a single canonical `ByteArray` input
(`byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs` ↔ `byteArrayE sch κ bs`).

Main components (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

* `u8TypeSlot sch` — canonical type-parameter slot `Slot.val (.irr (some (.const (sch.word .w8).ind [])) [] [])`
  for `Array.mk.{0} UInt8` and `List.{nil,cons}.{0} UInt8`.
* `ByteArrayCtors` / `byteArrayCtorsB` / `byteArrayCtors_of_check` — checked provenance facts
  for `UInt8` (`WidthFacts` + `EqBasis`) and the four container constructors
  (`List.nil`, `List.cons`, `Array.mk`, `ByteArray.mk`).
* `relV_byteListVal` and `relV_byteArrayVal` — provenance relation `RelV` between the canonical
  `Src.Value` built by `byteArrayVal?` and the canonical model set `byteArraySet` (via
  `WordCanon.relV_mkWord`, `WordBridge.ofNat_tow`, `RelV.irr`, and `RelV.con`).
* `rootSound_coreWK_byte`, `rootSound_678ASWPP_byte`, `rootSound_678AGWPP_byte`,
  `rootSound_678AGWPP_byte_of_check`, and `rootSound_678AGpWPP_byte_of_check` — full
  canonicity-free, `selEnv`-retyped root soundness for `ByteArray → res` roots (`res : FoTy`).
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels Width)

universe w

/-! ## Canonical type-parameter slot and constructor-provenance check -/

/-- Canonical erased type-parameter slot carrying `UInt8` for `List.{0} UInt8` and
`Array.{0} UInt8`. -/
def u8TypeSlot (sch : ExtSchema) : Slot :=
  .val (.irr (some (.const (sch.word .w8).ind [])) [] [])

/-- **Provenance facts for canonical `ByteArray` values**: `Eq` basis, width-8 word tower
facts (`WidthFacts` aligned with `(sch.word .w8).ofNat`), and constructor entries + `Ok'`
clauses for `List.nil`, `List.cons`, `Array.mk`, and `ByteArray.mk`. -/
structure ByteArrayCtors (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) (Ok' : CId → Levels → Prop) : Prop where
  eqBasis : EqBasis env
  w8 : ∃ tk : TowKeys, WidthFacts p env κ lpsOf S .w8 tk ∧ tk.ofNat = κ (sch.word .w8).ofNat
  nilMem : S sch.list.nilCtor
  nilCtor : ∃ cv : ConstantVal .anon, env.find? (κ sch.list.nilCtor) = some (.ctorInfo cv 1 0)
  nilOk : lpsOf sch.list.nilCtor = [] ∨ Ok' sch.list.nilCtor [0]
  consMem : S sch.list.consCtor
  consCtor : ∃ cv : ConstantVal .anon, env.find? (κ sch.list.consCtor) = some (.ctorInfo cv 1 2)
  consOk : lpsOf sch.list.consCtor = [] ∨ Ok' sch.list.consCtor [0]
  arrMem : S sch.byteArray.arrayMkCtor
  arrCtor : ∃ cv : ConstantVal .anon, env.find? (κ sch.byteArray.arrayMkCtor) = some (.ctorInfo cv 1 1)
  arrOk : lpsOf sch.byteArray.arrayMkCtor = [] ∨ Ok' sch.byteArray.arrayMkCtor [0]
  baMem : S sch.byteArray.mkCtor
  baCtor : ∃ cv : ConstantVal .anon, env.find? (κ sch.byteArray.mkCtor) = some (.ctorInfo cv 0 1)
  baLps : lpsOf sch.byteArray.mkCtor = []

/-- Boolean check for `OkIn p ann Inst c ls` (local to `ByteRoot`). -/
private def byteOkInB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels))
    (c : CId) (ls : Levels) : Bool :=
  (ls.length == lvlsOf p c) &&
  (match constClass ann c with
   | some r => r.irrAt ls == false
   | none => false) &&
  decide ((c, ls) ∈ Inst)

private theorem byteOkIn_of_check {p : Program} {ann : IxCC.Src.Relevance.Ann}
    {Inst : List (CId × Levels)} {c : CId} {ls : Levels}
    (h : byteOkInB p ann Inst c ls = true) : OkIn p ann Inst c ls := by
  unfold byteOkInB at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hr⟩, hm⟩ := h
  refine ⟨⟨hl, ?_⟩, hm⟩
  split at hr
  · rename_i r hc
    exact ⟨r, hc, by simpa using hr⟩
  · cases hr

/-- Boolean check that `env.find? k` is a constructor with `np` parameters and `nf` fields. -/
def ctorStoredB (env : KEnv) (k : KKey) (np nf : Nat) : Bool :=
  match env.find? k with
  | some (.ctorInfo _ np' nf') => np' == np && nf' == nf
  | _ => false

theorem ctorStored_of_check {env : KEnv} {k : KKey} {np nf : Nat}
    (h : ctorStoredB env k np nf = true) :
    ∃ cv : ConstantVal .anon, env.find? k = some (.ctorInfo cv np nf) := by
  unfold ctorStoredB at h
  split at h
  · rename_i cv np' nf' hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨cv, hf⟩
  · cases h

/-- Boolean check for `ByteArrayCtors p env sch κ lpsOf (· ∈ Sl) (OkIn p ann Inst)`. -/
def byteArrayCtorsB (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (ann : IxCC.Src.Relevance.Ann) (Sl : List CId)
    (Inst : List (CId × Levels)) : Bool :=
  eqBasisB env &&
  (match towKeys? p κ .w8 with
   | some tk =>
     widthB p env κ lpsOf Sl .w8 &&
     decide (tk.ofNat = κ (sch.word .w8).ofNat)
   | none => false) &&
  decide (sch.list.nilCtor ∈ Sl) &&
  ctorStoredB env (κ sch.list.nilCtor) 1 0 &&
  (lpsOf sch.list.nilCtor == [] || byteOkInB p ann Inst sch.list.nilCtor [0]) &&
  decide (sch.list.consCtor ∈ Sl) &&
  ctorStoredB env (κ sch.list.consCtor) 1 2 &&
  (lpsOf sch.list.consCtor == [] || byteOkInB p ann Inst sch.list.consCtor [0]) &&
  decide (sch.byteArray.arrayMkCtor ∈ Sl) &&
  ctorStoredB env (κ sch.byteArray.arrayMkCtor) 1 1 &&
  (lpsOf sch.byteArray.arrayMkCtor == [] || byteOkInB p ann Inst sch.byteArray.arrayMkCtor [0]) &&
  decide (sch.byteArray.mkCtor ∈ Sl) &&
  ctorStoredB env (κ sch.byteArray.mkCtor) 0 1 &&
  (lpsOf sch.byteArray.mkCtor == [])

theorem byteArrayCtors_of_check {p : Program} {env : KEnv} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {Inst : List (CId × Levels)}
    (h : byteArrayCtorsB p env sch κ lpsOf ann Sl Inst = true) :
    ByteArrayCtors p env sch κ lpsOf (· ∈ Sl) (OkIn p ann Inst) := by
  unfold byteArrayCtorsB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hEq, hW⟩, hNilM⟩, hNilC⟩, hNilOk⟩, hConsM⟩, hConsC⟩, hConsOk⟩,
    hArrM⟩, hArrC⟩, hArrOk⟩, hBaM⟩, hBaC⟩, hBaLps⟩ := h
  cases htk : towKeys? p κ .w8 with
  | none => rw [htk] at hW; cases hW
  | some tk =>
    rw [htk] at hW
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hW
    exact
      { eqBasis := eqBasis_of_check hEq
        w8 := ⟨tk, width_of hW.1 htk, hW.2⟩
        nilMem := hNilM
        nilCtor := ctorStored_of_check hNilC
        nilOk := hNilOk.imp id byteOkIn_of_check
        consMem := hConsM
        consCtor := ctorStored_of_check hConsC
        consOk := hConsOk.imp id byteOkIn_of_check
        arrMem := hArrM
        arrCtor := ctorStored_of_check hArrC
        arrOk := hArrOk.imp id byteOkIn_of_check
        baMem := hBaM
        baCtor := ctorStored_of_check hBaC
        baLps := hBaLps }

/-! ## `RelV` for canonical `List UInt8` and `ByteArray` values -/

section RelByteArray

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

private theorem den_const_param1_zero {M : Model V env} (hcv : CvalParams M)
    {ρ : BVarIdx → V} {n : KKey} {ci : ConstantInfo .anon} {p q : LevelParam}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [p]) :
    Denotes M.cval env (fun _ => 0) ρ (.const n [.param q]) (M.cval n (fun _ => 0)) := by
  have hc := Denotes.const (cval := M.cval) (env := env) (φ := fun _ => 0) (ρ := ρ)
    (us := [.param q]) hf (by rw [hl]; rfl)
  have heq : M.cval n (Level.substFn (fun _ => 0) ci.toConstantVal.levelParams [.param q]) =
      M.cval n (fun _ => 0) :=
    hcv n ci hf _ _ fun r hr => by
      rw [hl, List.mem_singleton] at hr; subst hr
      rw [hl]; simp [Level.substFn, Level.eval]
  rwa [heq] at hc

private theorem const0_mem_univ1 (M : Model V env) {n : KKey} {ci : ConstantInfo .anon}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [])
    (hty : ci.toConstantVal.type = .sort (.succ .zero))
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    Denotes M.cval env φ ρ (.const n []) (M.cval n φ) ∧ M.cval n φ ∈ˢ (univ 1 : V) := by
  refine ⟨(den_const0 hf hl).mpr rfl, ?_⟩
  obtain ⟨T, hT, hm⟩ := mem_key M hf φ (fun _ => empty)
  rw [hty] at hT
  have hTe := den_sort.mp hT
  simpa [Level.eval] using hTe ▸ hm

private theorem lvAt_zero_singleton (lps : List Nat) : LvAt (fun _ => 0) lps [0] := by
  intro i _ _
  cases i <;> rfl

private theorem lvAt_nil (φ : LevelParam → Nat) : LvAt φ [] [] := by
  intro i _ h; simp at h

private theorem relSlot_u8Type {strict : Bool} {M : Model V env} {p : Program} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {S : CId → Prop} {Ok' : CId → Levels → Prop}
    (hW8 : WordTypeStored env κ (sch.word .w8)) (φ : LevelParam → Nat) :
    RelSlotS strict M p κ lpsOf S Ok' (u8TypeSlot sch) (M.cval (κ (sch.word .w8).ind) φ) := by
  obtain ⟨ciU8, hfU8, hlU8, _⟩ := hW8.ty
  exact .val (.irr (lps := []) (σ := []) (ρk := fun _ => empty) (lvAt_nil φ) .nil
    (.const rfl fun _ _ _ hu _ => by simp at hu)
    ((den_const0 hfU8 hlU8).mpr rfl))

private theorem byte_mem_u8 (M : Model V env) {sch : ExtSchema} {κ : CId → KKey}
    (hNat : NatTypeStored env) (hW8 : WordTypeStored env κ (sch.word .w8))
    (φ : LevelParam → Nat) (b : UInt8) :
    app (M.cval (κ (sch.word .w8).ofNat) φ) (litSet M φ b.toNat) ∈ˢ
      M.cval (κ (sch.word .w8).ind) φ := by
  have hF := natFacts M hNat.1 φ
  obtain ⟨ciO, mb, hfO, hlO, htyO⟩ := hW8.ofNat
  obtain ⟨ciU8, hfU8, hlU8, _⟩ := hW8.ty
  obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfO φ (fun _ => empty)
  rw [htyO] at hTpi
  obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi ((hF.natD _ _).mpr rfl) hm (lit_mem M hF b.toNat)
  rwa [(den_const0 hfU8 hlU8).mp hB] at hmem

/-- **`RelVS` for `byteListVal?`**, in either mode: the canonical `Src.Value` for
`bs : List UInt8` relates to
`byteListSet M sch κ φ bs`, and `byteListSet M sch κ φ bs ∈ˢ List.{0} UInt8`. -/
theorem relV_byteListVal {strict : Bool} (M : Model V env) (hcv : CvalParams M) (hacc : NatAccel M)
    (hgr : GradedLaw M.cval env)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok' : CId → Levels → Prop}
    (hNat : NatTypeStored env)
    (hBA : ByteArrayTypeStored env κ sch.list (sch.word .w8) sch.byteArray)
    (hC : ByteArrayCtors p env sch κ lpsOf S Ok')
    (φ : LevelParam → Nat) :
    ∀ {bs : List UInt8} {vl : Value},
      byteListVal? p sch (u8TypeSlot sch) bs = some vl →
      RelVS strict M p κ lpsOf S Ok' vl (byteListSet M sch κ φ bs) ∧
      byteListSet M sch κ φ bs ∈ˢ
        app (M.cval (κ sch.list.ind) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)
  | [], vl, h => by
    simp only [byteListVal?, Option.some.injEq] at h
    subst h
    obtain ⟨ciU8, hfU8, hlU8, htyU8⟩ := hBA.u8.ty
    obtain ⟨ciLI, uLI, _, hfLI, hlLI, _⟩ := hBA.list.ind
    obtain ⟨ciN, uN, mN, hfN, hlN, htyN⟩ := hBA.list.nilCtor
    obtain ⟨cvN, hfNc⟩ := hC.nilCtor
    rw [hfN] at hfNc
    cases hfNc
    have ⟨_, hU8U⟩ := const0_mem_univ1 M hfU8 hlU8 htyU8 φ (fun _ => empty)
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
        (.sort (.succ (.param uN))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvN.type
        [M.cval (κ (sch.word .w8).ind) φ]
        (push (M.cval (κ (sch.word .w8).ind) φ) (fun _ => empty))
        (.app (.const (κ sch.list.ind) [.param uN]) (.bvar 0)) := by
      rw [show cvN.type = _ from htyN]
      exact .cons hU hU8U .nil
    have hRel : RelVS strict M p κ lpsOf S Ok' (.con sch.list.nilCtor [0] [u8TypeSlot sch] [])
        (byteListSet M sch κ φ []) := by
      have h := RelVS.con (strict := strict) (M := M) (p := p) (κ := κ)
        (lpsOf := lpsOf) (S := S) (Ok := Ok')
        (c := sch.list.nilCtor) (ls := [0]) (ps := [u8TypeSlot sch]) (fs := [])
        (φ := fun _ => 0) (cvC := cvN) (np := 1) (nf := 0)
        (Ps := [M.cval (κ (sch.word .w8).ind) φ]) (Fs := [])
        hC.nilMem (lvAt_zero_singleton _) hfN rfl rfl
        (.cons (relSlot_u8Type hBA.u8 φ) .nil) .nil hFit hC.nilOk
      simpa [byteListSet] using h
    refine ⟨hRel, ?_⟩
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfN (fun _ => 0) (fun _ => empty)
    rw [htyN] at hTpi
    obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi hU hm hU8U
    have hB' : Denotes M.cval env (fun _ => 0)
        (push (M.cval (κ (sch.word .w8).ind) φ) (fun _ => empty))
        (.app (.const (κ sch.list.ind) [.param uN]) (.bvar 0))
        (app (M.cval (κ sch.list.ind) (fun _ => 0)) (M.cval (κ (sch.word .w8).ind) φ)) :=
      .app (den_const_param1_zero hcv hfLI hlLI) .bvar
    rwa [Denotes_functional hB hB'] at hmem
  | b :: bs, vl, h => by
    simp only [byteListVal?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨vb, hvb, vt, hvt, rfl⟩ := h
    obtain ⟨hRelT, hMemT⟩ := relV_byteListVal (strict := strict) M hcv hacc hgr hNat hBA hC φ hvt
    obtain ⟨tk, hW8, hOfNatKey⟩ := hC.w8
    obtain ⟨kB, kR, kS, hB⟩ := hW8.bridge
    obtain ⟨ta, hT⟩ := hW8.tower
    have hlt : b.toNat < Width.w8.size := b.toBitVec.isLt
    have hRelB : RelVS strict M p κ lpsOf S Ok' vb
        (app (M.cval (κ (sch.word .w8).ofNat) φ) (litSet M φ b.toNat)) := by
      have htw := relV_mkWord (strict := strict) (M := M) (Ok := Ok') hacc hNat.1 hgr hB hT hW8.pins hW8.inS
        hlt hvb φ
      have hof := ofNat_tow M hacc hNat.1 hC.eqBasis hB φ b.toNat
      rw [Nat.mod_eq_of_lt hlt, hOfNatKey] at hof
      rwa [← hof] at htw
    have hMemB := byte_mem_u8 M hNat hBA.u8 φ b
    obtain ⟨ciU8, hfU8, hlU8, htyU8⟩ := hBA.u8.ty
    obtain ⟨ciLI, uLI, _, hfLI, hlLI, _⟩ := hBA.list.ind
    obtain ⟨ciC, uC, m1, m2, m3, hfC, hlC, htyC⟩ := hBA.list.consCtor
    obtain ⟨cvC, hfCc⟩ := hC.consCtor
    rw [hfC] at hfCc
    cases hfCc
    have ⟨_, hU8U⟩ := const0_mem_univ1 M hfU8 hlU8 htyU8 φ (fun _ => empty)
    let U8 := M.cval (κ (sch.word .w8).ind) φ
    let Xb := app (M.cval (κ (sch.word .w8).ofNat) φ) (litSet M φ b.toNat)
    let Xt := byteListSet M sch κ φ bs
    have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
        (.sort (.succ (.param uC))) (univ 1) := by
      rw [den_sort]; simp [Level.eval]
    have hListT : ∀ (i : Nat) (ρ' : BVarIdx → V), ρ' i = U8 →
        Denotes M.cval env (fun _ => 0) ρ'
          (.app (.const (κ sch.list.ind) [.param uC]) (.bvar i))
          (app (M.cval (κ sch.list.ind) (fun _ => 0)) U8) := fun i ρ' hi =>
      .app (den_const_param1_zero hcv hfLI hlLI) (den_bvar.mpr hi.symm)
    have hFit : Fits M.cval env (fun _ => 0) (fun _ => empty) cvC.type
        ([U8] ++ [Xb, Xt])
        (push Xt (push Xb (push U8 (fun _ => empty))))
        (.app (.const (κ sch.list.ind) [.param uC]) (.bvar 2)) := by
      rw [show cvC.type = _ from htyC]
      exact .cons hU hU8U (.cons .bvar hMemB (.cons (hListT 1 _ rfl) hMemT .nil))
    have hRel : RelVS strict M p κ lpsOf S Ok' (.con sch.list.consCtor [0] [u8TypeSlot sch] [vb, vt])
        (byteListSet M sch κ φ (b :: bs)) := by
      have h := RelVS.con (strict := strict) (M := M) (p := p) (κ := κ)
        (lpsOf := lpsOf) (S := S) (Ok := Ok')
        (c := sch.list.consCtor) (ls := [0]) (ps := [u8TypeSlot sch]) (fs := [vb, vt])
        (φ := fun _ => 0) (cvC := cvC) (np := 1) (nf := 2)
        (Ps := [U8]) (Fs := [Xb, Xt])
        hC.consMem (lvAt_zero_singleton _) hfC rfl rfl
        (.cons (relSlot_u8Type hBA.u8 φ) .nil)
        (.cons hRelB (.cons hRelT .nil)) hFit hC.consOk
      simpa [byteListSet, U8, Xb, Xt] using h
    refine ⟨hRel, ?_⟩
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfC (fun _ => 0) (fun _ => empty)
    rw [htyC] at hTpi
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi hU hm hU8U
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 .bvar hm1 hMemB
    obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 (hListT 1 _ rfl) hm2 hMemT
    rwa [Denotes_functional hB3 (hListT 2 _ rfl)] at hm3

/-- **`RelVS` for `byteArrayVal?`**, in either mode: the canonical `Src.Value` for
`bs : List UInt8` relates to
`byteArraySet M sch κ φ bs`, and `byteArraySet M sch κ φ bs ∈ˢ ByteArray`. -/
theorem relV_byteArrayVal (M : Model V env) (hcv : CvalParams M) (hacc : NatAccel M)
    (hgr : GradedLaw M.cval env)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {S : CId → Prop} {Ok' : CId → Levels → Prop}
    (hNat : NatTypeStored env)
    (hBA : ByteArrayTypeStored env κ sch.list (sch.word .w8) sch.byteArray)
    (hC : ByteArrayCtors p env sch κ lpsOf S Ok')
    (φ : LevelParam → Nat) {bs : List UInt8} {vBa : Value}
    (h : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    (strict : Bool := false) :
    RelVS strict M p κ lpsOf S Ok' vBa (byteArraySet M sch κ φ bs) ∧
    byteArraySet M sch κ φ bs ∈ˢ M.cval (κ sch.byteArray.ind) φ := by
  simp only [byteArrayVal?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨vl, hvl, rfl⟩ := h
  obtain ⟨hRelL, hMemL⟩ := relV_byteListVal (strict := strict) M hcv hacc hgr hNat hBA hC φ hvl
  obtain ⟨ciU8, hfU8, hlU8, htyU8⟩ := hBA.u8.ty
  obtain ⟨ciLI, uLI, _, hfLI, hlLI, _⟩ := hBA.list.ind
  obtain ⟨ciAI, uAI, _, hfAI, hlAI, _⟩ := hBA.arrayInd
  obtain ⟨ciAM, uAM, m1, m2, hfAM, hlAM, htyAM⟩ := hBA.arrayMk
  obtain ⟨ciBI, hfBI, hlBI, _⟩ := hBA.baInd
  obtain ⟨ciBM, mB, hfBM, hlBM, htyBM⟩ := hBA.baMk
  obtain ⟨cvAM, hfAMc⟩ := hC.arrCtor
  rw [hfAM] at hfAMc; cases hfAMc
  obtain ⟨cvBM, hfBMc⟩ := hC.baCtor
  rw [hfBM] at hfBMc; cases hfBMc
  have ⟨_, hU8U⟩ := const0_mem_univ1 M hfU8 hlU8 htyU8 φ (fun _ => empty)
  let U8 := M.cval (κ (sch.word .w8).ind) φ
  let XL := byteListSet M sch κ φ bs
  let XArr := app (app (M.cval (κ sch.byteArray.arrayMkCtor) (fun _ => 0)) U8) XL
  -- Step 1: `Array.mk.{0} UInt8 vl`
  have hU : Denotes M.cval env (fun _ => 0) (fun _ => empty)
      (.sort (.succ (.param uAM))) (univ 1) := by
    rw [den_sort]; simp [Level.eval]
  have hDomL : Denotes M.cval env (fun _ => 0) (push U8 (fun _ => empty))
      (.app (.const (κ sch.list.ind) [.param uAM]) (.bvar 0))
      (app (M.cval (κ sch.list.ind) (fun _ => 0)) U8) :=
    .app (den_const_param1_zero hcv hfLI hlLI) .bvar
  have hFitArr : Fits M.cval env (fun _ => 0) (fun _ => empty) cvAM.type
      ([U8] ++ [XL])
      (push XL (push U8 (fun _ => empty)))
      (.app (.const (κ sch.byteArray.arrayInd) [.param uAM]) (.bvar 1)) := by
    rw [show cvAM.type = _ from htyAM]
    exact .cons hU hU8U (.cons hDomL hMemL .nil)
  have hRelArr : RelVS strict M p κ lpsOf S Ok' (.con sch.byteArray.arrayMkCtor [0] [u8TypeSlot sch] [vl])
      XArr := by
    have h1 := RelVS.con (strict := strict) (M := M) (p := p) (κ := κ)
      (lpsOf := lpsOf) (S := S) (Ok := Ok')
      (c := sch.byteArray.arrayMkCtor) (ls := [0]) (ps := [u8TypeSlot sch]) (fs := [vl])
      (φ := fun _ => 0) (cvC := cvAM) (np := 1) (nf := 1)
      (Ps := [U8]) (Fs := [XL])
      hC.arrMem (lvAt_zero_singleton _) hfAM rfl rfl
      (.cons (relSlot_u8Type hBA.u8 φ) .nil)
      (.cons hRelL .nil) hFitArr hC.arrOk
    simpa [XArr, U8, XL] using h1
  have hMemArr : XArr ∈ˢ app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) U8 := by
    obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfAM (fun _ => 0) (fun _ => empty)
    rw [htyAM] at hTpi
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTpi hU hm hU8U
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 hDomL hm1 hMemL
    have hCodA : Denotes M.cval env (fun _ => 0) (push XL (push U8 (fun _ => empty)))
        (.app (.const (κ sch.byteArray.arrayInd) [.param uAM]) (.bvar 1))
        (app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) U8) :=
      .app (den_const_param1_zero hcv hfAI hlAI) (den_bvar.mpr rfl)
    rwa [Denotes_functional hB2 hCodA] at hm2
  -- Step 2: `ByteArray.mk (Array.mk.{0} UInt8 vl)`
  have hDomA : Denotes M.cval env φ (fun _ => empty)
      (.app (.const (κ sch.byteArray.arrayInd) [.zero]) (.const (κ (sch.word .w8).ind) []))
      (app (M.cval (κ sch.byteArray.arrayInd) (fun _ => 0)) U8) :=
    .app ((den_const_zero1 hcv hfAI hlAI).mpr rfl) ((den_const0 hfU8 hlU8).mpr rfl)
  have hFitBa : Fits M.cval env φ (fun _ => empty) cvBM.type
      ([] ++ [XArr]) (push XArr (fun _ => empty)) (.const (κ sch.byteArray.ind) []) := by
    rw [show cvBM.type = _ from htyBM]
    exact .cons hDomA hMemArr .nil
  have hRelBa : RelVS strict M p κ lpsOf S Ok'
      (.con sch.byteArray.mkCtor [] [] [.con sch.byteArray.arrayMkCtor [0] [u8TypeSlot sch] [vl]])
      (byteArraySet M sch κ φ bs) := by
    have h1 := RelVS.con (strict := strict) (M := M) (p := p) (κ := κ)
      (lpsOf := lpsOf) (S := S) (Ok := Ok')
      (c := sch.byteArray.mkCtor) (ls := []) (ps := [])
      (fs := [.con sch.byteArray.arrayMkCtor [0] [u8TypeSlot sch] [vl]])
      (φ := φ) (cvC := cvBM) (np := 0) (nf := 1)
      (Ps := []) (Fs := [XArr])
      hC.baMem (by rw [hC.baLps]; exact lvAt_nil φ) hfBM rfl rfl
      .nil (.cons hRelArr .nil) hFitBa (.inl hC.baLps)
    simpa [byteArraySet, XArr, U8, XL] using h1
  refine ⟨hRelBa, ?_⟩
  obtain ⟨Tpi, hTpi, hm⟩ := mem_key M hfBM φ (fun _ => empty)
  rw [htyBM] at hTpi
  obtain ⟨B, hB, hmem⟩ := app_mem_den_pi hTpi hDomA hm hMemArr
  rwa [(den_const0 hfBI hlBI).mp hB] at hmem

end RelByteArray

/-! ## Root soundness theorems for `ByteArray → res` roots -/

section RootByte

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-- **Core root soundness for a single `ByteArray` input**: mirrors `Root.rootSound_coreWK`,
instantiating the single argument at `byteArrayVal?` / `byteArrayE`. -/
theorem rootSound_coreWK_byte (hL : LawsCore M) (hgr : GradedLaw M.cval env)
    {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {res : FoTy} {R Wd : Prop} {Kd : CId → Prop}
    (hG : GroundFactsWithK R Wd Kd p env κ lpsOf ann (· ∈ Sl))
    (hR : RootFactsExt p env sch κ ann (· ∈ Sl) root [.byteArray] res.toExt)
    {Ok' : CId → Levels → Prop} (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) Ok' k)
    (hOkR : Ok' root [])
    (hCtors : ByteArrayCtors p env sch κ lpsOf (· ∈ Sl) Ok')
    {bs : List UInt8} {vBa : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    {k : Nat} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hrun : IxCC.Src.run p k root [vBa] = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (.app (.const (κ root) []) (byteArrayE sch κ bs)) X) :
    Denotes M.cval env φ ρ eo X := by
  have hN := hG.natBasis
  have hF0 := natFacts M hN φ
  have hAll := hAllK k
  obtain ⟨ci, hfr, hlr, htr⟩ := hR.stored
  have hBaSt : ExtTypeStored p env sch κ (· ∈ Sl) .byteArray := hR.argTypes .byteArray (by simp)
  obtain ⟨hNatSt, hBA⟩ := hBaSt
  -- δ on the root
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := IxCC.Sem.Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hG.faith.stored root hR.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf root) [] := by rw [← hlps, hlr]; exact lvAt_nil φ
  have hrelf := hAll.evalConst [] root f φ hf hR.mem hOkR hlv
  -- unpack denotation of `root (byteArrayE bs)`
  obtain ⟨F, A, hFd, hAd, rfl⟩ := den_app.mp hX
  obtain rfl : F = M.cval (κ root) φ := (den_const0 hfr hlr).mp hFd
  obtain ⟨ciU, hfU, hlU, _⟩ := hBA.u8.ty
  obtain ⟨ciAM, _, _, _, hfAM, hlAM, _⟩ := hBA.arrayMk
  obtain ⟨ciBI, hfBI, hlBI, _⟩ := hBA.baInd
  obtain ⟨ciBM, _, hfBM, hlBM, _⟩ := hBA.baMk
  have hDenBa : Denotes M.cval env φ ρ (byteArrayE sch κ bs) (byteArraySet M sch κ φ bs) :=
    .app ((den_const0 hfBM hlBM).mpr rfl)
      (.app (.app ((den_const_zero1 hL.cval_params hfAM hlAM).mpr rfl) ((den_const0 hfU hlU).mpr rfl))
        ((byteListE_den M hL.cval_params hNatSt hBA φ ρ bs _).mpr rfl))
  obtain rfl : A = byteArraySet M sch κ φ bs := Denotes_functional hAd hDenBa
  -- provenance relation and domain membership for the `ByteArray` argument
  obtain ⟨hRelBa, hMemBa⟩ :=
    relV_byteArrayVal M hL.cval_params hL.nat_accel hgr hNatSt hBA hCtors φ hBa
  -- graph-regime application chain of length 1
  obtain ⟨TT, hTT, hmem⟩ := mem_key M hfr φ ρ
  rw [htr] at hTT
  have hFit : Fits M.cval env φ ρ
      (piTele [((FoTyExt.byteArray).kexpr sch κ, { pw := PropWhen.never })] (res.toExt.kexpr sch κ))
      [byteArraySet M sch κ φ bs]
      (push (byteArraySet M sch κ φ bs) ρ)
      (res.toExt.kexpr sch κ) :=
    .cons ((den_const0 hfBI hlBI).mpr rfl) hMemBa .nil
  have hchain : AppChain (M.cval (κ root) φ) [byteArraySet M sch κ φ bs] :=
    appChain_of_fits _ _ hTT hmem hFit (by simp) (fun b hb => by
      simp only [List.mem_map, List.mem_singleton, exists_eq_left] at hb
      subst hb
      simp [regime])
  have hrelv := hAll.applyAll f [.val vBa] v _ [byteArraySet M sch κ φ bs] happ hrelf
    (.cons (.val hRelBa) .nil) hchain
  simp only [List.foldl_cons, List.foldl_nil] at hrelv
  -- readback (identical to `Root.rootSound_coreWK`)
  cases hO with
  | nat w =>
    obtain rfl := readback_nat hrb
    rw [relV_lit_eq hL hN φ hrelv]
    exact (lit_den M hF0 ρ w _).mpr rfl
  | @enum D c i safe cs ty hd hc =>
    obtain ⟨c'', ls, ps, rfl, htag⟩ := readback_ctor hrb
    have hE : EnumStored p env κ (· ∈ Sl) D := hR.resType.1
    obtain ⟨_, hden, _⟩ := enum_argWK (M := M) (Ok' := Ok') hG.faith hE hd hc φ
    obtain ⟨_, _, _, hd', _, hcs, _⟩ := hE
    rw [hd] at hd'
    injection hd' with hd''
    injection hd'' with _ _ _ _ _ hcs
    subst hcs
    obtain ⟨_, _, cvc, hfc, hlc, _⟩ := hcs i c hc
    generalize hXv : app (M.cval (κ root) φ) (byteArraySet M sch κ φ bs) = Xv at hrelv ⊢
    cases hrelv with
    | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc hSc _ hfc' hPl hFl _ hfs _ =>
    obtain rfl := List.eq_nil_of_length_eq_zero (relVs_length hfs)
    have hnf : nf = 0 := by simpa using hFl.symm
    subst hnf
    have hkey : κ c'' = κ c := hRT safe ty cs c hd hc c'' hSc htag ⟨cvC, np, hfc'⟩
    rw [hkey, hfc] at hfc'
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfc'
    obtain ⟨rfl, rfl, -⟩ := hfc'
    obtain rfl := List.eq_nil_of_length_eq_zero hPl
    rw [List.nil_append, List.foldl_nil, hkey,
      hL.cval_params _ _ hfc ψ φ (by simp [ConstantInfo.toConstantVal, hlc])]
    exact (hden ρ _).mpr rfl

/-- Pc-Prop `ByteArray`-input root soundness directly over `Ix.Kernel.Model`. -/
theorem rootSound_678ASWPP_byte {p : Program} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {root : CId} {res : FoTy} {Inst : List (CId × Levels)}
    (hG : GroundFactsWithK (RecFacts p env κ lpsOf (· ∈ Sl)) (WordFacts p env κ lpsOf (· ∈ Sl))
      (KindsP p) p env κ lpsOf ann (· ∈ Sl))
    (hC : CaseFactsReadP p env κ (· ∈ Sl))
    (hStr : ∀ s, ClosureLit p (· ∈ Sl) s → StrFact M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) s)
    (hPU : PUnitPropFacts p env κ (· ∈ Sl))
    (hNC : NoCanonA p env κ (· ∈ Sl)) (hLD : LitDefs env)
    (hI : InstClosed p Inst) (hU : InstUniform p env κ lpsOf Inst) (hroot : (root, []) ∈ Inst)
    (hR : RootFactsExt p env sch κ ann (· ∈ Sl) root [.byteArray] res.toExt)
    (hCtors : ByteArrayCtors p env sch κ lpsOf (· ∈ Sl) (OkIn p ann Inst))
    (hT : SitesOk M p κ lpsOf ann (· ∈ Sl))
    {bs : List UInt8} {vBa : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    {k : Nat} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hrun : IxCC.Src.run p k root [vBa] = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (.app (.const (κ root) []) (byteArrayE sch κ bs)) X) :
    Denotes M.cval env φ ρ eo X :=
  have hLN := lawsNoCanon_of_model M hLD
  rootSound_coreWK_byte hLN.core M.graded hG hR
    (allPK (fundHypsK_of_instWPP hLN.core (.inr hNC.recs) hG hT hI hU
      (caseFires_of_instWP hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hG.natBasis hC
        hNC hU)
      (caseSubFires_of_instWPP hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hC hNC hPU)
      (wordFires_of_facts hLN.core M.proj_law M.graded hG.natBasis hG.faith.words) hStr))
    ⟨hR.ok, hroot⟩ hCtors hBa hrun hrb hRT hO φ ρ X hX

/-- `rootSound_678ASWPP_byte` with every site typed from `M.graded`. -/
theorem rootSound_678AGWPP_byte {p : Program} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {root : CId} {res : FoTy} {Inst : List (CId × Levels)}
    (hG : GroundFactsWithK (RecFacts p env κ lpsOf (· ∈ Sl)) (WordFacts p env κ lpsOf (· ∈ Sl))
      (KindsP p) p env κ lpsOf ann (· ∈ Sl))
    (hC : CaseFactsReadP p env κ (· ∈ Sl))
    (hStr : ∀ s, ClosureLit p (· ∈ Sl) s → StrFact M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) s)
    (hPU : PUnitPropFacts p env κ (· ∈ Sl))
    (hNC : NoCanonA p env κ (· ∈ Sl)) (hLD : LitDefs env)
    (hI : InstClosed p Inst) (hU : InstUniform p env κ lpsOf Inst) (hroot : (root, []) ∈ Inst)
    (hH : HeadRegime p env κ lpsOf ann (· ∈ Sl))
    (hR : RootFactsExt p env sch κ ann (· ∈ Sl) root [.byteArray] res.toExt)
    (hCtors : ByteArrayCtors p env sch κ lpsOf (· ∈ Sl) (OkIn p ann Inst))
    {bs : List UInt8} {vBa : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    {k : Nat} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hrun : IxCC.Src.run p k root [vBa] = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (.app (.const (κ root) []) (byteArrayE sch κ bs)) X) :
    Denotes M.cval env φ ρ eo X :=
  rootSound_678ASWPP_byte hG hC hStr hPU hNC hLD hI hU hroot hR hCtors
    (sitesOk_of_headRegime M.defn_value M.graded hH) hBa hrun hrb hRT hO φ ρ X hX

/-- Checked Pc-Prop `ByteArray`-input root soundness (without `selEnv`). -/
theorem rootSound_678AGWPP_byte_of_check {p : Program} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {root : CId} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p env κ lpsOf ann Sl = true) (hnc : noCanonAB p env κ Sl = true)
    (hld : litDefsB env = true) (hinst : instCheckB p env κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p env κ lpsOf ann Sl = true)
    (hR : RootFactsExt p env sch κ ann (· ∈ Sl) root [.byteArray] res.toExt)
    (hctors : byteArrayCtorsB p env sch κ lpsOf ann Sl Inst = true)
    {bs : List UInt8} {vBa : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    {k : Nat} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hrun : IxCC.Src.run p k root [vBa] = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o) (hRT : ResultTag p env κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (.app (.const (κ root) []) (byteArrayE sch κ bs)) X) :
    Denotes M.cval env φ ρ eo X := by
  obtain ⟨hseeds, hI, hU⟩ := instFacts_of_check hinst
  have hwp := groundCheckWP_of_WPP hchk
  exact rootSound_678AGWPP_byte (groundFactsWP_of_check hwp) (caseFactsReadP_of_checkWP hwp)
    (strFacts_of_noE9B (noE9_of_sansK (sansK_of_checkWP hwp)))
    (punitPropFacts_of_checkWPP hchk) (noCanonA_of_check hnc) (litDefs_of_check hld) hI hU
    (hseeds root (List.mem_singleton_self _))
    (headRegimeS_of_sansK (sansK_of_checkWP hwp) hhr) hR (byteArrayCtors_of_check hctors)
    hBa hrun hrb hRT hO φ ρ X hX

/-- **Headline `ByteArray`-input root theorem**, directly over `Ix.Kernel.Model`:
all checks run on the retyped environment `selEnv p env κ Sl`, and the conclusion
holds in the original model `M : Model V env`. -/
theorem rootSound_678AGpWPP_byte_of_check {p : Program} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {root : CId} {res : FoTy} {Inst : List (CId × Levels)}
    (hchk : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hnc : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hld : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hhr : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (hR : RootFactsExt p (selEnv p env κ Sl) sch κ ann (· ∈ Sl) root [.byteArray] res.toExt)
    (hctors : byteArrayCtorsB p (selEnv p env κ Sl) sch κ lpsOf ann Sl Inst = true)
    {bs : List UInt8} {vBa : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    {k : Nat} {v : Value} {o : IxCC.Sem.Obs} {eo : KExpr}
    (hrun : IxCC.Src.run p k root [vBa] = .ok v)
    (hrb : IxCC.Src.readbackAll p v = some o)
    (hRT : ResultTag p (selEnv p env κ Sl) κ (· ∈ Sl) res o)
    (hO : FoObs p κ res o eo) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (.app (.const (κ root) []) (byteArrayE sch κ bs)) X) :
    Denotes M.cval env φ ρ eo X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  have h := rootSound_678AGWPP_byte_of_check (M := M') hchk hnc hld hinst hhr hR hctors
    hBa hrun hrb hRT hO φ ρ X (by rw [hc, hden]; exact hX)
  rw [hc, hden] at h
  exact h

end RootByte

/-! ## Axiom Pins (`IxCCGrounding.ByteRoot`) -/

/-- info: 'IxCC.Grounding.byteArrayCtors_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.byteArrayCtors_of_check

/-- info: 'IxCC.Grounding.relV_byteArrayVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_byteArrayVal

/-- info: 'IxCC.Grounding.rootSound_678AGpWPP_byte_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.rootSound_678AGpWPP_byte_of_check

end IxCC.Grounding
