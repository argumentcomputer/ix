import IxCCGrounding.PcProp
import IxCCGrounding.RootCheckExt
import IxCCGrounding.WordCanon
import IxCCGrounding.WordCheck

/-!
# Facts for `ByteArray`-input roots (`IxCCGrounding.ByteRoot`)

The facts the `ByteArray`-input root theorem
(`IxCCCorrect.VerifySoundStdin.rootCanon_faithWK_byte`) reads beyond the `Nat`/enumeration argument
lists (`FoArgs`): a single canonical `ByteArray` input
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

/-! ## Axiom Pins (`IxCCGrounding.ByteRoot`) -/

/-- info: 'IxCC.Grounding.byteArrayCtors_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.byteArrayCtors_of_check

/-- info: 'IxCC.Grounding.relV_byteArrayVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Grounding.relV_byteArrayVal

end IxCC.Grounding
