import IxCC.Recheck.Rc.RawBytesReplay
import IxCC.Shape.Src.ByteCheckT
import IxCCGrounding.LetTyped
import IxCCCorrect.VerifySoundStdin
import IxCCCorrect.GroundArray

/-! # Pure Route M + Array Soundness Verifier for Standard-Input Executables (`IxCCCorrect.VerifySoundStdinA`)

Extends `IxCCCorrect.VerifySoundStdin` (`verifySoundStdin`) to cover **all four certified replay
paths** (`ZeroOrRcRawCert`: zero-RC/immortal, plain-RC, zero-RC `--opt`, and plain-RC `--opt`, both
cons-list and native-array `ByteArray` layouts), **F6a `Array` primitives** (`groundCheckArrL`),
**Route M `let`-under-binder** (`letTypedCheckB` + `headRegimeSBL`), and **trap-reporting shape
checking with arrays** (`SrcShape.certOkT` + `SrcShape.byteRootShapeOkT`):

```lean
verifySoundStdinA_sound :
  claim.abi.convention = .stdinBytes addrs →
  verifySoundStdinA claim r core cfg P cert sc sch dBa κ Sl Inst = some m →
  ReadsClaim claim envBytes r →
  HasModel r.kenv →
  Admits claim envBytes r ∧
  Tier1Stdin claim addrs envBytes core ∧
  LayoutIs claim core ∧
  ∃ rep, replayOneBytes cfg P cert = some rep ∧ MetricsMatch rep.artifact core m
```

Key properties:
* **Traps preserve `Tier1Stdin`**: under `ByteExeOutcomeT` (`Exe.Bytes.RcExe`), a trapping source
  exits nonzero via `ReportsMsg (ofPlain .trap)` with empty stdout, so both clauses of `Tier1Stdin`
  hold directly once `ByteSourceStuck` is discharged by `SrcShape.byteNotStuck_of_certT`.
* **Same `groundCheckArrL` as production**: uses the exact `Denotes`-free `groundCheckArrL`,
  `headRegimeSBL`, `arrOkPB`, `arrayAuxOfEnv?` / `arrayAuxDummy`, `slWithArraysP`, and
  `instWithArraysP` in `IxCC.Ground.ArrayCheck`.
* **Zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`**. -/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC
open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Lang Result)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Grounding
open IxCC.X86 (Word)
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Bytes

universe u

/-! ## Unified 4-path replay for `--stdin` (`replayOneBytes`) -/

/-- Single standard-input certificate replay dispatching on `ZeroOrRcRawCert` across all four
certified paths: zero-RC/immortal (`Recheck.runBytes`), plain-RC (`RcReplay.runRawFullBytes`),
zero-RC `--opt` (`OptReplay.runOptBytes`), and plain-RC `--opt` (`OptReplay.runOptRcRawBytes`). -/
def replayOneBytes (cfg : Recheck.Config) (P : Src.Program) : ZeroOrRcRawCert → Option Replayed
  | .zero c =>
    match Recheck.runBytes cfg P c with
    | .ok a => some (.zero c a)
    | .error _ => none
  | .plainRc c =>
    match Recheck.RcReplay.runRawFullBytes cfg P c with
    | .ok full => some (.plainRc c full)
    | .error _ => none
  | .opt c =>
    match Recheck.OptReplay.runOptBytes cfg P c with
    | .ok a => some (.opt c a)
    | .error _ => none
  | .rcOpt c =>
    match Recheck.OptReplay.runOptRcRawBytes cfg P c with
    | .ok a => some (.rcOpt c a)
    | .error _ => none

/-- `LayoutIs` for `Exe.buildBytesFor` (covers both `Exe.buildBytes` and `Exe.buildBytesArr`). -/
theorem layoutIs_of_buildBytesFor {claim : Claim} {a : Recheck.Artifact} {allowArr : Bool}
    {inp : X86.Exe.Input} {ce : X86.Exe.Bytes.Certified inp}
    (hb : IxCC.Exe.buildBytesFor a claim.layout allowArr = .ok ⟨inp, ce⟩) :
    LayoutIs claim ce.checked.bytes := by
  unfold IxCC.Exe.buildBytesFor at hb
  split at hb
  · obtain ⟨_, _, hinp⟩ := IxCC.Exe.Bytes.buildBytesArr_spec hb
    exact layoutIs_of_certifiedBytes ce (by rw [hinp])
  · exact layoutIs_of_buildBytes hb

/-! ## Trap-reporting `ByteExeOutcomeT` → `Tier1Stdin` clauses -/

/-- Remove the `goesWrong` (stuck) disjunct from `ByteExeOutcomeT` when `∀ bs, ¬ goesWrong bs`. -/
theorem byteExeOutcomeT_noStuck {srcEval : List UInt8 → Option Obs → Prop}
    {traps goesWrong : List UInt8 → Prop} {result : ResultKind} {D cap : Nat}
    {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Bytes.ByteExeOutcomeT srcEval traps goesWrong result D cap args σ)
    (hno : ∀ bs, ¬ goesWrong bs) :
    IxCC.Exe.Bytes.ByteExeOutcomeT srcEval traps (fun _ => False) result D cap args σ :=
  h.imp (fun ho => byteExeOutcome_noWrong ho hno) id

theorem stdout_of_byteTrapReported {traps : List UInt8 → Prop} {D cap : Nat}
    {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Bytes.ByteTrapReported traps D cap args σ) :
    stdout σ = [] := by
  obtain ⟨ρ, ρr, ρ', bs, rfl, -, hrd, rfl, -, hrep⟩ := h
  unfold stdout
  rw [written_append, written_append,
    show written 1 (startedB D) = [] from rfl,
    written1_readsTo hrd, show written 1 ρ' = [] from stdout_bytesReportsMsg hrep]
  rfl

theorem exit_ne_zero_of_byteTrapReported {traps : List UInt8 → Prop} {D cap : Nat}
    {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Bytes.ByteTrapReported traps D cap args σ) :
    exitStatus σ ≠ some 0 := by
  intro hexit
  obtain ⟨ρ, ρr, ρ', bs, rfl, -, hrd, rfl, -, hrep⟩ := h
  by_cases hρn : ρr ++ ρ' = []
  · rw [hρn, List.append_nil] at hexit
    exact startedB_prefix_exit D (List.prefix_refl _) hexit
  · have hρ : exitStatus (ρr ++ ρ') = some 0 := by
      rw [← exitStatus_append (a := startedB D) hρn]; exact hexit
    by_cases hρ'n : ρ' = []
    · subst hρ'n
      rw [List.append_nil] at hρ
      exact readsTo_prefix_exit hrd (List.prefix_refl ρr) hρ
    · have hρ' : exitStatus ρ' = some 0 := by
        rw [← exitStatus_append (a := ρr) hρ'n]; exact hρ
      exact bytesReportsMsg_prefix_exit hrep (List.prefix_refl ρ') hρ'

/-! ## `GroundedByteA`: Route M + F6a `Array` canonical-result grounding for `ByteArray` roots -/

section GroundedByteA

variable {V : Type u} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- Boolean check for `ByteArrayCtors p env sch κ lpsOf (· ∈ Sl) (OkInCtor p ann Inst)`
(allows uncalled input constructors `List.{nil,cons}`, `Array.mk` whose instance `[0]` is
recorded in `Inst` even when `ann.constRel?` omits them). -/
def byteArrayCtorsCtorB (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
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
  (lpsOf sch.list.nilCtor == [] || okInCtorPB p ann Inst sch.list.nilCtor [0]) &&
  decide (sch.list.consCtor ∈ Sl) &&
  ctorStoredB env (κ sch.list.consCtor) 1 2 &&
  (lpsOf sch.list.consCtor == [] || okInCtorPB p ann Inst sch.list.consCtor [0]) &&
  decide (sch.byteArray.arrayMkCtor ∈ Sl) &&
  ctorStoredB env (κ sch.byteArray.arrayMkCtor) 1 1 &&
  (lpsOf sch.byteArray.arrayMkCtor == [] || okInCtorPB p ann Inst sch.byteArray.arrayMkCtor [0]) &&
  decide (sch.byteArray.mkCtor ∈ Sl) &&
  ctorStoredB env (κ sch.byteArray.mkCtor) 0 1 &&
  (lpsOf sch.byteArray.mkCtor == [])

theorem byteArrayCtorsCtor_of_check {p : Program} {env : KEnv} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {Inst : List (CId × Levels)}
    (h : byteArrayCtorsCtorB p env sch κ lpsOf ann Sl Inst = true) :
    ByteArrayCtors p env sch κ lpsOf (· ∈ Sl) (OkInCtor p ann Inst) := by
  unfold byteArrayCtorsCtorB at h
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
        nilOk := hNilOk.imp id okInCtor_of_check
        consMem := hConsM
        consCtor := ctorStored_of_check hConsC
        consOk := hConsOk.imp id okInCtor_of_check
        arrMem := hArrM
        arrCtor := ctorStored_of_check hArrC
        arrOk := hArrOk.imp id okInCtor_of_check
        baMem := hBaM
        baCtor := ctorStored_of_check hBaC
        baLps := hBaLps }

/-- **Decided hypotheses of the Route M + F6a `Array` `ByteArray`-input root theorem** (on `selEnv`). -/
structure GroundedByteA (p : Program) (env : KEnv) (sch : ExtSchema) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (ann : IxCC.Src.Relevance.Ann) (Sl : List CId)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (root : CId) (res : FoTy) : Prop where
  check : groundCheckArrL p (selEnv p env κ Sl) κ lpsOf ann Sl aux = true
  noCanon : noCanonAB p (selEnv p env κ Sl) κ Sl = true
  litDefs : litDefsB (selEnv p env κ Sl) = true
  inst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true
  headRegime : headRegimeSBL p (selEnv p env κ Sl) κ lpsOf ann Sl = true
  arrOk : arrOkCtorPB p ann Inst = true
  root : RootFactsExt p (selEnv p env κ Sl) sch κ ann (· ∈ Sl) root [.byteArray] res.toExt
  ctors : ByteArrayCtors p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) (OkInCtor p ann Inst)

/-- **`rootCanon_coreWK_byte` taking only `FaithWithK` and `NatBasis`** (no `TermCorrS`
assumption, so Route M `LetTyped` connects directly without requiring `corrSB`). -/
private theorem rootCanon_coreWK_byte_faith {M : Model V env} (hL : LawsCore M)
    (hgr : GradedLaw M.cval env) {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {res : FoTy} {R Wd : Prop} {Kd : CId → Prop}
    (hfaith : FaithWithK R Wd Kd p env κ lpsOf (· ∈ Sl)) (hN : NatBasis env)
    (hR : RootFactsExt p env sch κ ann (· ∈ Sl) root [.byteArray] res.toExt)
    {Ok' : CId → Levels → Prop} (hAllK : ∀ k, AllP M p κ lpsOf (· ∈ Sl) Ok' k)
    (hOkR : Ok' root [])
    (hCtors : ByteArrayCtors p env sch κ lpsOf (· ∈ Sl) Ok')
    {bs : List UInt8} {vBa : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    {k : Nat} {v : Value}
    (hrun : IxCC.Src.run p k root [vBa] = .ok v)
    (hcan : CanonAt p res v) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (.app (.const (κ root) []) (byteArrayE sch κ bs)) X) :
    Denotes M.cval env φ ρ (canonTerm κ v) X := by
  have hF0 := natFacts M hN φ
  have hAll := hAllK k
  obtain ⟨ci, hfr, hlr, htr⟩ := hR.stored
  have hBaSt : ExtTypeStored p env sch κ (· ∈ Sl) .byteArray := hR.argTypes .byteArray (by simp)
  obtain ⟨hNatSt, hBA⟩ := hBaSt
  rw [IxCC.Src.run_eq] at hrun
  obtain ⟨f, hf, happ⟩ := Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored root hR.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf root) [] := by rw [← hlps, hlr]; intro i _ h; simp at h
  have hrelf := hAll.evalConst [] root f φ hf hR.mem hOkR hlv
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
  obtain ⟨hRelBa, hMemBa⟩ :=
    relV_byteArrayVal M hL.cval_params hL.nat_accel hgr hNatSt hBA hCtors φ hBa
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
  cases res with
  | nat =>
    obtain ⟨w, rfl⟩ := hcan
    rw [relV_lit_eq hL hN φ hrelv]
    exact (lit_den M hF0 ρ w _).mpr rfl
  | enum D =>
    obtain ⟨c, ls, ps, s, lv, i, tyc, rfl, hdc⟩ := hcan
    have hE : EnumStored p env κ (· ∈ Sl) D := hR.resType.1
    obtain ⟨safe, ty, cs, hd, -, hctors, hback⟩ := hR.resType.1
    generalize hXv : app (M.cval (κ root) φ) (byteArraySet M sch κ φ bs) = Xv at hrelv ⊢
    cases hrelv with
    | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc hSc _ hfc' hPl hFl _ hfs _ =>
    have hc : cs[i]? = some c := hback c hSc s lv i 0 0 tyc hdc
    obtain ⟨_, hden, _⟩ := enum_argWK (M := M) (Ok' := Ok') hfaith hE hd hc φ
    obtain ⟨_, _, cvc, hfc, hlc, _⟩ := hctors i c hc
    obtain rfl := List.eq_nil_of_length_eq_zero (relVs_length hfs)
    have hnf : nf = 0 := by simpa using hFl.symm
    subst hnf
    rw [hfc] at hfc'
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfc'
    obtain ⟨rfl, rfl, -⟩ := hfc'
    obtain rfl := List.eq_nil_of_length_eq_zero hPl
    rw [List.nil_append, List.foldl_nil,
      hL.cval_params _ _ hfc ψ φ (by simp [ConstantInfo.toConstantVal, hlc])]
    exact (hden ρ _).mpr rfl

/-- **Combined semantic soundness (`GroundedByteA.same`)**: in every model of `env`, the root
applied to `byteArrayE sch κ bs` and the canonical result's term both denote the same set,
using Route M (`LetTyped`) + F6a (`Array`) via `allPK_of_groundCheckArrL`. -/
theorem GroundedByteA.same {p : Program} {sch : ExtSchema} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann} {Sl : List CId}
    {Inst : List (CId × Levels)} {aux : ArrayAuxKeys} {root : CId} {res : FoTy}
    (h : GroundedByteA p env sch κ lpsOf ann Sl Inst aux root res)
    (M : Model V env) {bs : List UInt8} {vBa : Value} {k : Nat} {v : Value}
    (hBa : byteArrayVal? p sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa)
    (hrun : IxCC.Src.run p k root [vBa] = .ok v)
    (hcan : CanonAt p res v) (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ (.app (.const (κ root) []) (byteArrayE sch κ bs)) X ∧
      Denotes M.cval env φ ρ (canonTerm κ v) X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check h.inst
  have hLD := litDefs_of_check h.litDefs
  have hLN := lawsNoCanon_of_model M' hLD
  let dummyLimb : LimbAuxKeys :=
    { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
              cond := natName },
      kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
      kLog2Thm := natName }
  obtain ⟨hbn, -⟩ := groundCheckArrL_implies_bigNatL dummyLimb h.check
  have hsans := sansKS_of_checkBigNatL hbn
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hbn))
      (caseRecK_of_checkBigNatL hbn)
  have hroot : (root, ([] : Levels)) ∈ Inst := hseeds root (List.mem_singleton_self _)
  obtain ⟨ci, hfr, hlr, -⟩ := h.root.stored
  have hBaSt : ExtTypeStored p (selEnv p env κ Sl) sch κ (· ∈ Sl) .byteArray :=
    h.root.argTypes .byteArray (by simp)
  obtain ⟨hNatSt, hBA⟩ := hBaSt
  obtain ⟨ciU, hfU, hlU, _⟩ := hBA.u8.ty
  obtain ⟨ciAM, _, _, _, hfAM, hlAM, _⟩ := hBA.arrayMk
  obtain ⟨ciBM, _, hfBM, hlBM, _⟩ := hBA.baMk
  have hApp' : Denotes M'.cval (selEnv p env κ Sl) φ ρ
      (.app (.const (κ root) []) (byteArrayE sch κ bs))
      (app (M'.cval (κ root) φ) (byteArraySet M' sch κ φ bs)) :=
    .app ((den_const0 hfr hlr).mpr rfl)
      (.app ((den_const0 hfBM hlBM).mpr rfl)
        (.app (.app ((den_const_zero1 hLN.cval_params hfAM hlAM).mpr rfl) ((den_const0 hfU hlU).mpr rfl))
          ((byteListE_den M' hLN.cval_params hNatSt hBA φ ρ bs _).mpr rfl)))
  have hRes' := rootCanon_coreWK_byte_faith (M := M') hLN.core M'.graded hfaith hN h.root
    (allPK_of_groundCheckArrL_ctor (M := M') h.check h.noCanon h.litDefs h.inst h.headRegime h.arrOk)
    ⟨h.root.ok.1, .inl h.root.ok, hroot⟩ h.ctors hBa hrun hcan φ ρ _ hApp'
  rw [hc, hden] at hApp' hRes'
  exact ⟨_, hApp', hRes'⟩

end GroundedByteA

/-! ## `EnvReading`-parametric pure Route M + Array stdin verifier (`verifySoundStdinA`) -/

/-- Shape decision for a `ByteArray → res` root under `certOkT` (`res : FoTy`). -/
def shapeByteRootBT (p : Program) (sc : SrcShape.Cert) (ids : Exe.ByteArrayIds)
    (root : CId) (dBa : Nat) : FoTy → Bool
  | .nat =>
    SrcShape.byteRootShapeOkT p sc ids root dBa .nat &&
    decide (Recheck.resultTy p root = some .nat)
  | .enum D =>
    SrcShape.byteRootShapeOkT p sc ids root dBa (.enum D) &&
    (SrcShape.lookupEnum sc.enums D).isSome

/-- Grounding decision for a `ByteArray → res` root on `env' = selEnv`, using production
`groundCheckArrL` (Route M `LetTyped` + F6a `Array`) + `headRegimeSBL` + `arrOkPB`. -/
def groundOkStdinBA (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input) (view : View)
    (ids : Exe.ByteArrayIds) (key : Ixon.Address → Option KKey)
    (target addr : Ixon.Address) (addrs : BytesAddrs) (root : CId) (sch : ExtSchema) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) : Bool :=
  rootCheckExt src env' sch κ Sl ann root [.byteArray] res.toExt &&
  byteArrayCtorsCtorB src env' sch κ lpsOf ann Sl Inst &&
  groundCheckArrL src env' κ lpsOf ann Sl aux &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSBL src env' κ lpsOf ann Sl &&
  arrOkCtorPB src ann Inst &&
  decide (addr = target) &&
  decide (key target = some (κ root)) &&
  bytesAddrsMatchB addrs key sch κ &&
  idsMatchSchemaB ids sch &&
  resultOkB src I view key κ res

/-- **Pure `Bool` Route M + Array grounding + root-shape + ABI check for `stdinBytes` roots**,
parameterized by an arbitrary `r : EnvReading` (zero `String`, zero `HashSet`). Automatically
extends `Sl` and `Inst` with F6a's materialized constructors (`slWithArraysP`, `instWithArraysP`)
and searches `ArrayAuxKeys` via `arrayAuxOfEnv?` (falling back to `arrayAuxDummy` when `Sl` has
no `.array` entries). -/
def groundShapeStdinPredA (claim : Claim) (addrs : BytesAddrs) (r : EnvReading)
    (sc : SrcShape.Cert) (sch : ExtSchema) (dBa : Nat)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels))
    (src : Program) (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann)
    (view : View) (ids : Exe.ByteArrayIds) : Bool :=
  match src.roots.head? with
  | none => false
  | some (addr, root) =>
    match resTy src root with
    | none => false
    | some res =>
      let Sl' := slWithArraysP src Sl
      let Inst' := instWithArraysP src Inst
      let κFn := keyFnOfMap κ
      let tab := KTab.of r.kenv
      let lpsOf := lpsMapK tab κFn
      let env' := selEnv src r.kenv κFn Sl'
      let I := Lam.Erase.Input.ofProgram src checked
      let aux := (arrayAuxOfEnv? r.kenv r.keyAt).getD arrayAuxDummy
      budgetBK src tab κFn Sl' &&
      groundOkStdinBA src ann I view ids r.keyAt claim.target addr addrs root sch res
        κFn lpsOf Sl' env' Inst' aux &&
      shapeByteRootBT src sc ids root dBa res &&
      decide (abiOfStdin src I view addrs res = claim.abi)

/-- **Pure, kernel-reducible Route M + Array soundness verifier for `stdinBytes` executables
(`verifySoundStdinA`)**: replays `replayOneBytes` across all four `ZeroOrRcRawCert` paths,
rebuilds `Exe.buildBytesFor` (`allowArr := cert.policyTier == 1`), verifies core byte equality,
trap-reporting shape certificate (`SrcShape.certOkT` + `shapeByteRootBT`), and Route M + F6a
`Array` grounding (`groundShapeStdinPredA`), returning deterministic `Option QualityMetrics`. -/
def verifySoundStdinA
    (claim : Claim)
    (r : EnvReading)
    (core : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert) (sch : ExtSchema) (dBa : Nat)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  match claim.abi.convention with
  | .argvDecimal => none
  | .stdinBytes addrs =>
    match replayOneBytes cfg P cert with
    | none => none
    | some rep =>
      let a := rep.artifact
      match a.roots.head? with
      | none => none
      | some r0 =>
        match Exe.rootByteArrayIds? a.src r0 with
        | none => none
        | some ids =>
          match Exe.buildBytesFor a claim.layout (allowArr := cert.policyTier == 1) with
          | .error _ => none
          | .ok ⟨_, ce⟩ =>
            if X86.ELF.bytesEq core ce.checked.bytes &&
               SrcShape.certOkT rep.src sc &&
               groundShapeStdinPredA claim addrs r sc sch dBa κ Sl Inst
                 rep.src rep.checked rep.ann rep.view0 ids then
              some (computeQualityMetrics a core rep.policyTier)
            else none

/-- Variant of `verifySoundStdinA` taking the constant-key map as `List (CId × KKey)`. -/
def verifySoundStdinAList
    (claim : Claim)
    (r : EnvReading)
    (core : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert) (sch : ExtSchema) (dBa : Nat)
    (κ : List (CId × KKey)) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  verifySoundStdinA claim r core cfg P cert sc sch dBa (keyMapOfList κ) Sl Inst

/-! ## `EnvReading`-parametric `stdinBytes` Route M + Array grounding soundness -/

/-- `EnvReading`-parametric Route M + Array grounding facts for a `stdinBytes` root. -/
def GroundOkStdinRA (r : EnvReading) (src : Program) (I : Lam.Erase.Input) (view : View)
    (ids : Exe.ByteArrayIds) (target : Ixon.Address) (addrs : BytesAddrs) (abi : Abi) : Prop :=
  ∃ (sch : ExtSchema) (κ : CId → KKey) (lpsOf : CId → List Nat) (ann : Src.Relevance.Ann)
      (Sl : List CId) (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (root : CId) (res : FoTy),
    src.roots.head? = some (target, root) ∧
    resTy src root = some res ∧
    r.keyAt target = some (κ root) ∧
    BytesAddrsMatch addrs r.keyAt sch κ ∧
    IdsMatchSchema ids sch ∧
    GroundedByteA src r.kenv sch κ lpsOf ann Sl Inst aux root res ∧
    ResultOk src I view r.keyAt κ res abi.result

theorem GroundOkStdinRA.target_key {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {ids : Exe.ByteArrayIds} {target : Ixon.Address} {addrs : BytesAddrs} {abi : Abi}
    (h : GroundOkStdinRA r src I view ids target addrs abi) :
    r.keyAt target ≠ none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hk, _⟩ := h
  rw [hk]
  exact Option.some_ne_none _

theorem GroundOkStdinRA.result_not_word {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {ids : Exe.ByteArrayIds} {target : Ixon.Address} {addrs : BytesAddrs} {abi : Abi}
    (h : GroundOkStdinRA r src I view ids target addrs abi) (bits : Nat) (a : Ixon.Address) :
    abi.result ≠ ResTy.word bits a := by
  obtain ⟨_, _, _, _, _, _, _, _, res, _, _, _, _, _, _, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs', h1, -⟩ := hRes
    rw [h1] at hw; cases hw

theorem GroundOkStdinRA.result_not_data {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {ids : Exe.ByteArrayIds} {target : Ixon.Address} {addrs : BytesAddrs} {abi : Abi}
    (h : GroundOkStdinRA r src I view ids target addrs abi) (ty : DataTy) :
    abi.result ≠ ResTy.data ty := by
  obtain ⟨_, _, _, _, _, _, _, _, res, _, _, _, _, _, _, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs', h1, -⟩ := hRes
    rw [h1] at hw; cases hw

theorem groundShapeStdinPredA_sound {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa : Nat}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {src : Program} {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann}
    {view : View} {ids : Exe.ByteArrayIds}
    (h : groundShapeStdinPredA claim addrs r sc sch dBa κ Sl Inst
      src checked ann view ids = true) :
    GroundOkStdinRA r src (Lam.Erase.Input.ofProgram src checked) view ids claim.target addrs claim.abi ∧
    ∃ (root : CId) (res : FoTy),
      src.roots.head? = some (claim.target, root) ∧
      resTy src root = some res ∧
      shapeByteRootBT src sc ids root dBa res = true := by
  unfold groundShapeStdinPredA at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨-, hok⟩, hshape⟩, habi⟩ := h
      unfold groundOkStdinBA at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRext, hCtors⟩, hArrL⟩, hNC⟩, hLD⟩, hInst⟩, hHR⟩, hArrOk⟩,
        haddr⟩, hkey⟩, hAddrs⟩, hIds⟩, hResOk⟩ := hok
      subst haddr
      refine ⟨?_, root, res, rfl, hres, hshape⟩
      rw [← habi]
      exact ⟨sch, keyFnOfMap κ, lpsMapK (KTab.of r.kenv) (keyFnOfMap κ), ann,
        slWithArraysP src Sl, instWithArraysP src Inst,
        (arrayAuxOfEnv? r.kenv r.keyAt).getD arrayAuxDummy, root, res,
        hr, hres, hkey, bytesAddrsMatch_of_check hAddrs, idsMatchSchema_of_check hIds,
        ⟨hArrL, hNC, hLD, hInst, hHR, hArrOk, rootFactsExt_of_check hRext,
          byteArrayCtorsCtor_of_check hCtors⟩,
        resultOk_sound hResOk⟩

/-! ## Canonical results, `AgreesStdin`, and `¬ ByteSourceStuck` under `certOkT` -/

theorem returnsCanonByte_of_shapeT {p : Program} {sc : SrcShape.Cert} {ids : Exe.ByteArrayIds}
    {addr : Ixon.Address} {root : CId} {dBa : Nat} {res : FoTy}
    (hc : SrcShape.certOkT p sc = true)
    (hroot : p.roots.head? = some (addr, root))
    (hres : resTy p root = some res)
    (hs : shapeByteRootBT p sc ids root dBa res = true)
    (pArr pList : Slot) (bs : List UInt8) :
    ReturnsCanonByte p ids pArr pList bs := by
  intro addr' root' vBa k v hroot' hvBa hrun
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  refine ⟨res, hres, ?_⟩
  cases res with
  | nat =>
    simp only [shapeByteRootBT, Bool.and_eq_true] at hs
    have hok := SrcShape.byteRun_okT_of_certT hc hs.1 pArr pList bs hvBa k
    rw [hrun] at hok
    rcases hok with hto | htr | ⟨v', heq, hvv⟩
    · cases hto
    · cases htr
    · cases heq; exact hvv.nat_inv
  | enum D =>
    simp only [shapeByteRootBT, Bool.and_eq_true] at hs
    have hok := SrcShape.byteRun_okT_of_certT hc hs.1 pArr pList bs hvBa k
    rw [hrun] at hok
    rcases hok with hto | htr | ⟨v', heq, hvv⟩
    · cases hto
    · cases htr
    · cases heq
      obtain ⟨c, ls, cs, rfl, hI, hcm⟩ := hvv.enum_inv
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
      have hsig := SrcShape.sigOkT_of_certT hc
      obtain ⟨s, lv, ty, hdc, -, -⟩ := hsig.enums D cs hI i c hi
      exact ⟨c, ls, [], s, lv, i, ty, rfl, hdc⟩

theorem agreesStdin_of_srcByteEvalRA {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {src : Program} {checked : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)}
    {ids : Exe.ByteArrayIds} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : Src.Relevance.Ann}
    {Sl : List CId} {Inst : List (CId × Levels)} {aux : ArrayAuxKeys} {root : CId} {res : FoTy}
    (hroot : src.roots.head? = some (claim.target, root))
    (hres : resTy src root = some res)
    (hkey : r.keyAt claim.target = some (κ root))
    (hAddrs : BytesAddrsMatch addrs r.keyAt sch κ)
    (hIds : IdsMatchSchema ids sch)
    (hG : GroundedByteA src r.kenv sch κ lpsOf ann Sl Inst aux root res)
    (hRes : ResultOk src (Lam.Erase.Input.ofProgram src checked) (view 0)
      r.keyAt κ res claim.abi.result)
    (hnat : ViewNat (view 0))
    {bs : List UInt8}
    (hcanon : ReturnsCanonByte src ids (u8TypeSlot sch) (u8TypeSlot sch) bs)
    {o : Obs}
    (h : IxCC.Exe.Bytes.srcByteEvalF src checked view ids (u8TypeSlot sch) (u8TypeSlot sch) bs (some o)) :
    ∃ answer, o = abiObs claim.abi answer ∧ AgreesStdin.{u} claim addrs r bs answer := by
  obtain ⟨root', vBa, k, v, hsrc0, hvBa, hrun, hview⟩ := h
  have hroot0 : src.roots[0]? = some (claim.target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  rw [hroot0, Option.map_some, Option.some.injEq] at hsrc0
  subst hsrc0
  obtain ⟨res', hres', hcan⟩ := hcanon _ root vBa k v hroot hvBa hrun
  rw [hres] at hres'
  cases hres'
  have hBaVal : byteArrayVal? src sch (u8TypeSlot sch) (u8TypeSlot sch) bs = some vBa := by
    rwa [← srcByteArray?_eq_byteArrayVal? hIds]
  have hBT : bytesTerm addrs r.keyAt bs = some (byteArrayE sch κ bs) :=
    bytesTerm_eq_byteArrayE hAddrs bs
  have hcan0 := hcan
  cases res with
  | nat =>
    obtain ⟨n, rfl⟩ := hcan
    have hview' : view 0 (obsOf (Lam.Erase.Input.ofProgram src checked) (.lit n)) =
        some (some o) := hview
    have ho : o = .nat n := hnat n o (by rw [obsOf_lit] at hview'; exact hview')
    have hr : claim.abi.result = ResTy.nat := hRes
    refine ⟨.nat n, by rw [ho]; rfl, ?_⟩
    unfold AgreesStdin
    refine ⟨κ root, byteArrayE sch κ bs, litE n, hkey, hBT, by simp only [answerTerm, hr], ?_⟩
    intro V _ M φ ρ
    exact hG.same M hBaVal hrun hcan0 φ ρ
  | enum D =>
    obtain ⟨c, ls, ps, s, lv, i, ty, rfl, hdc⟩ := hcan
    obtain ⟨addrs', hr, -, hall⟩ := hRes
    obtain ⟨hl, t, hvt, haddr, hk⟩ := hall c s lv i ty hdc
    have hview' : view 0 (obsOf (Lam.Erase.Input.ofProgram src checked)
        (.con c ls ps [])) = some (some o) := hview
    have ho : o = .ctor t [] := by
      rw [obsOf_con hl, hvt] at hview'
      cases hview'
      rfl
    refine ⟨.node t [], by rw [ho]; rfl, ?_⟩
    unfold AgreesStdin
    refine ⟨κ root, byteArrayE sch κ bs, .const (κ c) [], hkey, hBT,
      by simp only [answerTerm, hr, haddr, Option.bind_some, hk, Option.map_some], ?_⟩
    intro V _ M φ ρ
    exact hG.same M hBaVal hrun hcan0 φ ρ

private theorem answer_lt_of_agreesStdinRA {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {src : Program} {I : Lam.Erase.Input} {view : View} {ids : Exe.ByteArrayIds}
    (hok : GroundOkStdinRA r src I view ids claim.target addrs claim.abi)
    {bs : List UInt8} {t : Nat} {fs : List Answer}
    (hag : AgreesStdin.{u} claim addrs r bs (.node t fs)) {cs : List Ixon.Address}
    (hr : claim.abi.result = ResTy.enum cs) : t < 2 ^ 63 := by
  obtain ⟨_, _, _, _, _, _, _, _, res, _, _, _, _, _, _, hRes⟩ := hok
  cases res with
  | nat =>
    have h1 : claim.abi.result = ResTy.nat := hRes
    rw [hr] at h1; cases h1
  | enum D =>
    obtain ⟨addrs', hr', hlt, -⟩ := hRes
    rw [hr] at hr'
    have hcs : addrs' = cs := by cases hr'; rfl
    rw [hcs] at hlt
    obtain ⟨target, arg, out, -, -, hterm, -⟩ := hag
    cases fs with
    | cons f fs => simp [answerTerm, hr] at hterm
    | nil =>
      simp only [answerTerm, hr] at hterm
      cases hget : cs[t]? with
      | none => rw [hget] at hterm; cases hterm
      | some a =>
        obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.mp hget
        omega

private theorem render_eq_of_obsStdinRA {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {src : Program} {I : Lam.Erase.Input} {view : View} {ids : Exe.ByteArrayIds}
    (hok : GroundOkStdinRA r src I view ids claim.target addrs claim.abi)
    {bs : List UInt8} {answer : Answer}
    (hag : AgreesStdin.{u} claim addrs r bs answer) {result : ResultKind} {v : Nat}
    (hmatch : PlainCallMatches result (.ok (some (IxCC.Exe.Plain.resultObs result v))) (.value v))
    (hobs : IxCC.Exe.Plain.resultObs result v = abiObs claim.abi answer) :
    claim.abi.render answer = renderPlain result v ∧ (renderPlain result v).length < 2 ^ 63 := by
  have hag0 := hag
  obtain ⟨target, arg, out, -, -, hterm, -⟩ := hag
  cases hr : claim.abi.result with
  | word bits a => exact absurd hr (hok.result_not_word bits a)
  | data ty => exact absurd hr (hok.result_not_data ty)
  | nat =>
    cases answer with
    | node t fs => simp [answerTerm, hr] at hterm
    | nat n =>
      cases result with
      | nat =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.nat.injEq] at hobs
        subst hobs
        have hv : v < 2 ^ 63 := (show _ ∧ v < 2 ^ 63 from hmatch).2
        have hl := (natDecimal_length_le v hv).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr], by simp [renderPlain]; omega⟩
      | enum k => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
  | enum cs =>
    cases answer with
    | nat n => simp [answerTerm, hr] at hterm
    | node t fs =>
      have hlt := answer_lt_of_agreesStdinRA hok hag0 hr
      cases result with
      | nat => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
      | enum k =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.ctor.injEq, and_true] at hobs
        subst hobs
        have hl := (natDecimal_length_le v hlt).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr, renderPlain], by simp [renderPlain]; omega⟩

/-- **Image-independent lift from trap-reporting `ByteExeOutcomeT`** (with stuckness discharged)
to both clauses of `Tier1Stdin` over any `r : EnvReading`. -/
theorem tier1StdinClauses_of_outcomeTA {claim : Claim} {addrs : BytesAddrs} {r : EnvReading}
    {src : Program} {checked : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)}
    {ids : Exe.ByteArrayIds} {sch : ExtSchema}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : Src.Relevance.Ann}
    {Sl : List CId} {Inst : List (CId × Levels)} {aux : ArrayAuxKeys} {root : CId} {res : FoTy}
    (hroot : src.roots.head? = some (claim.target, root))
    (hres : resTy src root = some res)
    (hkey : r.keyAt claim.target = some (κ root))
    (hAddrs : BytesAddrsMatch addrs r.keyAt sch κ)
    (hIds : IdsMatchSchema ids sch)
    (hG : GroundedByteA src r.kenv sch κ lpsOf ann Sl Inst aux root res)
    (hRes : ResultOk src (Lam.Erase.Input.ofProgram src checked) (view 0)
      r.keyAt κ res claim.abi.result)
    (hnat : ViewNat (view 0))
    (hcanon : ∀ bs : List UInt8, ReturnsCanonByte src ids (u8TypeSlot sch) (u8TypeSlot sch) bs)
    {traps : List UInt8 → Prop} {result : ResultKind} {D cap : Nat}
    {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Bytes.ByteExeOutcomeT
      (IxCC.Exe.Bytes.srcByteEvalF src checked view ids (u8TypeSlot sch) (u8TypeSlot sch))
      traps (fun _ => False) result D cap args σ) :
    (stdout σ = [] ∨
      ∃ answer, args = [] ∧ EndOfInput σ ∧
        stdout σ <+: claim.abi.render answer ∧ AgreesStdin.{u} claim addrs r (stdin σ) answer) ∧
    (exitStatus σ = some 0 →
      ∃ answer, args = [] ∧ EndOfInput σ ∧
        stdout σ = claim.abi.render answer ∧ AgreesStdin.{u} claim addrs r (stdin σ) answer) := by
  rcases h with ho | htrap
  · have hok : GroundOkStdinRA r src (Lam.Erase.Input.ofProgram src checked) (view 0)
        ids claim.target addrs claim.abi :=
      ⟨sch, κ, lpsOf, ann, Sl, Inst, aux, root, res, hroot, hres, hkey, hAddrs, hIds, hG, hRes⟩
    constructor
    · rcases stdout_of_byteOutcome ho with h0 | ⟨bs, v, ρr, ρ', hargs, hrd, hmatch, hsrc, rfl, hprint⟩
      · exact Or.inl h0
      · obtain ⟨answer, hobs, hag⟩ :=
          agreesStdin_of_srcByteEvalRA.{u} hroot hres hkey hAddrs hIds hG hRes hnat (hcanon bs) hsrc
        obtain ⟨ok, full, hw, hpf⟩ := hprint
        have hno : ∀ fd' b r', Sys.read fd' b r' ∉ ρ' :=
          noRead_of_prefix hpf (noRead_of_writeSeq hw)
        obtain ⟨hstdin, heof⟩ := stdin_and_eof_after_reads (D := D) hrd hno
        refine Or.inr ⟨answer, hargs, heof, ?_, by rwa [hstdin]⟩
        have hout : stdout (startedB D ++ (ρr ++ ρ')) = stdout ρ' := by
          unfold stdout
          rw [written_append, written_append,
            show written 1 (startedB D) = [] from rfl, written1_readsTo hrd]
          rfl
        rw [hout]
        obtain ⟨hre, hl⟩ := render_eq_of_obsStdinRA hok hag hmatch hobs
        rw [hre]
        exact stdout_printsResult ⟨ok, full, hw, hpf⟩ hl
    · intro hexit
      obtain ⟨bs, v, ρr, full, hargs, hrd, hmatch, hsrc, rfl, hw⟩ := exit_of_byteOutcome ho hexit
      obtain ⟨answer, hobs, hag⟩ :=
        agreesStdin_of_srcByteEvalRA.{u} hroot hres hkey hAddrs hIds hG hRes hnat (hcanon bs) hsrc
      have hno : ∀ fd' b r', Sys.read fd' b r' ∉ full := noRead_of_writeSeq hw
      obtain ⟨hstdin, heof⟩ := stdin_and_eof_after_reads (D := D) hrd hno
      refine ⟨answer, hargs, heof, ?_, by rwa [hstdin]⟩
      have hout : stdout (startedB D ++ (ρr ++ full)) = stdout full := by
        unfold stdout
        rw [written_append, written_append,
          show written 1 (startedB D) = [] from rfl, written1_readsTo hrd]
        rfl
      rw [hout]
      obtain ⟨hre, hl⟩ := render_eq_of_obsStdinRA hok hag hmatch hobs
      rw [hre]
      exact writeSeq_written_full hw hl
  · exact ⟨.inl (stdout_of_byteTrapReported htrap),
      fun hexit => absurd hexit (exit_ne_zero_of_byteTrapReported htrap)⟩

private theorem view_nat_ne_none_of_viewOf {ctors : List Lam.CtorInfo}
    {tys : Nat → Option (Rt.Sig × Rt.FoTy)}
    (hty : tys 0 = some ({}, .nat)) (n : Nat) :
    Rt.viewOf ctors tys 0 (some (.nat n)) ≠ none := by
  simp [Rt.viewOf, hty, Rt.tagify]

private theorem view_nat_ne_none_of_treeViewOf {ctors : List Lam.CtorInfo}
    {tys : Nat → Option (Rt.Sig × Rt.FoTy)}
    (hty : tys 0 = some ({}, .nat)) (n : Nat) :
    Recheck.RcReplay.treeViewOf ctors tys 0 (some (.nat n)) ≠ none := by
  simp [Recheck.RcReplay.treeViewOf, hty, Rt.Rc.Procs.Readback.treeView]

private theorem byteNotStuck_of_groundShapeRA {r : EnvReading}
    {src : Program} {checked : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)}
    {ids : Exe.ByteArrayIds} {target : Ixon.Address} {addrs : BytesAddrs} {abi : Abi}
    (hok : GroundOkStdinRA r src (Lam.Erase.Input.ofProgram src checked) (view 0)
      ids target addrs abi)
    {sc : SrcShape.Cert} (hc : SrcShape.certOkT src sc = true)
    {root : CId} {dBa : Nat} {res : FoTy}
    (hroot : src.roots.head? = some (target, root))
    (hres : resTy src root = some res)
    (hs : shapeByteRootBT src sc ids root dBa res = true)
    (hviewNat : Recheck.resultTy src root = some .nat → ∀ n : Nat, view 0 (some (.nat n)) ≠ none)
    (pArr pList : Slot) (bs : List UInt8) :
    ¬ IxCC.Exe.Bytes.ByteSourceStuck src checked view ids pArr pList bs := by
  have hroot0 : src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  cases res with
  | nat =>
    simp only [shapeByteRootBT, Bool.and_eq_true, decide_eq_true_eq] at hs
    refine SrcShape.byteNotStuck_of_certT hc hroot0 hs.1 ?_ pArr pList bs
    intro v hv
    obtain ⟨n, rfl⟩ := hv.nat_inv
    have hobs : Exe.Bytes.srcObsOf src checked (.lit n) = some (.nat n) := obsOf_lit _ n
    rw [hobs]
    exact hviewNat hs.2 n
  | enum D =>
    simp only [shapeByteRootBT, Bool.and_eq_true] at hs
    obtain ⟨hbr, hB⟩ := hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
    have hsig := SrcShape.sigOkT_of_certT hc
    obtain ⟨_, _, _, _, _, _, _, root', res', hroot', hres', _, _, _, _, hRes⟩ := hok
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hrr, hres] at hres'
    have hD : FoTy.enum D = res' := Option.some.inj hres'
    subst hD
    obtain ⟨addrs', -, -, hall⟩ := hRes
    refine SrcShape.byteNotStuck_of_certT hc hroot0 hbr ?_ pArr pList bs
    intro v hv
    refine SrcShape.view_enum_okT (src := src) (ch := checked) (view := view) (r := 0)
      (sig := sc.sig) hcs ?_ v hv
    intro c' hc'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc'
    obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs hcs i c' hi
    obtain ⟨hl, t, hvt, -, -⟩ := hall c' s lv i ty hd
    refine ⟨hl, ?_⟩
    show view 0 (obsOf (Lam.Erase.Input.ofProgram src checked) (.con c' [] [] [])) ≠ none
    rw [hvt]
    exact Option.some_ne_none _

/-! ## Headline soundness theorems (`verifySoundStdinA_tier1Core`, `verifySoundStdinA_sound`, `verifySoundStdinA_tier1Of`) -/

/-- **Reading-parametric soundness of `verifySoundStdinA`** across all four `ZeroOrRcRawCert`
replay paths (zero-RC/immortal, plain-RC, zero-RC `--opt`, plain-RC `--opt`), with F6a `Array`
primitives and Route M `LetTyped` grounding. -/
theorem verifySoundStdinA_tier1Core {claim : Claim} {addrs : BytesAddrs}
    {r : EnvReading} {core : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa : Nat}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (hconv : claim.abi.convention = .stdinBytes addrs)
    (h : verifySoundStdinA claim r core cfg P cert sc sch dBa κ Sl Inst = some m) :
    r.keyAt claim.target ≠ none ∧
    LayoutIs claim core ∧
    Tier1StdinOnFile.{u} claim addrs r core ∧
    ∃ (rep : Replayed), replayOneBytes cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  unfold verifySoundStdinA at h
  simp only [hconv] at h
  cases hrep : replayOneBytes cfg P cert with
  | none => simp only [hrep] at h; cases h
  | some rep =>
    simp only [hrep] at h
    cases hhead : rep.artifact.roots.head? with
    | none => simp only [hhead] at h; cases h
    | some r0 =>
      simp only [hhead] at h
      cases hids : Exe.rootByteArrayIds? rep.artifact.src r0 with
      | none => simp only [hids] at h; cases h
      | some ids =>
        simp only [hids] at h
        cases hb : Exe.buildBytesFor rep.artifact claim.layout (allowArr := cert.policyTier == 1) with
        | error e => simp only [hb] at h; cases h
        | ok built =>
          obtain ⟨inp, ce⟩ := built
          simp only [hb] at h
          split at h
          · rename_i hcond
            simp only [Option.some.injEq] at h
            simp only [Bool.and_eq_true, X86.ELF.bytesEq_eq, beq_iff_eq] at hcond
            obtain ⟨⟨hbytes, hcertOk⟩, hground⟩ := hcond
            obtain ⟨hok, root, res, hroot, hres, hshape⟩ := groundShapeStdinPredA_sound hground
            have hlay : LayoutIs claim core := by
              rw [hbytes]
              exact layoutIs_of_buildBytesFor hb
            have hexec : execImage ce.checked.bytes = ce.checked.bytes :=
              execImage_checked ce.checked
            have hroot0 : rep.src.roots[0]? = some (claim.target, root) := by
              rw [← List.head?_eq_getElem?]; exact hroot
            have htier : Tier1StdinOnFile.{u} claim addrs r core := by
              rw [hbytes]
              have hok0 := hok
              obtain ⟨sch', κ', lpsOf', ann', Sl', Inst', aux', root', res',
                hroot', hres', hkey', hAddrs', hIds', hG', hRes'⟩ := hok
              have hrr : root' = root :=
                (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
              subst hrr
              rw [hres] at hres'
              have hresEq : res = res' := Option.some.inj hres'
              subst hresEq
              have hcanon : ∀ bs : List UInt8,
                  ReturnsCanonByte rep.src ids (u8TypeSlot sch') (u8TypeSlot sch') bs :=
                fun bs => returnsCanonByte_of_shapeT hcertOk hroot hres hshape
                  (u8TypeSlot sch') (u8TypeSlot sch') bs
              cases cert with
              | zero c =>
                simp only [replayOneBytes] at hrep
                cases hrun : Recheck.runBytes cfg P c with
                | error _ => rw [hrun] at hrep; cases hrep
                | ok a =>
                  rw [hrun] at hrep; cases hrep
                  have hbuild0 : Exe.buildBytes a claim.layout = .ok ⟨inp, ce⟩ := by
                    simpa [Exe.buildBytesFor, ZeroOrRcRawCert.policyTier, Replayed.artifact] using hb
                  have hnoStuck : ∀ bs : List UInt8,
                      ¬ IxCC.Exe.Bytes.ByteSourceStuck a.src a.checked a.front.view ids
                        (u8TypeSlot sch') (u8TypeSlot sch') bs := fun bs =>
                    byteNotStuck_of_groundShapeRA hok0 hcertOk hroot hres hshape
                      (fun hrt => view_nat_ne_none_of_viewOf (SrcShape.tys_nat_of_resultTy hroot0 hrt))
                      (u8TypeSlot sch') (u8TypeSlot sch') bs
                  intro args _ s₀ hload σ hσ
                  unfold FileTrace at hσ; rw [hexec] at hσ
                  have hout := byteExeOutcomeT_noStuck
                    (IxCC.Exe.Bytes.byte_exe_soundT hrun hbuild0 hhead hids
                      (u8TypeSlot sch') (u8TypeSlot sch')
                      (LoadedFile.toLoaded ce.checked hload) hσ) hnoStuck
                  exact tier1StdinClauses_of_outcomeTA.{u} hroot' hres hkey' hAddrs' hIds' hG' hRes'
                    (viewNat_viewOf _ _ 0) hcanon hout
              | plainRc c =>
                simp only [replayOneBytes] at hrep
                cases hrun : Recheck.RcReplay.runRawFullBytes cfg P c with
                | error _ => rw [hrun] at hrep; cases hrep
                | ok full =>
                  rw [hrun] at hrep; cases hrep
                  obtain ⟨hrunU, _⟩ := Recheck.RcReplay.runRawFullBytes_to_runUnifiedBytes hrun
                  have hfir : full.toRecheckArtifact.fir = full.artifact.front.fir := rfl
                  have hbuildRc : (if full.artifact.front.fir.hasArrPrim
                      then Exe.buildBytesArr full.toRecheckArtifact claim.layout
                      else Exe.buildBytes full.toRecheckArtifact claim.layout) = .ok ⟨inp, ce⟩ := by
                    simpa [Exe.buildBytesFor, ZeroOrRcRawCert.policyTier, Replayed.artifact, hfir] using hb
                  have hnoStuck : ∀ bs : List UInt8,
                      ¬ IxCC.Exe.Bytes.ByteSourceStuck full.artifact.front.src
                        full.artifact.front.checked full.artifact.front.view ids
                        (u8TypeSlot sch') (u8TypeSlot sch') bs := fun bs =>
                    byteNotStuck_of_groundShapeRA hok0 hcertOk hroot hres hshape
                      (fun hrt => view_nat_ne_none_of_treeViewOf (by
                        have h0 : full.artifact.front.src.roots[0]? = some (claim.target, root') := hroot0
                        have hr : Recheck.resultTy full.artifact.front.src root' = some .nat := hrt
                        simp [Recheck.RcReplay.Front.tys, h0, Recheck.rootTy, hr]))
                      (u8TypeSlot sch') (u8TypeSlot sch') bs
                  intro args _ s₀ hload σ hσ
                  unfold FileTrace at hσ; rw [hexec] at hσ
                  have hout := byteExeOutcomeT_noStuck
                    (IxCC.Exe.Bytes.Rc.byte_exe_soundT hrunU rfl rfl rfl rfl rfl hbuildRc hhead hids
                      (u8TypeSlot sch') (u8TypeSlot sch')
                      (LoadedFile.toLoaded ce.checked hload) hσ) hnoStuck
                  exact tier1StdinClauses_of_outcomeTA.{u} hroot' hres hkey' hAddrs' hIds' hG' hRes'
                    (viewNat_treeViewOf _ _ 0) hcanon hout
              | opt c =>
                simp only [replayOneBytes] at hrep
                cases hrun : Recheck.OptReplay.runOptBytes cfg P c with
                | error _ => rw [hrun] at hrep; cases hrep
                | ok optArt =>
                  rw [hrun] at hrep; cases hrep
                  have hbuild0 : Exe.buildBytes optArt.toRecheckArtifact claim.layout = .ok ⟨inp, ce⟩ := by
                    simpa [Exe.buildBytesFor, ZeroOrRcRawCert.policyTier, Replayed.artifact] using hb
                  have hnoStuck : ∀ bs : List UInt8,
                      ¬ IxCC.Exe.Bytes.ByteSourceStuck optArt.front.src optArt.front.checked
                        optArt.front.view ids (u8TypeSlot sch') (u8TypeSlot sch') bs := fun bs =>
                    byteNotStuck_of_groundShapeRA hok0 hcertOk hroot hres hshape
                      (fun hrt => view_nat_ne_none_of_viewOf (SrcShape.tys_nat_of_resultTy hroot0 hrt))
                      (u8TypeSlot sch') (u8TypeSlot sch') bs
                  intro args _ s₀ hload σ hσ
                  unfold FileTrace at hσ; rw [hexec] at hσ
                  have hout := byteExeOutcomeT_noStuck
                    (IxCC.Exe.Bytes.Opt.byte_exe_soundT hrun hbuild0 hhead hids
                      (u8TypeSlot sch') (u8TypeSlot sch')
                      (LoadedFile.toLoaded ce.checked hload) hσ) hnoStuck
                  exact tier1StdinClauses_of_outcomeTA.{u} hroot' hres hkey' hAddrs' hIds' hG' hRes'
                    (viewNat_viewOf _ _ 0) hcanon hout
              | rcOpt c =>
                simp only [replayOneBytes] at hrep
                cases hrun : Recheck.OptReplay.runOptRcRawBytes cfg P c with
                | error _ => rw [hrun] at hrep; cases hrep
                | ok rcOptArt =>
                  rw [hrun] at hrep; cases hrep
                  have hrunU := Recheck.OptReplay.runOptRcRawBytes_to_runOptRcBytes hrun
                  have hfir : rcOptArt.toRecheckArtifact.fir = rcOptArt.front.fir := rfl
                  have hbuildRc : (if rcOptArt.front.fir.hasArrPrim
                      then Exe.buildBytesArr rcOptArt.toRecheckArtifact claim.layout
                      else Exe.buildBytes rcOptArt.toRecheckArtifact claim.layout) = .ok ⟨inp, ce⟩ := by
                    simpa [Exe.buildBytesFor, ZeroOrRcRawCert.policyTier, Replayed.artifact, hfir] using hb
                  have hnoStuck : ∀ bs : List UInt8,
                      ¬ IxCC.Exe.Bytes.ByteSourceStuck rcOptArt.front.src rcOptArt.front.checked
                        rcOptArt.front.view ids (u8TypeSlot sch') (u8TypeSlot sch') bs := fun bs =>
                    byteNotStuck_of_groundShapeRA hok0 hcertOk hroot hres hshape
                      (fun hrt => view_nat_ne_none_of_treeViewOf (by
                        have h0 : rcOptArt.front.src.roots[0]? = some (claim.target, root') := hroot0
                        have hr : Recheck.resultTy rcOptArt.front.src root' = some .nat := hrt
                        simp [Recheck.RcReplay.Front.tys, h0, Recheck.rootTy, hr]))
                      (u8TypeSlot sch') (u8TypeSlot sch') bs
                  intro args _ s₀ hload σ hσ
                  unfold FileTrace at hσ; rw [hexec] at hσ
                  have hout := byteExeOutcomeT_noStuck
                    (IxCC.Exe.Bytes.RcOpt.byte_exe_soundT hrunU hbuildRc hhead hids
                      (u8TypeSlot sch') (u8TypeSlot sch')
                      (LoadedFile.toLoaded ce.checked hload) hσ) hnoStuck
                  exact tier1StdinClauses_of_outcomeTA.{u} hroot' hres hkey' hAddrs' hIds' hG' hRes'
                    (viewNat_treeViewOf _ _ 0) hcanon hout
            have hmet : MetricsMatch rep.artifact core m := by
              refine ⟨rep.policyTier, ?_, h.symm⟩
              cases rep <;> simp [Replayed.policyTier]
            exact ⟨hok.target_key, hlay, htier, rep, rfl, hmet⟩
          · cases h

/-- **Headline Route M + Array `stdinBytes` soundness theorem (`verifySoundStdinA_sound`)**:
if pure `verifySoundStdinA` accepts a `stdinBytes` claim with quality metrics `m` (across any of
the four `ZeroOrRcRawCert` replay paths: zero-RC/immortal, plain-RC, `--opt`, plain-RC `--opt`),
and `r` is the reading of `envBytes` for `claim` whose kernel environment has a model
(`HasModel r.kenv`), then:
1. `Admits claim envBytes r`;
2. **`Tier1Stdin claim addrs envBytes core`** (both stdout-prefix and exit-0 full-output clauses,
   with `args = []`, `EndOfInput σ`, and `AgreesStdin` on `stdin σ`);
3. `LayoutIs claim core`;
4. `replayOneBytes cfg P cert = some rep ∧ MetricsMatch rep.artifact core m`. -/
theorem verifySoundStdinA_sound {claim : Claim} {addrs : BytesAddrs}
    {envBytes core : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa : Nat}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (hconv : claim.abi.convention = .stdinBytes addrs)
    (h : verifySoundStdinA claim r core cfg P cert sc sch dBa κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1Stdin.{u} claim addrs envBytes core ∧
    LayoutIs claim core ∧
    ∃ (rep : Replayed), replayOneBytes cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  obtain ⟨hkey, hlay, htier, rep, hrep, hmetrics⟩ := verifySoundStdinA_tier1Core.{u} hconv h
  obtain ⟨env, hdec, hroot, hrole, hre⟩ := hread
  have hadmits : Admits.{u} claim envBytes r := ⟨env, hdec, hroot, hrole, hre, hmodel, hkey⟩
  exact ⟨hadmits, ⟨r, hadmits, htier⟩, hlay, rep, hrep, hmetrics⟩

/-- **`Tier1Of` corollary for `verifySoundStdinA`**: discharges `Tier1Of claim envBytes core`
directly without an external convention hypothesis. -/
theorem verifySoundStdinA_tier1Of {claim : Claim}
    {envBytes core : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa : Nat}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundStdinA claim r core cfg P cert sc sch dBa κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1Of.{u} claim envBytes core ∧
    LayoutIs claim core ∧
    ∃ (rep : Replayed), replayOneBytes cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  cases hconv : claim.abi.convention with
  | argvDecimal =>
    unfold verifySoundStdinA at h
    rw [hconv] at h
    cases h
  | stdinBytes addrs =>
    obtain ⟨hadm, htier, hlay, rep, hrep, hmet⟩ := verifySoundStdinA_sound.{u} hconv h hread hmodel
    exact ⟨hadm, by simpa [Tier1Of, hconv] using htier, hlay, rep, hrep, hmet⟩

/-- Convenience corollary for `verifySoundStdinAList`. -/
theorem verifySoundStdinAList_sound {claim : Claim} {addrs : BytesAddrs}
    {envBytes core : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {sch : ExtSchema} {dBa : Nat}
    {κ : List (CId × KKey)} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (hconv : claim.abi.convention = .stdinBytes addrs)
    (h : verifySoundStdinAList claim r core cfg P cert sc sch dBa κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1Stdin.{u} claim addrs envBytes core ∧
    LayoutIs claim core ∧
    ∃ (rep : Replayed), replayOneBytes cfg P cert = some rep ∧ MetricsMatch rep.artifact core m :=
  verifySoundStdinA_sound hconv h hread hmodel

/-! ## Exact axiom fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Correct.GroundedByteA.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedByteA.same

/-- info: 'IxCC.Correct.verifySoundStdinA_tier1Core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdinA_tier1Core

/-- info: 'IxCC.Correct.verifySoundStdinA_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdinA_sound

/-- info: 'IxCC.Correct.verifySoundStdinA_tier1Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundStdinA_tier1Of

end IxCC.Correct
