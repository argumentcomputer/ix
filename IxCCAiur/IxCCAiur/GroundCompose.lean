import IxCCAiur.TypedClaim
import IxCCAiur.TypedClaimExt
import IxCCAiur.Progress
import IxCCAiur.Driver
import IxCC.Recheck.Produce
import IxCC.Recheck.Proof.Parts
import IxCC.Recheck.Proof.StructuredFront
import IxCC.Recheck.Proof.GuessBridge
import IxCC.Src.KernelFront.Proof
import IxCCGrounding.Forward
import IxCCGrounding.RootCheckExt
import IxCCGrounding.CsimpQuot
import IxCCGrounding.Guess
import IxCCCorrect.AdmitsKernel
import IxCCCorrect.GroundCheck
import IxCCCorrect.GroundRoot
import IxCCCorrect.GroundShape
import IxCCCorrect.GroundExt
import IxCCCorrect.Compose
import IxCCCorrect.Tiers
import IxCK.Kernel.SetTheory.FiniteChain
import IxCK.Resource.Proof.CheckSound

/-! # End-to-End Grounded Composition `Ix ↔ IxCC.Src ↔ IxCC.Fir ↔ Formal Aiur` (`IxCCAiur.GroundCompose`)

Closes the critical `S1-01` grounding gap for the general Ix → IxCC → Aiur pipeline, alongside
`S1-05` (`Progress.checkShapeCanonNat` / `Progress.checkShapeCanonEnum` → `IxCC.Correct.ReturnsCanon`),
`S1-06` (byte-level `Driver.frontCertified` end-to-end grounding), `S1-07` (extended first-order
ABIs: `Word`, `Prod Nat Nat`, `Option Nat`, `List UInt8`, `ByteArray`), `S1-09` (non-vacuous
`(V : Type w) [Ix.Kernel.SetTheory V]` / concrete `VSet.OmegaUniverses` model instantiation and
`DefEq → Denotes` numerical agreement), `S1-10` (`resourceModeCheck` → `IxCK.Resource.Proof.checkSound`),
`S1-11` (`IxCCGrounding.Guess.runG_guess_complete_of_cert` + `GuessBridge`), and `S1-12`
(`CsimpQuot.pins_verified_by_groundCheck` / `pins_tcb_eliminated`):

1. **Kernel model & grounding extraction (Section 1)**:
   - `acceptedEnv_strongModel`, `acceptedEnv_model_VSet`, `acceptedEnv_strongModel_VSet`:
     every `Src.KernelFront.Accepted` logical environment admits both `Ix.Kernel.Model V acc.env`
     and `Ix.Kernel.Cached.StrongModel V acc.env` in every set theory `V`, and concretely on
     `Ix.Kernel.VSet.{u}` under `Ix.Kernel.VSet.OmegaUniverses.{u}`.
   - `firView`, `groundCheckFir`, `enumNoAliasB`, `groundShapeCheckFir`: production-grade
     `FrontFir` view and grounding/shape checkers delegating to `IxCC.Correct.groundCheck`.
   - `groundCheck_spec`, `natBasis_of_grounded`, `exactDeclared_of_arity`,
     `exactDeclaredFO_of_arity`, `closedExpr_mkAppN_const_lits`, `obsOf_con_nil_eq_ctor`.
2. **`ReturnsCanon` from canonical shape checks (Section 2, `S1-05`)**:
   - `returnsCanon_of_checkShapeCanonNat`, `returnsCanon_of_checkShapeCanonEnum`.
3. **End-to-end grounded `TypedClaim` `Nat` theorems (Section 4, `S1-01` + `S1-09`)**:
   - `grounded_typed_accepted_nat_sameDenotation`, `grounded_typed_accepted_nat`,
     `grounded_typed_accepted_nat_of_groundShapeCheckFir`,
     `grounded_typed_accepted_nat_model`, `grounded_typed_accepted_nat_VSet`,
     `grounded_typed_accepted_nat_defEq_eq`, `grounded_typed_accepted_nat_defEq_eq_VSet`,
     `grounded_typed_accepted_nat_isDefEqCore_eq`.
4. **End-to-end grounded `TypedClaim` enumeration theorems (Section 5, `S1-01`)**:
   - `grounded_typed_accepted_enum_sameDenotation`, `grounded_typed_accepted_enum`,
     `grounded_typed_accepted_enum_of_groundShapeCheckFir`,
     `grounded_typed_accepted_enum_model`, `grounded_typed_accepted_enum_VSet`.
5. **End-to-end grounded base `Progress.accepted_nat` theorems (Section 6, `S1-01`)**:
   - `grounded_accepted_nat_sameDenotation`, `grounded_accepted_nat`,
     `grounded_accepted_nat_of_groundShapeCheckFir`,
     `grounded_accepted_nat_model`, `grounded_accepted_nat_VSet`,
     `grounded_accepted_nat_defEq_eq`.
6. **End-to-end Square 1 + Square 2 forward simulation `Ix → Src → Fir` (Section 7, `S1-01` + `S1-02`)**:
   - `grounded_src_to_fir_forward_nat`, `grounded_src_to_fir_forward_nat_VSet`,
     `grounded_src_to_fir_forward_nat_isDefEqCore`, `grounded_src_to_fir_forward_nat_of_shape`.
7. **End-to-end grounded `TypedClaimExt` theorems (Section 8, `S1-01` + `S1-07`)**:
   - `grounded_typed_accepted_word` (+ `_VSet`),
     `grounded_typed_accepted_natTuple` (+ `_VSet`),
     `grounded_typed_accepted_optionNat` (+ `_VSet`),
     `grounded_typed_accepted_byteList` (+ `_VSet`),
     `grounded_typed_accepted_byteArray` (+ `_VSet`).
8. **Byte-level `Driver.frontCertified` end-to-end grounding (Section 9, `S1-01` + `S1-06`)**:
   - `grounded_driver_frontCertified_nat` (+ `_VSet`),
     `grounded_driver_frontAutoCertified_nat` (+ `_VSet`).
9. **`resourceModeCheck` semantic bridge (Section 10, `S1-10`)**:
   - `resourceModeCheck_sound`, `driver_frontCertified_resourceMode_sound`,
     `driver_frontCertified_resourceMode_modeSafe_of_reads`.
10. **Pin-independence (`S1-12`) & guess-completeness (`S1-11`) composition (Section 11)**:
    - `grounded_pins_independent_of_source`, `pins_tcb_eliminated`,
      `groundCheck_independent_of_pins_source`,
    - `grounded_guess_complete_of_cert` (+ `_VSet`),
      `grounded_guess_complete_to_fir` (+ `_VSet`).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`.
Every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.GroundCompose

open Aiur Aiur.Generic
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.Claim
open IxCC.AiurBackend.Progress
open IxCC.AiurBackend.TypedClaim
open IxCC.AiurBackend.TypedClaimExt
  (obsNatTuple obsByteList obsByteArray DataByteListDecl DataByteArrayDecl DataByteListRomRel
   typed_accepted_word typed_accepted_natTuple typed_accepted_optionNat
   typed_accepted_byteList typed_accepted_byteArray)

universe u w

/-! ## 1. Kernel Models, `FrontFir` Grounding Checkers, and Extraction Lemmas -/

/-- Every `Src.KernelFront.Accepted` logical environment admits a `StrongModel V acc.env`
in every set theory `(V : Type w) [Ix.Kernel.SetTheory V]`. -/
theorem acceptedEnv_strongModel (V : Type w) [Ix.Kernel.SetTheory V]
    (acc : Src.KernelFront.Accepted) :
    Nonempty (Ix.Kernel.Cached.StrongModel V acc.env) := by
  obtain ⟨-, t, pre, constants, -, -, -, hc⟩ :=
    Ix.Kernel.Admission.checkBytesTieredUsing_ok acc.accepted
  obtain ⟨ev, decls, hdecls⟩ :=
    Ix.Kernel.Admission.checkConstantsWith_checkDecls
      (Ix.Kernel.Admission.checkConstantsTiered_ok V hc).1
  exact Ix.Kernel.Cached.checkDecls_strongModel_cfg V hdecls

/-- Concrete `VSet.{u}` model existence for any `Src.KernelFront.Accepted` environment under
`Ix.Kernel.VSet.OmegaUniverses.{u}` (`S1-09`, zero abstract `SetTheory` parameter). -/
theorem acceptedEnv_model_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (acc : Src.KernelFront.Accepted) :
    Nonempty (@Ix.Kernel.Model .anon Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) acc.env) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact Correct.acceptedEnv_model Ix.Kernel.VSet.{u} acc

/-- Concrete `VSet.{u}` `StrongModel` existence for any `Src.KernelFront.Accepted` environment
under `Ix.Kernel.VSet.OmegaUniverses.{u}` (`S1-09`). -/
theorem acceptedEnv_strongModel_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (acc : Src.KernelFront.Accepted) :
    Nonempty (@Ix.Kernel.Cached.StrongModel .anon Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) acc.env) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact acceptedEnv_strongModel Ix.Kernel.VSet.{u} acc

/-- Concrete `VSet.{u}` `StrongModel` existence and denotation equality for two kernel terms
under `Ix.Kernel.VSet.OmegaUniverses.{u}` (`S1-09`, zero abstract `SetTheory` parameter). -/
def StrongModelDenotesEqVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (env : Grounding.KEnv) (e₁ e₂ : Grounding.KExpr) : Prop :=
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  ∃ sm : Ix.Kernel.Cached.StrongModel Ix.Kernel.VSet.{u} env,
    ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → Ix.Kernel.VSet.{u}),
      ∃ X, Ix.Kernel.Denotes sm.model.cval env φ ρ e₁ X ∧
        Ix.Kernel.Denotes sm.model.cval env φ ρ e₂ X

/-- View for the Aiur / `FrontFir` backend:
- on `some (.nat n)`: reports `some (some (.nat n))`
- on `some (.ctor cid [])`: looks up `cid` in root 0's `resultCtors` and reports its `0`-based index
- otherwise: `some none`. -/
def firView (src : Src.Program) : Correct.View
  | some (.nat n) => some (some (.nat n))
  | some (.ctor cid []) =>
    match src.roots.head? with
    | some (_, root) =>
      match (Correct.resultCtors src root).idxOf? cid with
      | some t => some (some (.ctor t []))
      | none => some none
    | none => some none
  | _ => some none

/-- Pipeline grounding check on a `FrontFir` artifact: runs `IxCC.Correct.groundCheck`
with `firView f.src`. -/
def groundCheckFir (k : Src.KernelFront.Kernel) (f : Recheck.FrontFir) (c : Recheck.Cert)
    (target : Ixon.Address) : Except String Correct.Abi :=
  Correct.groundCheck k f.src f.checked c.relevance (firView f.src) target

/-- Decidable check that every 0-param, 0-field constructor declared for enumeration `D` is listed
in `enumCtors src D` and is not aliased by erasure (`I.alias c = c`). -/
def enumNoAliasB (src : Src.Program) (checked : Src.Relevance.Checked) (D : Src.CId) : Bool :=
  let I := Lam.Erase.Input.ofProgram src checked
  match Grounding.enumCtors src D with
  | some cs => Correct.ctorsListedB src D cs && cs.all fun c => decide (I.alias c = c)
  | none => false

theorem enumNoAliasB_sound {src : Src.Program} {checked : Src.Relevance.Checked} {D : Src.CId}
    (h : enumNoAliasB src checked D = true) {c : Src.CId} {s : Bool} {lv i : Nat} {ty : Src.Term}
    (hd : src.decl? c = some (.ctor s lv D i 0 0 ty)) :
    (Lam.Erase.Input.ofProgram src checked).alias c = c := by
  unfold enumNoAliasB at h
  cases hcs : Grounding.enumCtors src D with
  | none => simp [hcs] at h
  | some cs =>
    simp only [hcs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2 c (Correct.ctorsListed_sound h.1 hd)

/-- **Combined grounding + canonical-shape check for `FrontFir` (Aiur backend)**:
runs `groundCheckFir` (`IxCC.Correct.groundCheck` with `firView f.src`), then verifies
`SrcShape.certOk f.src sc`, `Correct.shapeRootB f.src sc root (arityOf f.src root) res`,
and (at an enumeration result `D`) `enumNoAliasB f.src f.checked D`. -/
def groundShapeCheckFir (k : Src.KernelFront.Kernel) (f : Recheck.FrontFir) (c : Recheck.Cert)
    (sc : SrcShape.Cert) (target : Ixon.Address) : Except String Correct.Abi :=
  match groundCheckFir k f c target with
  | .error e => .error e
  | .ok abi =>
    match f.src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match Correct.resTy f.src root with
      | none => .error "resultType"
      | some res =>
        if SrcShape.certOk f.src sc then
          if Correct.shapeRootB f.src sc root (Correct.arityOf f.src root) res then
            match res with
            | .nat => .ok abi
            | .enum D =>
              if enumNoAliasB f.src f.checked D then .ok abi
              else .error "enum: a constructor of the result enumeration is aliased by erasure"
          else .error "shape: the certificate does not list root 0 at its first-order type"
        else .error "shape: certOk refused the certificate"

/-- Soundness of `IxCC.Correct.groundCheck` exposing the concrete key map `Correct.keyMap k.rd`
(rather than hiding `κ` existentially inside `Correct.GroundOk`). -/
theorem groundCheck_spec {k : Src.KernelFront.Kernel} {src : Src.Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : Correct.View}
    {target : Ixon.Address} {abi : Correct.Abi}
    (h : Correct.groundCheck k src checked ann view target = .ok abi) :
    ∃ (root : Src.CId) (res : Grounding.FoTy),
      src.roots.head? = some (target, root) ∧
      Correct.resTy src root = some res ∧
      Correct.keyOf k.acc target = some (Correct.keyMap k.rd root) ∧
      abi.params = List.replicate (Correct.arityOf src root) Correct.ArgTy.nat ∧
      Correct.Grounded src k.acc.env (Correct.keyMap k.rd)
        (Correct.lpsMap k.acc.env (Correct.keyMap k.rd)) ann
        (Correct.closureOf src root)
        ((Grounding.instWalk src [root] Correct.instFuel).getD [])
        root (List.replicate (Correct.arityOf src root) Grounding.FoTy.nat) res ∧
      Correct.ResultOk src (Lam.Erase.Input.ofProgram src checked) view
        (Correct.keyOf k.acc) (Correct.keyMap k.rd) res abi.result := by
  unfold Correct.groundCheck at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    cases hres : Correct.resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h
      dsimp only at h
      split at h
      · split at h
        · rename_i hbud hok
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Correct.groundOkB_sound hok
          simp only [Except.ok.injEq] at h
          subst h
          subst h7
          refine ⟨root, res, rfl, hres, ?_, rfl,
            ⟨h2, h3, h4, h5, h6, Grounding.rootFacts_of_check h1⟩, ?_⟩
          · rw [Correct.keyOf_def]; exact h8
          · rw [Correct.keyOf_eq]; exact Correct.resultOk_sound h9
        · cases h
      · cases h

/-- `Correct.Grounded` on `selEnv` implies `Grounding.NatBasis` on the underlying kernel
environment `env` (since `selEnv` only retypes `.defnInfo` entries, never `Nat`/`.ctorInfo`). -/
theorem natBasis_of_grounded {p : Src.Program} {env : Grounding.KEnv}
    {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {ann : Src.Relevance.Ann} {Sl : List Src.CId} {Inst : List (Src.CId × Src.Levels)}
    {root : Src.CId} {args : List Grounding.FoTy} {res : Grounding.FoTy}
    (hG : Correct.Grounded p env κ lpsOf ann Sl Inst root args res) :
    Grounding.NatBasis env := by
  have hS := Grounding.selRetype_selEnv p env κ Sl
  have hN' := (Grounding.groundFactsWP_of_check (Grounding.groundCheckWP_of_WPP hG.check)).natBasis
  obtain ⟨ci', hnat', hlp'⟩ := hN'.nat
  obtain ⟨ci, hnat, hrt⟩ := Grounding.find?_back hS hnat'
  obtain ⟨cvZ, hZ', hZn, hZt, hZl⟩ := hN'.zero
  obtain ⟨cvS, hS', hSn, hSt, hSl⟩ := hN'.succ
  refine ⟨⟨ci, hnat, by rw [← hrt.levelParams]; exact hlp'⟩,
    ⟨cvZ, (Grounding.find?_nondefn hS (fun _ _ _ h => by cases h)).mp hZ', hZn, hZt, hZl⟩,
    ⟨cvS, (Grounding.find?_nondefn hS (fun _ _ _ h => by cases h)).mp hS', hSn, hSt, hSl⟩⟩

/-- Matching `Correct.arityOf src root` at root 0 discharges `Recheck.ExactDeclared`. -/
theorem exactDeclared_of_arity {src : Src.Program} {addr : Ixon.Address} {root : Src.CId}
    (hroot : src.roots.head? = some (addr, root))
    {ns : List Nat} (hlen : ns.length = Correct.arityOf src root) :
    Recheck.ExactDeclared src (0, ns) := by
  intro addr' c' hget n hdecl
  rw [← List.head?_eq_getElem?, hroot] at hget
  have hc : c' = root := (Prod.mk.inj (Option.some.inj hget)).2.symm
  subst hc
  unfold Recheck.declaredParams at hdecl
  cases hd : src.decl? c' with
  | none => simp [hd] at hdecl
  | some d =>
    simp only [hd, Option.map_some, Option.some.injEq] at hdecl
    rw [hlen, Correct.arityOf, hd]
    exact hdecl

/-- Matching `Correct.arityOf src root` at root 0 discharges `Recheck.ExactDeclaredFO`. -/
theorem exactDeclaredFO_of_arity {src : Src.Program} {addr : Ixon.Address} {root : Src.CId}
    (hroot : src.roots.head? = some (addr, root))
    {arity : Nat} (hlen : arity = Correct.arityOf src root) :
    Recheck.ExactDeclaredFO src 0 arity := by
  intro addr' c' hget n hdecl
  rw [← List.head?_eq_getElem?, hroot] at hget
  have hc : c' = root := (Prod.mk.inj (Option.some.inj hget)).2.symm
  subst hc
  unfold Recheck.declaredParams at hdecl
  cases hd : src.decl? c' with
  | none => simp [hd] at hdecl
  | some d =>
    simp only [hd, Option.map_some, Option.some.injEq] at hdecl
    rw [hlen, Correct.arityOf, hd]
    exact hdecl

/-- `Expr.mkAppN` preserves `Grounding.ClosedExpr`. -/
theorem closedExpr_mkAppN {md : Ix.Kernel.Mode} :
    ∀ {f : Ix.Kernel.Expr md} {es : List (Ix.Kernel.Expr md)},
      Grounding.ClosedExpr f → (∀ e ∈ es, Grounding.ClosedExpr e) →
      Grounding.ClosedExpr (Ix.Kernel.Expr.mkAppN f es)
  | _, [], hf, _ => hf
  | f, e :: es, hf, hes => by
    refine closedExpr_mkAppN (f := .app f e) ?_ (fun a ha => hes a (List.mem_cons_of_mem _ ha))
    have he := hes e List.mem_cons_self
    exact ⟨by simp [Ix.Kernel.Expr.hasFvar, hf.1, he.1],
      by simp [Ix.Kernel.Expr.looseBVarsBounded, hf.2, he.2]⟩

/-- Any kernel constant applied to `Nat` literals is closed (`Grounding.ClosedExpr`). -/
theorem closedExpr_mkAppN_const_lits (k : Grounding.KKey) (ns : List Nat) :
    Grounding.ClosedExpr
      (Ix.Kernel.Expr.mkAppN (.const k [])
        (ns.map fun n => (Grounding.litE n : Grounding.KExpr))) :=
  closedExpr_mkAppN ⟨rfl, rfl⟩ fun e he => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp he
    exact ⟨rfl, rfl⟩

/-- If erasure observes a fieldless constructor value `.con c ls ps []` as `some (.ctor cid [])`,
then `I.alias c = cid`. -/
theorem obsOf_con_nil_eq_ctor {I : Lam.Erase.Input} {c cid : Src.CId}
    {ls : Src.Levels} {ps : List Src.Slot} {s : Bool} {lv D i : Nat} {ty : Src.Term}
    (hd : I.decl? c = some (.ctor s lv D i 0 0 ty))
    (hobs : Correct.obsOf I (.con c ls ps []) = some (.ctor cid [])) :
    I.alias c = cid := by
  unfold Correct.obsOf at hobs
  rw [Lam.Erase.Proof.eraseVal_con, hd] at hobs
  dsimp only at hobs
  cases hu : I.unbox? D (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) with
  | some j =>
    rw [hu] at hobs
    cases j <;> simp [Lam.Erase.eraseNth_eq_nil] at hobs
  | none =>
    rw [hu] at hobs
    dsimp only at hobs
    -- A fieldless constructor value never takes the native-array branch: that branch erases a
    -- value with no field to `none`.
    split at hobs
    · simp at hobs
    · simp only [Lam.Erase.eraseKept_eq_nil, Option.map_some, Option.bind_some,
        Lam.Erase.Input.ctorKey, Lam.Erase.Proof.obsV, Lam.Erase.Proof.obsList,
        Option.some.injEq, Sem.Obs.ctor.injEq] at hobs
      exact hobs.1

/-! ## 2. Canonical Shapes → `Correct.resTy` & `Correct.ReturnsCanon` (`S1-05`) -/

/-- `Recheck.resultTy src c = some .nat` implies `Correct.resTy src c = some .nat`. -/
theorem resTy_nat_of_resultTy {src : Src.Program} {c : Src.CId}
    (h : Recheck.resultTy src c = some .nat) :
    Correct.resTy src c = some .nat := by
  unfold Recheck.resultTy at h
  cases hd : src.decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    dsimp only at h
    cases hp : (Src.Term.pis d.type).2 with
    | const r us =>
      cases us with
      | nil =>
        rw [hp] at h
        dsimp only at h
        by_cases hn : (some r == src.known.nat) = true
        · have heq : some r = src.known.nat := beq_iff_eq.mp hn
          simp only [Correct.resTy, Correct.resConst, hd, hp, Option.map_some, Option.some.injEq]
          simp only [heq, ↓reduceIte]
        · have hf : (some r == src.known.nat) = false := Bool.eq_false_iff.mpr hn
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
          split at h <;> cases h
      | cons _ _ => rw [hp] at h; cases h
    | _ => rw [hp] at h; cases h

/-- `Progress.enumRootCanonOk src cert r n D = true` implies `Correct.resTy src c = some (.enum D)`. -/
theorem resTy_enum_of_enumRootCanonOk {src : Src.Program} {cert : SrcShape.Cert}
    {r n : Nat} {addr : Ixon.Address} {c D : Src.CId}
    (hroot : src.roots[r]? = some (addr, c))
    (h : enumRootCanonOk src cert r n D = true) :
    Correct.resTy src c = some (.enum D) := by
  unfold enumRootCanonOk at h
  rw [hroot] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hdecl := h.2
  cases hd : src.decl? c with
  | none => rw [hd] at hdecl; simp at hdecl
  | some d =>
    rw [hd] at hdecl
    dsimp only at hdecl
    cases hp : (Src.Term.pis d.type).2 with
    | const d' us =>
      cases us with
      | nil =>
        rw [hp] at hdecl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hdecl
        obtain ⟨rfl, hne⟩ := hdecl
        simp [Correct.resTy, Correct.resConst, hd, hp, hne]
      | cons _ _ => rw [hp] at hdecl; simp at hdecl
    | _ => rw [hp] at hdecl; simp at hdecl

/-- **`S1-05` (`Nat`)**: `Progress.checkShapeCanonNat` at root 0 implies `IxCC.Correct.ReturnsCanon`
via `IxCC.Correct.returnsCanon_of_shape`. -/
theorem returnsCanon_of_checkShapeCanonNat {src : Src.Program} {cert : SrcShape.Cert}
    {addr : Ixon.Address} {root : Src.CId}
    (hroot : src.roots.head? = some (addr, root)) {ns : List Nat}
    (hshape : checkShapeCanonNat src cert 0 ns.length = true) :
    Correct.ReturnsCanon src ns := by
  have hcert := certOk_of_checkShapeCanonNat hshape
  have hnat := natRootOk_of_checkShapeCanonNat hshape
  unfold SrcShape.natRootOk at hnat
  have hroot0 : src.roots[0]? = some (addr, root) := by rw [← List.head?_eq_getElem?]; exact hroot
  rw [hroot0] at hnat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
  have hres : Correct.resTy src root = some .nat := resTy_nat_of_resultTy hnat.2
  have hsb : Correct.shapeRootB src cert root ns.length .nat = true := by
    simp only [Correct.shapeRootB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hnat.1, hnat.2⟩
  exact Correct.returnsCanon_of_shape hcert hroot hres hsb

/-- **`S1-05` (enumeration)**: `Progress.checkShapeCanonEnum` at root 0 implies
`IxCC.Correct.ReturnsCanon` via `IxCC.Correct.returnsCanon_of_shape`. -/
theorem returnsCanon_of_checkShapeCanonEnum {src : Src.Program} {cert : SrcShape.Cert}
    {addr : Ixon.Address} {root D : Src.CId}
    (hroot : src.roots.head? = some (addr, root)) {ns : List Nat}
    (hshape : checkShapeCanonEnum src cert 0 ns.length D = true) :
    Correct.ReturnsCanon src ns := by
  have hcert := certOk_of_checkShapeCanonEnum hshape
  have henum := enumRootCanonOk_of_checkShapeCanonEnum hshape
  have hroot0 : src.roots[0]? = some (addr, root) := by rw [← List.head?_eq_getElem?]; exact hroot
  have hres : Correct.resTy src root = some (.enum D) :=
    resTy_enum_of_enumRootCanonOk hroot0 henum
  unfold enumRootCanonOk at henum
  rw [hroot0] at henum
  simp only [Bool.and_eq_true, decide_eq_true_eq] at henum
  have hsb : Correct.shapeRootB src cert root ns.length (.enum D) = true := by
    simp only [Correct.shapeRootB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨henum.1.1, henum.1.2⟩
  exact Correct.returnsCanon_of_shape hcert hroot hres hsb

/-- Soundness of `groundShapeCheckFir` for `Nat` results: unpacks `groundCheckFir` and
`Progress.checkShapeCanonNat` at root 0. -/
theorem groundShapeCheckFir_nat_spec {k : Src.KernelFront.Kernel} {f : Recheck.FrontFir}
    {c : Recheck.Cert} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Correct.Abi}
    (h : groundShapeCheckFir k f c sc target = .ok abi)
    (hnat : abi.result = .nat) :
    groundCheckFir k f c target = .ok abi ∧
      checkShapeCanonNat f.src sc 0 abi.arity = true := by
  unfold groundShapeCheckFir at h
  cases hg : groundCheckFir k f c target with
  | error e => rw [hg] at h; cases h
  | ok abi' =>
    rw [hg] at h
    dsimp only at h
    obtain ⟨root', res', hroot', hres', -, hparams, -, hRes⟩ := groundCheck_spec hg
    cases hr : f.src.roots.head? with
    | none => rw [hr] at h; cases h
    | some ar =>
      obtain ⟨addr, root⟩ := ar
      rw [hr] at h
      dsimp only at h
      have hrr : addr = target ∧ root = root' := by
        have := Option.some.inj (hr.symm.trans hroot')
        exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
      obtain ⟨rfl, rfl⟩ := hrr
      cases hres : Correct.resTy f.src root with
      | none => rw [hres] at h; cases h
      | some res =>
        rw [hres] at h
        dsimp only at h
        have hresEq : res = res' := Option.some.inj (hres.symm.trans hres')
        subst hresEq
        split at h
        · rename_i hcert
          split at h
          · rename_i hsb
            cases res with
            | nat =>
              simp only [Except.ok.injEq] at h
              subst h
              have har : abi'.arity = Correct.arityOf f.src root := by
                simp [Correct.Abi.arity, hparams]
              refine ⟨rfl, ?_⟩
              unfold checkShapeCanonNat SrcShape.natRootOk
              rw [har, ← List.head?_eq_getElem?, hr]
              simp only [Correct.shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hsb
              simp only [hcert, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
              exact hsb
            | «enum» D =>
              dsimp only at h
              split at h
              · simp only [Except.ok.injEq] at h
                subst h
                obtain ⟨addrs, hresA, -⟩ := hRes
                rw [hresA] at hnat
                cases hnat
              · cases h
          · cases h
        · cases h

/-- Soundness of `groundShapeCheckFir` for enumeration results: unpacks `groundCheckFir`,
`Progress.checkShapeCanonEnum`, and `enumNoAliasB` at root 0. -/
theorem groundShapeCheckFir_enum_spec {k : Src.KernelFront.Kernel} {f : Recheck.FrontFir}
    {c : Recheck.Cert} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Correct.Abi}
    {root D : Src.CId}
    (h : groundShapeCheckFir k f c sc target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    (hresD : Correct.resTy f.src root = some (.enum D)) :
    groundCheckFir k f c target = .ok abi ∧
      checkShapeCanonEnum f.src sc 0 abi.arity D = true ∧
      enumNoAliasB f.src f.checked D = true := by
  unfold groundShapeCheckFir at h
  cases hg : groundCheckFir k f c target with
  | error e => rw [hg] at h; cases h
  | ok abi' =>
    rw [hg] at h
    dsimp only at h
    obtain ⟨root', -, hroot', -, -, hparams, -, -⟩ := groundCheck_spec hg
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    subst hrr
    rw [hroot] at h
    dsimp only at h
    rw [hresD] at h
    dsimp only at h
    split at h
    · rename_i hcert
      split at h
      · rename_i hsb
        split at h
        · rename_i hnoa
          simp only [Except.ok.injEq] at h
          subst h
          have har : abi'.arity = Correct.arityOf f.src root' := by
            simp [Correct.Abi.arity, hparams]
          refine ⟨rfl, ?_, hnoa⟩
          unfold checkShapeCanonEnum enumRootCanonOk
          rw [har, ← List.head?_eq_getElem?, hroot]
          simp only [Correct.shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hsb
          simp only [hcert, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hsb, ?_⟩
          obtain ⟨r, hrConst, hrEq⟩ := Option.map_eq_some_iff.mp hresD
          unfold Correct.resConst at hrConst
          cases hd : f.src.decl? root' with
          | none => simp [hd] at hrConst
          | some d =>
            rw [hd] at hrConst
            dsimp only at hrConst ⊢
            cases hp : (Src.Term.pis d.type).2 with
            | const d' us =>
              cases us with
              | nil =>
                rw [hp] at hrConst
                simp only [Option.some.injEq] at hrConst
                subst hrConst
                by_cases hnat : some d' = f.src.known.nat
                · simp [hnat] at hrEq
                · simp only [hnat, ↓reduceIte, Grounding.FoTy.enum.injEq] at hrEq
                  subst hrEq
                  simp [hnat]
              | cons _ _ => rw [hp] at hrConst; cases hrConst
            | _ => rw [hp] at hrConst; cases hrConst
        · cases h
      · cases h
    · cases h

/-! ## 3. Kernel Admission + Faithful Reading + Canonical Relevance Bundle -/

/-- Kernel admission (`KernelFront.accept`), faithful reading (`Reading.build`), model existence
(`HasModel`), and canonical relevance (`checkCanonicalRelevance` + `front_wellAnnotated`) tying
a decoded `Ixon.V3.Env` to a `Recheck.FrontFir` artifact. -/
structure GroundedFrontWitness.{v} (env : Ixon.V3.Env) (limits : Ix.Kernel.Admission.Limits)
    (cfg : Recheck.Config) (inp : Recheck.Input) (c : Recheck.Cert)
    (f : Recheck.FrontFir) : Prop where
  readEnv : Correct.readEnv env limits = .ok (Correct.EnvReading.ofAccepted inp.kernel.acc)
  acceptedFrom : Src.KernelFront.AcceptedFrom env limits inp.kernel.acc
  hasModel : Correct.HasModel.{v} inp.kernel.acc.env
  reading : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd
  canonical : ∃ table installed,
    Src.Table.ofCert cfg.table inp.program c.table = .ok table ∧
    inp.kernel.annotateChecked { inp.program with table } = .ok c.relevance ∧
    Src.Relevance.install { inp.program with table } c.relevance = .ok installed ∧
    Src.Relevance.check installed c.relevance = .ok f.checked ∧
    Src.Relevance.Proof.WellAnnotated installed c.relevance f.checked ∧
    f.src = Src.Lazify.run installed f.checked.keys

theorem groundedFrontWitness_of_checks {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f) :
    GroundedFrontWitness.{w} env limits cfg inp c f := by
  have hfront := (Recheck.runFir_spec hf).1
  obtain ⟨table₀, htab₀, hann⟩ :=
    (Recheck.checkCanonicalRelevance_iff cfg inp c.table c.relevance).mp hcanonRel
  obtain ⟨table, installed, htab, hinst, hchk, hwa, hlaz⟩ :=
    Recheck.front_wellAnnotated hfront
  have htabEq : table₀ = table := by
    rw [htab₀] at htab
    cases htab
    rfl
  subst htabEq
  exact ⟨Correct.readEnv_of_accept hacc, (Src.KernelFront.accept_spec hacc).1,
    Correct.accepted_hasModel.{w} inp.kernel.acc, hrd,
    ⟨table₀, installed, htab₀, hann, hinst, hchk, hwa, hlaz⟩⟩

/-! ## 4. End-to-End Grounded Typed `Nat` Claims (`S1-01` + `S1-05` + `S1-09`) -/

/-- **Core grounded `TypedClaim.typed_accepted_nat` → `SameDenotation`**:
composes `Recheck.runFir`, `IxCC.Correct.groundCheck`, `Progress.checkShapeCanonNat`, and
`TypedClaim.typed_accepted_nat` to prove that an accepted unboxed-`Nat` Aiur circuit output
`y` denotes the exact same set as the kernel root constant applied to the input literals in
every `Ix.Kernel.Model V k.acc.env`. -/
theorem grounded_typed_accepted_nat_sameDenotation {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
      (Grounding.litE y.val) := by
  obtain ⟨root', res, hroot', hres, -, hparams, hG, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hroot0 : f.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hnat := natRootOk_of_checkShapeCanonNat hshape
  unfold SrcShape.natRootOk at hnat
  rw [hroot0] at hnat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
  have hresNat : Correct.resTy f.src root' = some .nat := resTy_nat_of_resultTy hnat.2
  rw [hresNat] at hres
  cases hres
  have harity : (as.map ZMod.val).length = Correct.arityOf f.src root' := by
    rw [List.length_map, hlen]
    simp [Correct.Abi.arity, hparams]
  have hcov : f.Covered c (0, as.map ZMod.val) :=
    .inl (exactDeclared_of_arity hroot harity)
  obtain ⟨kSrc, val, hrun, hobs⟩ :=
    typed_accepted_nat hf hnc hlow prepared hw hexp hret hfn acc hcov
      (checkShape_of_checkShapeCanonNat hshape)
  obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
  obtain ⟨n, rfl⟩ := canonNat_of_checkShapeCanonNat hroot0
    (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) hsrc
  have hlitObs : Sem.Lang.obs (S := CheckedProgram)
      ((Lam.Erase.Input.ofProgram f.src f.checked, Src.Value.lit n) :
        Sem.Lang.Val CheckedProgram) = some (.nat n) := rfl
  rw [hlitObs] at hobs
  have hny : n = y.val := by cases hobs; rfl
  subst hny
  rw [← harity] at hG
  intro V _ M φ ρ
  exact hG.same M hsrc ⟨y.val, rfl⟩ φ ρ

/-- **End-to-end grounded `TypedClaim.typed_accepted_nat` (`S1-01`)**:
composes `KernelFront.accept` + `Reading.build` + `Recheck.checkCanonicalRelevance` +
`Recheck.runFir` + `IxCC.Correct.groundCheck` + `Progress.checkShapeCanonNat` +
`TypedClaim.typed_accepted_nat` to conclude `GroundedFrontWitness`, target key agreement,
and `IxCC.Correct.SameDenotation inp.kernel.acc.env (mkAppN (.const (κ root) []) es) (litE y.val)`. -/
theorem grounded_typed_accepted_nat {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨root', -, hroot', -, hkey, -, -, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  exact ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
    grounded_typed_accepted_nat_sameDenotation hf hnc hlow prepared hw hexp hret hfn
      hg hroot hlen acc hshape⟩

/-- One-shot `groundShapeCheckFir` variant of `grounded_typed_accepted_nat` (discharging both
`groundCheck` and `checkShapeCanonNat` from a single executable check). -/
theorem grounded_typed_accepted_nat_of_groundShapeCheckFir {env : Ixon.V3.Env}
    {limits : Ix.Kernel.Admission.Limits} {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {shapes : SrcShape.Cert} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hgs : groundShapeCheckFir inp.kernel f c shapes target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y)) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hg, hshape⟩ := groundShapeCheckFir_nat_spec hgs hnat
  rw [← hlen] at hshape
  exact grounded_typed_accepted_nat hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret hfn
    hg hroot hlen acc hshape

/-- **Non-vacuous `(V : Type w) [Ix.Kernel.SetTheory V]` variant of `grounded_typed_accepted_nat`
(`S1-09`)**: constructs an actual `StrongModel V inp.kernel.acc.env` and proves denotation
agreement inside `sm.model` (eliminating vacuous quantification over models). -/
theorem grounded_typed_accepted_nat_model (V : Type w) [Ix.Kernel.SetTheory V]
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Grounding.litE y.val) X := by
  obtain ⟨hwit, -, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret hfn
      hg hroot hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨hwit, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- **Concrete `Ix.Kernel.VSet.{u}` variant of `grounded_typed_accepted_nat` (`S1-09`)**:
eliminates the abstract `Ix.Kernel.SetTheory V` typeclass parameter completely under the
explicit ω-chain hypothesis `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem grounded_typed_accepted_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_typed_accepted_nat_model Ix.Kernel.VSet.{u} hacc hrd hcanonRel hf hnc hlow
    prepared hw hexp hret hfn hg hroot hlen acc hshape

/-- **`S1-09` Exact `Nat` Equality against Kernel `DefEq`**:
under any `(V : Type w) [Ix.Kernel.SetTheory V]` and stored `Nat.rec` (`natRecBG`), if an
accepted unboxed-`Nat` Aiur circuit outputs `y` and the kernel's `DefEq` reduces the root
application to `litE n`, then literally `y.val = n`! -/
theorem grounded_typed_accepted_nat_defEq_eq (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true)
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n)) :
    y.val = n := by
  have hSame := grounded_typed_accepted_nat_sameDenotation.{w} hf hnc hlow prepared hw hexp hret
    hfn hg hroot hlen acc hshape
  obtain ⟨_, _, _, _, _, _, hG, _⟩ := groundCheck_spec hg
  have hN := natBasis_of_grounded hG
  have hR := Grounding.natRecStoredG_of_check hrec
  obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
  obtain ⟨X₁, hApp₁, hLit₁⟩ :=
    Grounding.defEq_denotes_exists sm
      (closedExpr_mkAppN_const_lits (Correct.keyMap k.rd root) (as.map ZMod.val))
      ⟨rfl, rfl⟩ hi₁ hi₂ hde (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
  obtain ⟨X₂, hApp₂, hLit₂⟩ := hSame V sm.model (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
  have hX : X₂ = X₁ := Ix.Kernel.Denotes_functional hApp₂ hApp₁
  subst hX
  exact Grounding.nat_denotes_inj sm.model hN hR hLit₂ hLit₁

/-- Concrete `VSet.OmegaUniverses.{u}` specialization of `grounded_typed_accepted_nat_defEq_eq`. -/
theorem grounded_typed_accepted_nat_defEq_eq_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true)
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n)) :
    y.val = n := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_typed_accepted_nat_defEq_eq Ix.Kernel.VSet.{u} hf hnc hlow prepared hw hexp
    hret hfn hg hroot hrec hlen acc hshape hi₁ hi₂ hde

/-- Executable `Ix.Kernel.isDefEqCore .verified` variant of `grounded_typed_accepted_nat_defEq_eq`. -/
theorem grounded_typed_accepted_nat_isDefEqCore_eq (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true)
    {n fuel₁ fuel₂ fuel : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.inferTypeCore .verified k.acc.env fuel₁ 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr))) = .ok t₁)
    (hi₂ : Ix.Kernel.inferTypeCore .verified k.acc.env fuel₂ 0 (Grounding.litE n) = .ok t₂)
    (hde : Ix.Kernel.isDefEqCore .verified k.acc.env fuel 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n) = .ok true) :
    y.val = n :=
  grounded_typed_accepted_nat_defEq_eq V hf hnc hlow prepared hw hexp hret hfn hg hroot hrec
    hlen acc hshape
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₁)
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₂)
    (Ix.Kernel.Rules.isDefEqCore_bridge hde)

/-! ## 5. End-to-End Grounded Typed Enumeration Claims (`S1-01` + `S1-05`) -/

/-- **Core grounded `TypedClaim.typed_accepted_enum` → `SameDenotation`**:
composes `Recheck.runFir`, `IxCC.Correct.groundCheck`, `Progress.checkShapeCanonEnum`,
`enumNoAliasB`, and `TypedClaim.typed_accepted_enum` to prove that an accepted dedicated-enum
Aiur output `Prog::E<ind>::<ctor>` denotes the exact same set as the kernel root applied to
the input literals in every `Ix.Kernel.Model V k.acc.env`. -/
theorem grounded_typed_accepted_enum_sameDenotation {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    {view : Correct.View} {target : Ixon.Address} {root D : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field)
      (.construct (enumQName ind) (ctorNameOf idx entry.key) []))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonEnum f.src shapes 0 as.length D = true)
    (hnoa : enumNoAliasB f.src f.checked D = true) :
    Correct.keyOf k.acc (f.src.addr cid) = some (Correct.keyMap k.rd cid) ∧
      Correct.SameDenotation.{w} k.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.const (Correct.keyMap k.rd cid) []) := by
  obtain ⟨root', res, hroot', hres, -, hparams, hG, hRes⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hroot0 : f.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hresD : Correct.resTy f.src root' = some (.enum D) :=
    resTy_enum_of_enumRootCanonOk hroot0 (enumRootCanonOk_of_checkShapeCanonEnum hshape)
  rw [hresD] at hres
  cases hres
  have harity : (as.map ZMod.val).length = Correct.arityOf f.src root' := by
    rw [List.length_map, hlen]
    simp [Correct.Abi.arity, hparams]
  have hcov : f.Covered c (0, as.map ZMod.val) :=
    .inl (exactDeclared_of_arity hroot harity)
  obtain ⟨kSrc, val, hrun, hobs⟩ :=
    typed_accepted_enum hf hnc hlow prepared hw hexp hret hget hkey acc hcov
      (checkShape_of_checkShapeCanonEnum hshape)
  obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
  obtain ⟨ctor, ls, s, lv, i', ty, rfl, hd⟩ :=
    canonEnum_of_checkShapeCanonEnum hroot0
      (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) hsrc
  have hdI : (Lam.Erase.Input.ofProgram f.src f.checked).decl? ctor =
      some (.ctor s lv D i' 0 0 ty) := hd
  have halias : (Lam.Erase.Input.ofProgram f.src f.checked).alias ctor = cid :=
    obsOf_con_nil_eq_ctor hdI hobs
  have hctorEq : ctor = cid := by
    rw [← halias]
    exact (enumNoAliasB_sound hnoa hd).symm
  subst hctorEq
  obtain ⟨addrs, -, -, hall⟩ := hRes
  obtain ⟨-, t, -, -, hkCtor⟩ := hall ctor s lv i' ty hd
  rw [← harity] at hG
  refine ⟨hkCtor, fun V _ M φ ρ => ?_⟩
  exact hG.same M hsrc ⟨ctor, ls, [], s, lv, i', ty, rfl, hd⟩ φ ρ

/-- **End-to-end grounded `TypedClaim.typed_accepted_enum` (`S1-01`)**:
composes `KernelFront.accept` + `Reading.build` + `Recheck.checkCanonicalRelevance` +
`Recheck.runFir` + `IxCC.Correct.groundCheck` + `Progress.checkShapeCanonEnum` +
`enumNoAliasB` + `TypedClaim.typed_accepted_enum` → `SameDenotation`! -/
theorem grounded_typed_accepted_enum {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    {view : Correct.View} {target : Ixon.Address} {root D : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field)
      (.construct (enumQName ind) (ctorNameOf idx entry.key) []))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonEnum f.src shapes 0 as.length D = true)
    (hnoa : enumNoAliasB f.src f.checked D = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      Correct.keyOf inp.kernel.acc (f.src.addr cid) = some (Correct.keyMap inp.kernel.rd cid) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.const (Correct.keyMap inp.kernel.rd cid) []) := by
  obtain ⟨root', -, hroot', -, hkeyR, -, -, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  obtain ⟨hkCtor, hsame⟩ :=
    grounded_typed_accepted_enum_sameDenotation.{w} hf hnc hlow prepared hw hexp hret hget hkey
      hg hroot hlen acc hshape hnoa
  exact ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkeyR, hkCtor, hsame⟩

/-- One-shot `groundShapeCheckFir` variant of `grounded_typed_accepted_enum`. -/
theorem grounded_typed_accepted_enum_of_groundShapeCheckFir {env : Ixon.V3.Env}
    {limits : Ix.Kernel.Admission.Limits} {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    {shapes : SrcShape.Cert} {target : Ixon.Address} {root D : Src.CId} {abi : Correct.Abi}
    (hgs : groundShapeCheckFir inp.kernel f c shapes target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    (hresD : Correct.resTy f.src root = some (.enum D))
    {as : List G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field)
      (.construct (enumQName ind) (ctorNameOf idx entry.key) [])) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      Correct.keyOf inp.kernel.acc (f.src.addr cid) = some (Correct.keyMap inp.kernel.rd cid) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.const (Correct.keyMap inp.kernel.rd cid) []) := by
  obtain ⟨hg, hshape, hnoa⟩ := groundShapeCheckFir_enum_spec hgs hroot hresD
  rw [← hlen] at hshape
  exact grounded_typed_accepted_enum hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret
    hget hkey hg hroot hlen acc hshape hnoa

/-- Non-vacuous `(V : Type w) [Ix.Kernel.SetTheory V]` variant of `grounded_typed_accepted_enum`. -/
theorem grounded_typed_accepted_enum_model (V : Type w) [Ix.Kernel.SetTheory V]
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    {view : Correct.View} {target : Ixon.Address} {root D : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field)
      (.construct (enumQName ind) (ctorNameOf idx entry.key) []))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonEnum f.src shapes 0 as.length D = true)
    (hnoa : enumNoAliasB f.src f.checked D = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (.const (Correct.keyMap inp.kernel.rd cid) []) X := by
  obtain ⟨hwit, -, -, hsame⟩ :=
    grounded_typed_accepted_enum.{w} hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret
      hget hkey hg hroot hlen acc hshape hnoa
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨hwit, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- Concrete `Ix.Kernel.VSet.{u}` variant of `grounded_typed_accepted_enum` (`S1-09`). -/
theorem grounded_typed_accepted_enum_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {ind : Src.CId} (hret : lp.exportReps[0]? = some (.enum ind))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    {view : Correct.View} {target : Ixon.Address} {root D : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field)
      (.construct (enumQName ind) (ctorNameOf idx entry.key) []))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonEnum f.src shapes 0 as.length D = true)
    (hnoa : enumNoAliasB f.src f.checked D = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.const (Correct.keyMap inp.kernel.rd cid) []) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_typed_accepted_enum_model Ix.Kernel.VSet.{u} hacc hrd hcanonRel hf hnc hlow
    prepared hw hexp hret hget hkey hg hroot hlen acc hshape hnoa

/-! ## 6. End-to-End Grounded Base `Progress.accepted_nat` Claims (`S1-01`) -/

/-- **Core grounded `Progress.accepted_nat` → `SameDenotation`** (boxed `Obj::N(y)` lowering). -/
theorem grounded_accepted_nat_sameDenotation {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : Lower.lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
      (Grounding.litE y.val) := by
  obtain ⟨root', res, hroot', hres, -, hparams, hG, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hroot0 : f.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hnat := natRootOk_of_checkShapeCanonNat hshape
  unfold SrcShape.natRootOk at hnat
  rw [hroot0] at hnat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
  have hresNat : Correct.resTy f.src root' = some .nat := resTy_nat_of_resultTy hnat.2
  rw [hresNat] at hres
  cases hres
  have harity : (as.map ZMod.val).length = Correct.arityOf f.src root' := by
    rw [List.length_map, hlen]
    simp [Correct.Abi.arity, hparams]
  have hcov : f.Covered c (0, as.map ZMod.val) :=
    .inl (exactDeclared_of_arity hroot harity)
  obtain ⟨kSrc, hsrc⟩ :=
    accepted_nat_canon hf hlow prepared hw hroot0 hexp acc hcov hshape
  rw [← harity] at hG
  intro V _ M φ ρ
  exact hG.same M hsrc ⟨y.val, rfl⟩ φ ρ

/-- **End-to-end grounded `Progress.accepted_nat` (`S1-01`)**:
composes `KernelFront.accept` + `Reading.build` + `Recheck.checkCanonicalRelevance` +
`Recheck.runFir` + `IxCC.Correct.groundCheck` + `Progress.checkShapeCanonNat` +
`Progress.accepted_nat` → `SameDenotation`! -/
theorem grounded_accepted_nat {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : Lower.lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨root', -, hroot', -, hkey, -, -, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  exact ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
    grounded_accepted_nat_sameDenotation hf hlow prepared hw hexp hg hroot hlen acc hshape⟩

/-- One-shot `groundShapeCheckFir` variant of `grounded_accepted_nat`. -/
theorem grounded_accepted_nat_of_groundShapeCheckFir {env : Ixon.V3.Env}
    {limits : Ix.Kernel.Admission.Limits} {cfg : Recheck.Config} {inp : Recheck.Input}
    {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : Lower.lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {shapes : SrcShape.Cert} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hgs : groundShapeCheckFir inp.kernel f c shapes target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.construct objQName "N" [.field y])) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hg, hshape⟩ := groundShapeCheckFir_nat_spec hgs hnat
  rw [← hlen] at hshape
  exact grounded_accepted_nat hacc hrd hcanonRel hf hlow prepared hw hexp hg hroot hlen acc hshape

/-- Non-vacuous `(V : Type w) [Ix.Kernel.SetTheory V]` variant of `grounded_accepted_nat`. -/
theorem grounded_accepted_nat_model (V : Type w) [Ix.Kernel.SetTheory V]
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : Lower.lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      ∃ sm : Ix.Kernel.Cached.StrongModel V inp.kernel.acc.env,
        ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
          ∃ X,
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
                ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
            Ix.Kernel.Denotes sm.model.cval inp.kernel.acc.env φ ρ
              (Grounding.litE y.val) X := by
  obtain ⟨hwit, -, hsame⟩ :=
    grounded_accepted_nat.{w} hacc hrd hcanonRel hf hlow prepared hw hexp hg hroot hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel V inp.kernel.acc
  exact ⟨hwit, sm, fun φ ρ => hsame V sm.model φ ρ⟩

/-- Concrete `Ix.Kernel.VSet.{u}` variant of `grounded_accepted_nat` (`S1-09`). -/
theorem grounded_accepted_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : Lower.lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck inp.kernel f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_accepted_nat_model Ix.Kernel.VSet.{u} hacc hrd hcanonRel hf hlow prepared hw
    hexp hg hroot hlen acc hshape

/-- Exact `Nat` equality `y.val = n` against kernel `DefEq` for base `Progress.accepted_nat`. -/
theorem grounded_accepted_nat_defEq_eq (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : Lower.lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true)
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n)) :
    y.val = n := by
  have hSame := grounded_accepted_nat_sameDenotation.{w} hf hlow prepared hw hexp hg hroot hlen
    acc hshape
  obtain ⟨_, _, _, _, _, _, hG, _⟩ := groundCheck_spec hg
  have hN := natBasis_of_grounded hG
  have hR := Grounding.natRecStoredG_of_check hrec
  obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
  obtain ⟨X₁, hApp₁, hLit₁⟩ :=
    Grounding.defEq_denotes_exists sm
      (closedExpr_mkAppN_const_lits (Correct.keyMap k.rd root) (as.map ZMod.val))
      ⟨rfl, rfl⟩ hi₁ hi₂ hde (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
  obtain ⟨X₂, hApp₂, hLit₂⟩ := hSame V sm.model (fun _ => 0) (fun _ => Ix.Kernel.SetTheory.empty)
  have hX : X₂ = X₁ := Ix.Kernel.Denotes_functional hApp₂ hApp₁
  subst hX
  exact Grounding.nat_denotes_inj sm.model hN hR hLit₂ hLit₁

/-! ## 7. Square 1 + Square 2 Forward Simulation `Ix → IxCC.Src → IxCC.Fir` (`S1-01` + `S1-02`) -/

/-- **End-to-end Square 1 + Square 2 forward simulation (`Ix → IxCC.Src → IxCC.Fir`, `Nat`)**:
composes `IxCCGrounding.Forward.src_forward_of_defEq_nat` (`Ix → Src`) with
`Recheck.front_fir_structured_forward_vr` (`Src → Fir`) and `Fir.Proof.vr_obsV_injective`:
for any grounded terminating `Nat` root whose closed well-typed kernel application is `DefEq`
to `litE n`, `Fir.run` evaluates to the exact literal `.lit (.nat n)`! -/
theorem grounded_src_to_fir_forward_nat (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n)) :
    ∃ kFir, Fir.run f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) ∧
      f.fir.ctors = f.anf.ctors := by
  obtain ⟨root', res, hroot', -, -, hparams, hG, hRes⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  cases res with
  | «enum» D =>
    obtain ⟨addrs, hresA, -⟩ := hRes
    rw [hresA] at hnat
    cases hnat
  | nat =>
    have harity : ns.length = Correct.arityOf f.src root' := by
      rw [hlen]
      simp [Correct.Abi.arity, hparams]
    rw [← harity] at hG
    have hN := natBasis_of_grounded hG
    have hR := Grounding.natRecStoredG_of_check hrec
    obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
    obtain ⟨kSrc, vSrc, hSrcRun, hRb⟩ :=
      Grounding.src_forward_of_defEq_nat sm hG.check hG.noCanon hG.litDefs hG.inst
        hG.headRegime hG.root hN hR (Correct.foArgs_nats f.src (Correct.keyMap k.rd) ns)
        hterm (closedExpr_mkAppN_const_lits (Correct.keyMap k.rd root') ns) hi₁ hi₂ hde
    have hvEq : vSrc = .lit n := Recheck.srcReadbackAll_eq_nat_iff.mp hRb
    subst hvEq
    have hroot0 : f.src.roots[0]? = some (target, root') := by
      rw [← List.head?_eq_getElem?]; exact hroot
    have hexact : Recheck.ExactDeclaredFO f.src 0 (ns.map fun m => (Fir.Val.lit (.nat m))).length := by
      rw [List.length_map]
      exact exactDeclaredFO_of_arity hroot harity
    obtain ⟨kFir, vAnf, w, hFirRun, hvrW, hObsEq, hCtors⟩ :=
      Recheck.front_fir_structured_forward_vr hf hroot0 hexp
        (Recheck.StructuredArgs.ofNats f ns) hexact hSrcRun
    have hoW : Fir.obsV w = some (.nat n) := hObsEq.symm.trans (Recheck.srcObs_lit f n)
    have hwEq : w = .lit (.nat n) :=
      Fir.Proof.vr_obsV_injective hvrW (.lit (.nat n)) hoW rfl
    subst hwEq
    exact ⟨kFir, hFirRun, hCtors⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_src_to_fir_forward_nat`
under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}` (zero `SetTheory` parameter). -/
theorem grounded_src_to_fir_forward_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n)) :
    ∃ kFir, Fir.run f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) ∧
      f.fir.ctors = f.anf.ctors := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_src_to_fir_forward_nat Ix.Kernel.VSet.{u} hf hexp hg hnat hroot hrec hlen
    hterm hi₁ hi₂ hde

/-- Executable `Ix.Kernel.isDefEqCore .verified` variant of `grounded_src_to_fir_forward_nat`. -/
theorem grounded_src_to_fir_forward_nat_isDefEqCore (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat f.src root (ns.map Src.Value.lit))
    {n fuel₁ fuel₂ fuel : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.inferTypeCore .verified k.acc.env fuel₁ 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) = .ok t₁)
    (hi₂ : Ix.Kernel.inferTypeCore .verified k.acc.env fuel₂ 0 (Grounding.litE n) = .ok t₂)
    (hde : Ix.Kernel.isDefEqCore .verified k.acc.env fuel 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n) = .ok true) :
    ∃ kFir, Fir.run f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) ∧
      f.fir.ctors = f.anf.ctors :=
  grounded_src_to_fir_forward_nat V hf hexp hg hnat hroot hrec hlen hterm
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₁)
    (Ix.Kernel.Rules.inferTypeCore_bridge hi₂)
    (Ix.Kernel.Rules.isDefEqCore_bridge hde)

/-- Shape-discharged variant of `grounded_src_to_fir_forward_nat`: discharges
`Grounding.ReturnsNat` from plain `Src.run` termination + `Progress.checkShapeCanonNat`. -/
theorem grounded_src_to_fir_forward_nat_of_shape (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 ns.length = true)
    (hterm : ∃ kSrc vSrc, Src.run f.src kSrc root (ns.map Src.Value.lit) = .ok vSrc)
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n)) :
    ∃ kFir, Fir.run f.fir kFir g (ns.map fun m => .lit (.nat m)) = .ok (.lit (.nat n)) ∧
      f.fir.ctors = f.anf.ctors := by
  obtain ⟨kSrc, vSrc, hrun⟩ := hterm
  have hroot0 : f.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  obtain ⟨m, rfl⟩ := canonNat_of_checkShapeCanonNat hroot0 hshape hrun
  exact grounded_src_to_fir_forward_nat V hf hexp hg hnat hroot hrec hlen
    ⟨kSrc, .lit m, m, hrun, rfl⟩ hi₁ hi₂ hde

/-! ## 8. End-to-End Grounded `TypedClaimExt` Theorems (`S1-01` + `S1-07`) -/

section ExtendedGrounding

/-- Soundness extraction for `IxCC.Correct.groundCheckExt` exposing the concrete key map
`Correct.keyMap k.rd`, closure `Correct.closureOfExt src root extraSeeds`, and all six
decidable grounding checks on `selEnv`. -/
theorem groundCheckExt_spec {k : Src.KernelFront.Kernel} {src : Src.Program}
    {ann : Src.Relevance.Ann} {sch : Correct.ExtSchemaP}
    {args : List Correct.FoTyExtP} {res : Correct.FoTyExtP} {target : Ixon.Address}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    (h : Correct.groundCheckExt k src ann sch args res target extraSeeds = .ok sig) :
    sig = (args, res) ∧
    ∃ root : Src.CId,
      let κ := Correct.keyMap k.rd
      let Sl := Correct.closureOfExt src root extraSeeds
      let lpsOf := Correct.lpsMap k.acc.env κ
      let env' := Grounding.selEnv src k.acc.env κ Sl
      let Inst := (Grounding.instWalk src [root] Correct.instFuel).getD []
      src.roots.head? = some (target, root) ∧
      Correct.keyOf k.acc target = some (κ root) ∧
      Grounding.rootCheckExt src env' sch.toGrounding κ Sl ann root
        (args.map Correct.FoTyExtP.toGrounding) res.toGrounding = true ∧
      Grounding.groundCheckWPP src env' κ lpsOf ann Sl = true ∧
      Grounding.noCanonAB src env' κ Sl = true ∧
      Grounding.litDefsB env' = true ∧
      Grounding.instCheckB src env' κ lpsOf [root] Inst = true ∧
      Grounding.headRegimeSB src env' κ lpsOf ann Sl = true := by
  unfold Correct.groundCheckExt at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i _ hok
        simp only [Except.ok.injEq] at h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := Correct.groundOkExtProdB_sound hok
        subst h7
        rw [Correct.rootCheckExtPB_eq] at h1
        refine ⟨h.symm, root, rfl, ?_, h1, h2, h3, h4, h5, h6⟩
        rw [Correct.keyOf_eq]
        exact h8
      · cases h
    · cases h

private theorem foArgsExtB_nats (p : Src.Program) (sch : Grounding.ExtSchema)
    (κ : Src.CId → Grounding.KKey) :
    ∀ ns : List Nat,
      Grounding.foArgsExtB p sch κ (List.replicate ns.length Grounding.FoTyExt.nat)
        (ns.map Src.Value.lit) (ns.map fun n => (Grounding.litE n : Grounding.KExpr)) = true
  | [] => rfl
  | n :: ns => by
    simp only [List.length_cons, List.replicate_succ, List.map_cons, Grounding.foArgsExtB,
      Grounding.foValExtB, decide_true, Bool.true_and]
    exact foArgsExtB_nats p sch κ ns

private theorem extArgsSlotsOk_nats (sch : Grounding.ExtSchema) (κ : Src.CId → Grounding.KKey) :
    ∀ ns : List Nat,
      Grounding.ExtArgsSlotsOk sch κ (List.replicate ns.length Grounding.FoTyExt.nat)
        (ns.map Src.Value.lit)
  | [] => trivial
  | _ :: ns => ⟨by simp [Grounding.ExtValSlotsOk], extArgsSlotsOk_nats sch κ ns⟩

private theorem extArgCtorOk_nats {p : Src.Program} {env : Grounding.KEnv}
    {sch : Grounding.ExtSchema} {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {S : Src.CId → Prop} {Ok' : Src.CId → Src.Levels → Prop} {n : Nat} :
    ∀ t ∈ List.replicate n Grounding.FoTyExt.nat,
      Grounding.ExtArgCtorOk p env sch κ lpsOf S Ok' t := by
  intro t ht
  rw [List.mem_replicate] at ht
  rw [ht.2]
  trivial

/-- Every `Correct.groundCheckExt`-accepted root applied to `Nat` literals denotes in EVERY
`Ix.Kernel.Model V k.acc.env`. -/
theorem groundCheckExt_app_denotes {V : Type w} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Src.Program} {ann : Src.Relevance.Ann}
    {sch : Correct.ExtSchemaP} {ns : List Nat} {res : Correct.FoTyExtP}
    {target : Ixon.Address} {root : Src.CId} {extraSeeds : List Src.CId}
    {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    (hg : Correct.groundCheckExt k src ann sch (List.replicate ns.length .nat) res target
      extraSeeds = .ok sig)
    (hroot : src.roots.head? = some (target, root))
    (M : Ix.Kernel.Model V k.acc.env) (φ : Ix.Kernel.LevelParam → Nat)
    (ρ : Ix.Kernel.BVarIdx → V) :
    ∃ X, Ix.Kernel.Denotes M.cval k.acc.env φ ρ
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun n => (Grounding.litE n : Grounding.KExpr))) X := by
  obtain ⟨-, root', hroot', -, hrc, hchk, -, -, -, -⟩ := groundCheckExt_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hS := Grounding.selRetype_selEnv src k.acc.env (Correct.keyMap k.rd)
    (Correct.closureOfExt src root' extraSeeds)
  obtain ⟨M', hc⟩ := Grounding.model_selRetype M hS
  have hden := Grounding.denotes_selRetype hS M.cval φ
  have hG := Grounding.groundFactsWP_of_check (Grounding.groundCheckWP_of_WPP hchk)
  have hF0 := Grounding.natFacts M' hG.natBasis φ
  have hR := Grounding.rootFactsExt_of_check hrc
  obtain ⟨ci, hfr, hlr, -⟩ := hR.stored
  have hd : Ix.Kernel.Denotes M'.cval
      (Grounding.selEnv src k.acc.env (Correct.keyMap k.rd)
        (Correct.closureOfExt src root' extraSeeds)) φ ρ
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root') [])
        (ns.map fun n => (Grounding.litE n : Grounding.KExpr)))
      ((ns.map (Grounding.litSet M' φ)).foldl Ix.Kernel.SetTheory.app
        (M'.cval (Correct.keyMap k.rd root') φ)) :=
    (Grounding.den_mkAppN _).mpr
      ⟨_, _, (Grounding.den_const0 hfr hlr).mpr rfl, Correct.denotesList_lits M' hF0 ρ ns, rfl⟩
  rw [hc, hden] at hd
  exact ⟨_, hd⟩

/-- **Unified `SameDenotation` lift of `RootCheckExt.rootSoundExt_of_check` / `Correct.groundCheckExt`**
for any `FoTyExtP` return type when `Src.run` returns `v` matching `foValExtB ... v eo = true`. -/
theorem grounded_ext_sameDenotation {k : Src.KernelFront.Kernel} {src : Src.Program}
    {ann : Src.Relevance.Ann} {sch : Correct.ExtSchemaP} {ns : List Nat}
    {res : Correct.FoTyExtP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    (hg : Correct.groundCheckExt k src ann sch (List.replicate ns.length .nat) res target
      extraSeeds = .ok sig)
    (hroot : src.roots.head? = some (target, root))
    (hResC : Grounding.ExtResCanon src
      (Grounding.selEnv src k.acc.env (Correct.keyMap k.rd)
        (Correct.closureOfExt src root extraSeeds))
      sch.toGrounding (Correct.keyMap k.rd)
      (Correct.lpsMap k.acc.env (Correct.keyMap k.rd))
      (· ∈ Correct.closureOfExt src root extraSeeds) res.toGrounding)
    {fuel : Nat} {v : Src.Value} {eo : Grounding.KExpr}
    (hrun : Src.run src fuel root (ns.map Src.Value.lit) = .ok v)
    (hO : Grounding.foValExtB src sch.toGrounding (Correct.keyMap k.rd) res.toGrounding v eo = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        (ns.map fun n => (Grounding.litE n : Grounding.KExpr)))
      eo := by
  obtain ⟨-, root', hroot', -, hrc, hchk, hnc, hld, hinst, hhr⟩ := groundCheckExt_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hmapNat : (List.replicate ns.length Correct.FoTyExtP.nat).map Correct.FoTyExtP.toGrounding =
      List.replicate ns.length Grounding.FoTyExt.nat := by
    simp [Correct.FoTyExtP.toGrounding]
  rw [hmapNat] at hrc
  intro V _ M φ ρ
  obtain ⟨X, hX⟩ := groundCheckExt_app_denotes hg hroot M φ ρ
  refine ⟨X, hX, Grounding.rootSoundExt_of_check (M := M) hchk hnc hld hinst hhr hrc
    extArgCtorOk_nats hResC (foArgsExtB_nats src sch.toGrounding (Correct.keyMap k.rd) ns)
    (extArgsSlotsOk_nats sch.toGrounding (Correct.keyMap k.rd) ns) hrun hO φ ρ X hX⟩

/-- Helper: extract the `RelV` relation and model facts on `selEnv` directly from
`Correct.groundCheckExt` + `Src.run` on `Nat` literal inputs (used for `Word`, `ByteList`, and
`ByteArray` outputs whose `Src.Value` has canonical `asWord?` / `asList?` / `asArray?` structure
with arbitrary proof/type slots). -/
private theorem groundCheckExt_natArgs_relV {V : Type w} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Src.Program} {ann : Src.Relevance.Ann}
    {sch : Correct.ExtSchemaP} {ns : List Nat} {res : Correct.FoTyExtP}
    {target : Ixon.Address} {root : Src.CId} {extraSeeds : List Src.CId}
    {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    (hg : Correct.groundCheckExt k src ann sch (List.replicate ns.length .nat) res target
      extraSeeds = .ok sig)
    (hroot : src.roots.head? = some (target, root))
    {fuel : Nat} {v : Src.Value}
    (hrun : Src.run src fuel root (ns.map Src.Value.lit) = .ok v)
    (M : Ix.Kernel.Model V k.acc.env) (φ : Ix.Kernel.LevelParam → Nat)
    (ρ : Ix.Kernel.BVarIdx → V) :
    let κ := Correct.keyMap k.rd
    let Sl := Correct.closureOfExt src root extraSeeds
    let lpsOf := Correct.lpsMap k.acc.env κ
    let env' := Grounding.selEnv src k.acc.env κ Sl
    let Inst := (Grounding.instWalk src [root] Correct.instFuel).getD []
    ∃ (M' : Ix.Kernel.Model V env') (X Tres : V),
      M'.cval = M.cval ∧
      Grounding.LawsCore M' ∧
      Grounding.NatBasis env' ∧
      Grounding.ExtTypeStored src env' sch.toGrounding κ (· ∈ Sl) res.toGrounding ∧
      Ix.Kernel.Denotes M.cval k.acc.env φ ρ
        (Ix.Kernel.Expr.mkAppN (.const (κ root) [])
          (ns.map fun n => (Grounding.litE n : Grounding.KExpr))) X ∧
      Ix.Kernel.Denotes M'.cval env' φ ρ (res.toGrounding.kexpr sch.toGrounding κ) Tres ∧
      Ix.Kernel.SetTheory.Mem X Tres ∧
      Grounding.RelV M' src κ lpsOf (· ∈ Sl)
        (fun c ls => Grounding.Ok src ann c ls ∧ (c, ls) ∈ Inst) v X := by
  obtain ⟨-, root', hroot', -, hrc, hchk, hnc, hld, hinst, hhr⟩ := groundCheckExt_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hmapNat : (List.replicate ns.length Correct.FoTyExtP.nat).map Correct.FoTyExtP.toGrounding =
      List.replicate ns.length Grounding.FoTyExt.nat := by
    simp [Correct.FoTyExtP.toGrounding]
  rw [hmapNat] at hrc
  let κ := Correct.keyMap k.rd
  let Sl := Correct.closureOfExt src root' extraSeeds
  let lpsOf := Correct.lpsMap k.acc.env κ
  let env' := Grounding.selEnv src k.acc.env κ Sl
  let Inst := (Grounding.instWalk src [root'] Correct.instFuel).getD []
  have hS := Grounding.selRetype_selEnv src k.acc.env κ Sl
  obtain ⟨M', hc⟩ := Grounding.model_selRetype M hS
  have hden := Grounding.denotes_selRetype hS M.cval φ
  obtain ⟨hseeds, hI, hU⟩ := Grounding.instFacts_of_check hinst
  have hwp := Grounding.groundCheckWP_of_WPP hchk
  have hG := Grounding.groundFactsWP_of_check hwp
  have hC := Grounding.caseFactsReadP_of_checkWP hwp
  have hPU := Grounding.punitPropFacts_of_checkWPP hchk
  have hNC := Grounding.noCanonA_of_check hnc
  have hLD := Grounding.litDefs_of_check hld
  have hH := Grounding.headRegimeS_of_sansK (Grounding.sansK_of_checkWP hwp) hhr
  have hR := Grounding.rootFactsExt_of_check hrc
  have hLN := Grounding.lawsNoCanon_of_model M' hLD
  have hAllK := Grounding.allPK (Grounding.fundHypsK_of_instWPP hLN.core (.inr hNC.recs) hG
    (Grounding.sitesOk_of_headRegime M'.defn_value M'.graded hH) hI hU
    (Grounding.caseFires_of_instWP hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith
      hG.natBasis hC hNC hU)
    (Grounding.caseSubFires_of_instWPP hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith
      hC hNC hPU)
    (Grounding.wordFires_of_facts hLN.core M'.proj_law M'.graded hG.natBasis hG.faith.words)
    (Grounding.strFacts_of_noE9B (Grounding.noE9_of_sansK (Grounding.sansK_of_checkWP hwp))))
  obtain ⟨X, hX⟩ := groundCheckExt_app_denotes hg hroot M φ ρ
  have hX' : Ix.Kernel.Denotes M'.cval env' φ ρ
      (Ix.Kernel.Expr.mkAppN (.const (κ root') [])
        (ns.map fun n => (Grounding.litE n : Grounding.KExpr))) X := by
    rw [hc, hden]; exact hX
  obtain ⟨ci, hfr, hlr, htr⟩ := hR.stored
  rw [Src.run_eq] at hrun
  obtain ⟨fVal, hfVal, happ⟩ := Sem.Result.bind_eq_ok_iff.mp hrun
  obtain ⟨ci2, hf2, hlps⟩ := hG.faith.stored root' hR.mem
  rw [hfr] at hf2
  cases hf2
  have hlv : Grounding.LvAt φ (lpsOf root') [] := by
    dsimp only [lpsOf]
    rw [← hlps, hlr]; intro i q h; simp at h
  have hrelf := (hAllK fuel).evalConst [] root' fVal φ hfVal hR.mem
    ⟨hR.ok, hseeds root' (List.mem_singleton_self _)⟩ hlv
  obtain ⟨F, Es, hFd, hEs, rfl⟩ := (Grounding.den_mkAppN _).mp hX'
  obtain rfl : F = M'.cval (κ root') φ := (Grounding.den_const0 hfr hlr).mp hFd
  have hF0 := Grounding.natFacts M' hG.natBasis φ
  have hargs : ∀ {ms : List Nat} {Ys : List V},
      Ix.Kernel.DenotesList M'.cval env' φ ρ
        (ms.map fun n => (Grounding.litE n : Grounding.KExpr)) Ys →
      Grounding.RelSlots M' src κ lpsOf (· ∈ Sl)
        (fun c ls => Grounding.Ok src ann c ls ∧ (c, ls) ∈ Inst)
        ((ms.map Src.Value.lit).map .val) Ys ∧
        ∀ (E : Ix.Kernel.BVarIdx → V), Ix.Kernel.Fits M'.cval env' φ E
          (Grounding.piTele ((List.replicate ms.length Grounding.FoTyExt.nat).map fun t =>
            (t.kexpr sch.toGrounding κ, { pw := Ix.Kernel.PropWhen.never }))
            (res.toGrounding.kexpr sch.toGrounding κ)) Ys
          (Grounding.pushAll Ys E) (res.toGrounding.kexpr sch.toGrounding κ) := by
    intro ms
    induction ms with
    | nil =>
      intro Ys hYs
      cases hYs
      exact ⟨.nil, fun E => by rw [Grounding.pushAll_nil]; exact .nil⟩
    | cons m rest ih =>
      intro Ys hYs
      cases hYs with
      | @cons _ _ Y Ys' hY hYs' =>
        obtain ⟨ih1, ih2⟩ := ih hYs'
        have hYeq : Y = Grounding.litSet M' φ m := (Grounding.lit_den M' hF0 ρ m Y).mp hY
        subst hYeq
        refine ⟨.cons (.val (Grounding.relV_lit_intro hG.natBasis φ m)) ih1, fun E => ?_⟩
        have h2 := ih2 (Ix.Kernel.push (Grounding.litSet M' φ m) E)
        rw [← Grounding.pushAll_cons] at h2
        exact .cons ((hF0.natD E _).mpr rfl) (Grounding.lit_mem M' hF0 m) (by simpa using h2)
  obtain ⟨hrelEs, hfitEs⟩ := hargs hEs
  obtain ⟨TT, hTT, hmem⟩ := Grounding.mem_key M' hfr φ ρ
  rw [htr] at hTT
  have hchain : Grounding.AppChain (M'.cval (κ root') φ) Es :=
    Grounding.appChain_of_fits _ _ hTT hmem (hfitEs ρ) (by
      have := Ix.Kernel.DenotesList.length_eq hEs
      simp at this ⊢; omega) (fun b hb => by
        simp only [List.mem_map] at hb
        obtain ⟨_, _, rfl⟩ := hb
        rw [Grounding.regime_never]
        decide)
  have hrelv := (hAllK fuel).applyAll fVal ((ns.map Src.Value.lit).map .val) v _ Es
    happ hrelf hrelEs hchain
  obtain ⟨Tres, hTresD, hXmem⟩ := Grounding.fits_app_mem (hfitEs ρ) hTT hmem
  obtain ⟨Tres0, hTres0D, _⟩ := Grounding.foTyExt_denotes M' hLN.core.cval_params φ hR.resType
  obtain rfl : Tres = Tres0 := Ix.Kernel.Denotes_functional hTresD (hTres0D (Grounding.pushAll Es ρ))
  exact ⟨M', _, Tres, hc, hLN.core, hG.natBasis, hR.resType, hX, hTres0D ρ, hXmem, hrelv⟩

/-! ### Decidable Extended Shape & Erasure Checks and Canonical Value Inversion -/

/-- Decidable check that constructor `c` at levels `ls` is NOT unboxed by erasure
(`I.unbox? ind q = none`) and does not take erasure's native-array branch (it is not the pinned
`Array.mk` when the unfolding table lowers arrays natively, `Lam.Erase.Input.hasArray`), so that
erasure keeps it as a constructor. -/
def ctorNoUnboxB (src : Src.Program) (checked : Src.Relevance.Checked)
    (c : Src.CId) (ls : Src.Levels) : Bool :=
  let I := Lam.Erase.Input.ofProgram src checked
  match I.decl? c with
  | some (.ctor _ _ ind _ _ _ _) =>
    (I.unbox? ind (Src.Profile.normalize (Src.profileOf ls) (I.lvls c))).isNone &&
      decide (I.hasArray = true → I.known.arrayMk ≠ some c)
  | _ => false

/-- Canonical fixed-width word shape check at root `r` on `n` `Nat` arguments (`S1-07`). -/
def checkShapeCanonWord (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat)
    (w : Src.Width) : Bool :=
  SrcShape.certOk src cert &&
    SrcShape.structRootOk src cert r (List.replicate n .nat) (.word w)

/-- Canonical `Prod Nat Nat` (`NatTuple`) shape check at root `r` on `n` `Nat` arguments (`S1-07`). -/
def checkShapeCanonPairNat (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat)
    (dPair : Nat) (pairMkCtor : Src.CId) : Bool :=
  SrcShape.certOk src cert &&
    SrcShape.structRootOk src cert r (List.replicate n .nat) (.data dPair) &&
    match cert.datas[dPair]? with
    | some D =>
      decide (D.ctors = [(pairMkCtor, [.nat, .nat])]) &&
      decide (D.params.length = 2) &&
      decide (D.ls = [0, 0])
    | none => false

/-- Canonical `Option Nat` shape check at root `r` on `n` `Nat` arguments (`S1-07`). -/
def checkShapeCanonOptionNat (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat)
    (dOpt : Nat) (noneCtor someCtor : Src.CId) : Bool :=
  SrcShape.certOk src cert &&
    SrcShape.structRootOk src cert r (List.replicate n .nat) (.data dOpt) &&
    match cert.datas[dOpt]? with
    | some D =>
      decide (D.ctors = [(noneCtor, []), (someCtor, [.nat])]) &&
      decide (D.params.length = 1) &&
      decide (D.ls = [0])
    | none => false

/-- Canonical `List UInt8` shape check at root `r` on `n` `Nat` arguments (`S1-07`). -/
def checkShapeCanonByteList (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat)
    (dList : Nat) (nilCtor consCtor : Src.CId) : Bool :=
  SrcShape.certOk src cert &&
    SrcShape.structRootOk src cert r (List.replicate n .nat) (.data dList) &&
    match cert.datas[dList]? with
    | some D =>
      decide (D.ctors = [(nilCtor, []), (consCtor, [.word .w8, .data dList])]) &&
      decide (D.params.length = 1) &&
      decide (D.ls = [0])
    | none => false

/-- Canonical `ByteArray` shape check at root `r` on `n` `Nat` arguments (`S1-07`). -/
def checkShapeCanonByteArray (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat)
    (dBA dArr dList : Nat) (baMkCtor arrMkCtor nilCtor consCtor : Src.CId) : Bool :=
  SrcShape.certOk src cert &&
    SrcShape.structRootOk src cert r (List.replicate n .nat) (.data dBA) &&
    (match cert.datas[dBA]? with
     | some D =>
       decide (D.ctors = [(baMkCtor, [.data dArr])]) &&
       decide (D.params.length = 0) &&
       decide (D.ls = [])
     | none => false) &&
    (match cert.datas[dArr]? with
     | some D =>
       decide (D.ctors = [(arrMkCtor, [.data dList])]) &&
       decide (D.params.length = 1) &&
       decide (D.ls = [0])
     | none => false) &&
    (match cert.datas[dList]? with
     | some D =>
       decide (D.ctors = [(nilCtor, []), (consCtor, [.word .w8, .data dList])]) &&
       decide (D.params.length = 1) &&
       decide (D.ls = [0])
     | none => false)

private theorem checkShape_of_structRootOk {src : Src.Program} {cert : SrcShape.Cert}
    {r n : Nat} {retTy : Shape.Shape}
    (hcert : SrcShape.certOk src cert = true)
    (hstruct : SrcShape.structRootOk src cert r (List.replicate n .nat) retTy = true) :
    checkShape src cert r n = true := by
  unfold checkShape
  simp only [hcert, Bool.true_and]
  unfold SrcShape.structRootOk at hstruct
  cases hr : src.roots[r]? with
  | none => rw [hr] at hstruct; simp at hstruct
  | some ac =>
    rw [hr] at hstruct
    simp only [decide_eq_true_eq] at hstruct
    refine List.any_eq_true.mpr
      ⟨(ac.2, ([] : Src.Levels), Shape.arrows (List.replicate n .nat) retTy), hstruct, ?_⟩
    simp [resultAfter_arrows_nat]

private theorem valOk_irr_inv {p : Src.Program} {sig : SrcShape.Sig} {v : Src.Value}
    (h : SrcShape.ValOk p sig v .irr) :
    ∃ t ρ ls, v = .irr t ρ ls := by
  cases h with
  | irr => exact ⟨_, _, _, rfl⟩
  | pap _ _ _ _ _ rest _ _ _ _ _ hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons _ _ => simp [Shape.arrows] at hσ

/-- Canonical forms at a data entry: a constructor of the entry, or a string literal whose
constructor form (E9) is one, which has no parameter and two fields. -/
private theorem valOk_data_inv_full {p : Src.Program} {sig : SrcShape.Sig} {d : Nat} {v : Src.Value}
    (h : SrcShape.ValOk p sig v (.data d)) :
    ∃ (c : Src.CId) (ls : Src.Levels) (ps : List Src.Slot) (fs : List Src.Value)
      (D : SrcShape.DataDecl) (j : Nat) (fl : List Shape.Shape),
      (v = .con c ls ps fs ∨ (∃ t, v = .str t) ∧ ps = [] ∧ fs.length = 2) ∧
      sig.datas d = some D ∧
      D.ctors[j]? = some (c, fl) ∧ ps.length = D.params.length ∧ ls = D.ls ∧
      SrcShape.ValsOk p sig fs fl := by
  obtain ⟨c, ls, ps, fs, D, j, fl, hv, hD, hc, hps, hls, hfs⟩ := h.data_inv_all
  refine ⟨c, ls, ps, fs, D, j, fl, ?_, hD, hc, hps, hls, hfs⟩
  rcases SrcShape.ctorForm_eq_con hv with hv | ⟨t, rfl, ht⟩
  · exact .inl hv
  · obtain ⟨-, -, hps0, hfs2⟩ := SrcShape.strExpand?_form ht
    exact .inr ⟨⟨t, rfl⟩, hps0, hfs2⟩

private theorem obsOf_con_one_nat_eq {I : Lam.Erase.Input} {c : Src.CId} {ls : Src.Levels}
    {ps : List Src.Slot} {v1 : Src.Value} {m : Nat}
    (hobs : Correct.obsOf I (.con c ls ps [v1]) = some (.nat m)) :
    Correct.obsOf I v1 = some (.nat m) := by
  unfold Correct.obsOf at hobs ⊢
  rw [Lam.Erase.Proof.eraseVal_con] at hobs
  cases hd : I.decl? c with
  | none => simp [hd] at hobs
  | some d =>
    rw [hd] at hobs
    cases d with
    | quot kind _ _ =>
      cases kind with
      | ctor => exact hobs
      | _ => simp at hobs
    | ctor _ _ ind _ _ _ _ =>
      dsimp only at hobs
      cases hu : I.unbox? ind (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) with
      | none =>
        rw [hu] at hobs
        dsimp only at hobs
        split at hobs
        · -- A natively lowered `Array.mk` value erases to `.con .arr _`, which `obsV`
          -- observes as an array, never as a number.
          revert hobs
          split
          · split
            · cases Lam.Erase.eraseNth I 0 [v1] with
              | none => simp
              | some l =>
                intro h
                simp [Option.bind_eq_some_iff, Option.map_eq_some_iff, Lam.Erase.Proof.obsV] at h
            · simp
          · simp
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hobs
          obtain ⟨_, ⟨vs, _, rfl⟩, hobsV⟩ := hobs
          simp only [Lam.Erase.Proof.obsV, Lam.Erase.Input.ctorKey] at hobsV
          cases h : Lam.Erase.Proof.obsList vs <;> simp [h] at hobsV
      | some j =>
        rw [hu] at hobs
        dsimp only at hobs
        cases j with
        | zero => exact hobs
        | succ _ => simp [Lam.Erase.eraseNth_eq_nil, Lam.Erase.eraseNth_eq_succ] at hobs
    | _ => simp at hobs

private theorem obsOf_con_lit_irr_nat_eq {I : Lam.Erase.Input} {c : Src.CId} {ls : Src.Levels}
    {ps : List Src.Slot} {n m : Nat} {t : Option Src.Term} {ρ : List Src.Slot} {ls' : Src.Levels}
    (hobs : Correct.obsOf I (.con c ls ps [.lit n, .irr t ρ ls']) = some (.nat m)) :
    n = m := by
  unfold Correct.obsOf at hobs
  rw [Lam.Erase.Proof.eraseVal_con] at hobs
  cases hd : I.decl? c with
  | none => simp [hd] at hobs
  | some d =>
    rw [hd] at hobs
    cases d with
    | quot kind _ _ =>
      cases kind with
      | ctor =>
        simp only [Lam.Erase.eraseNth_eq_zero, Lam.Erase.eraseVal_eq_lit, Option.bind_some,
          Lam.Erase.Proof.obsV, Option.some.injEq, Sem.Obs.nat.injEq] at hobs
        exact hobs
      | _ => simp at hobs
    | ctor _ _ ind _ _ _ _ =>
      dsimp only at hobs
      cases hu : I.unbox? ind (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) with
      | none =>
        rw [hu] at hobs
        dsimp only at hobs
        -- The native-array branch erases a two-field value to `none`.
        split at hobs
        · simp at hobs
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hobs
          obtain ⟨_, ⟨vs, _, rfl⟩, hobsV⟩ := hobs
          simp only [Lam.Erase.Proof.obsV, Lam.Erase.Input.ctorKey] at hobsV
          cases h : Lam.Erase.Proof.obsList vs <;> simp [h] at hobsV
      | some j =>
        rw [hu] at hobs
        dsimp only at hobs
        cases j with
        | zero =>
          simp only [Lam.Erase.eraseNth_eq_zero, Lam.Erase.eraseVal_eq_lit, Option.bind_some,
            Lam.Erase.Proof.obsV, Option.some.injEq, Sem.Obs.nat.injEq] at hobs
          exact hobs
        | succ j' =>
          cases j' with
          | zero =>
            simp [Lam.Erase.eraseNth_eq_zero, Lam.Erase.eraseNth_eq_succ, Lam.Erase.eraseVal_eq_irr, Lam.Erase.Proof.obsV] at hobs
          | succ _ =>
            simp [Lam.Erase.eraseNth_eq_nil, Lam.Erase.eraseNth_eq_succ] at hobs
    | _ => simp at hobs

/-- **Canonical word extraction**: from `SrcShape.certOk`, `ValOk (.word w)`, and
`Correct.obsOf I v = some (.nat m)`, proves `src.asWord? w v = some m` with ZERO extra
unboxing hypotheses! -/
private theorem asWord?_eq_of_valOk_obs {src : Src.Program} {checked : Src.Relevance.Checked}
    {cert : SrcShape.Cert} {w : Src.Width} {v : Src.Value} {m : Nat}
    (hcert : SrcShape.certOk src cert = true)
    (hv : SrcShape.ValOk src cert.sig v (.word w))
    (hobs : Correct.obsOf (Lam.Erase.Input.ofProgram src checked) v = some (.nat m)) :
    src.asWord? w v = some m ∧ m < w.size := by
  obtain ⟨n, d, hasW, hsw, hvd⟩ := hv.word_inv
  have hcert' := hcert
  unfold SrcShape.certOk at hcert'
  simp only [Bool.and_eq_true] at hcert'
  have hsw' : (cert.words.lookup w).map (·.1) = some d := hsw
  cases hlu : cert.words.lookup w with
  | none => simp [hlu] at hsw'
  | some e =>
    obtain ⟨d', dB, dF⟩ := e
    simp only [hlu, Option.map_some, Option.some.injEq] at hsw'
    subst hsw'
    have hwe : SrcShape.wordEntryOk src cert (w, d', dB, dF) = true :=
      List.all_eq_true.mp hcert'.1.2 _ (SrcShape.mem_of_lookup _ _ _ hlu)
    unfold SrcShape.wordEntryOk at hwe
    cases hc : src.wordCtor? w with
    | none => simp [hc] at hwe
    | some c =>
    cases hb : src.known.bitVecOfFin with
    | none => simp [hc, hb] at hwe
    | some bv =>
    cases hf : src.known.finMk with
    | none => simp [hc, hb, hf] at hwe
    | some fin =>
    cases hD : cert.datas[d']? with
    | none => simp [hc, hb, hf, hD] at hwe
    | some D =>
    cases hDB : cert.datas[dB]? with
    | none => simp [hc, hb, hf, hD, hDB] at hwe
    | some DB =>
    cases hDF : cert.datas[dF]? with
    | none => simp [hc, hb, hf, hD, hDB, hDF] at hwe
    | some DF =>
    simp only [hc, hb, hf, hD, hDB, hDF, Bool.and_eq_true, decide_eq_true_eq] at hwe
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hct, hp⟩, -⟩, hbt⟩, hpb⟩, -⟩, hft⟩, hpf⟩, -⟩ := hwe
    obtain ⟨ls1, ps1, fs1, hcf1, hps1, hfs1⟩ := SrcShape.valOk_single hD hct hvd
    obtain ⟨u, rfl, hu⟩ := hfs1.one_inv
    obtain rfl := SrcShape.con_of_ctorForm hcf1 (by simp)
    obtain ⟨ls2, ps2, fs2, hcf2, hps2, hfs2⟩ := SrcShape.valOk_single hDB hbt hu
    obtain ⟨x, rfl, hx⟩ := hfs2.one_inv
    obtain rfl := SrcShape.con_of_ctorForm hcf2 (by simp)
    obtain ⟨ls3, ps3, fs3, hcf3, hps3, hfs3⟩ := SrcShape.valOk_single hDF hft hx
    obtain rfl := SrcShape.con_of_ctorForm hcf3 fun h => by
      rw [h.1, hpf] at hps3; simp at hps3
    obtain ⟨a, pf, rfl, ha, hpfOk⟩ := hfs3.two_inv
    obtain ⟨n', rfl, hn'⟩ := ha.natLt_inv
    obtain ⟨t, ρ, lsI, rfl⟩ := valOk_irr_inv hpfOk
    have hobs1 := obsOf_con_one_nat_eq hobs
    have hobs2 := obsOf_con_one_nat_eq hobs1
    have hnm : n' = m := obsOf_con_lit_irr_nat_eq hobs2
    subst hnm
    rw [hp] at hps1; rw [hpb] at hps2; rw [hpf] at hps3
    cases ps1 with
    | cons _ _ => simp at hps1
    | nil =>
    cases ps2 with
    | nil => simp at hps2
    | cons _ t2 =>
      cases t2 with
      | cons _ _ => simp at hps2
      | nil =>
      cases ps3 with
      | nil => simp at hps3
      | cons _ t3 =>
        cases t3 with
        | cons _ _ => simp at hps3
        | nil =>
          exact ⟨by simp [Src.Program.asWord?, hc, hb, hf, hn'], hn'⟩

private theorem obsOf_con_noUnbox {src : Src.Program} {checked : Src.Relevance.Checked}
    {c : Src.CId} {ls : Src.Levels} {ps : List Src.Slot} {fs : List Src.Value}
    (hnu : ctorNoUnboxB src checked c ls = true) :
    let I := Lam.Erase.Input.ofProgram src checked
    Correct.obsOf I (.con c ls ps fs) =
      ((Lam.Erase.eraseKept I c (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) 0 fs).map
        (.con (I.ctorKey c))).bind Lam.Erase.Proof.obsV := by
  intro I
  unfold ctorNoUnboxB at hnu
  change (match I.decl? c with
    | some (.ctor _ _ ind _ _ _ _) =>
      (I.unbox? ind (Src.Profile.normalize (Src.profileOf ls) (I.lvls c))).isNone &&
        decide (I.hasArray = true → I.known.arrayMk ≠ some c)
    | _ => false) = true at hnu
  cases hd : I.decl? c with
  | none => simp [hd] at hnu
  | some d =>
    cases d with
    | ctor _ _ ind _ _ _ _ =>
      simp only [hd, Bool.and_eq_true, Option.isNone_iff_eq_none] at hnu
      obtain ⟨hnu, hArr⟩ := hnu
      have hna := of_decide_eq_true hArr
      have hf : (I.hasArray && I.known.arrayMk == some c) = false := by
        cases ha : I.hasArray with
        | false => rfl
        | true =>
          cases heq : (I.known.arrayMk == some c) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.1 heq) (hna ha)
      unfold Correct.obsOf
      rw [Lam.Erase.Proof.eraseVal_con, hd]
      dsimp only
      rw [hnu]
      dsimp only
      rw [hf]
      rfl
    | _ => simp [hd] at hnu

private theorem eraseKept_two_obs {I : Lam.Erase.Input} {c cid : Src.CId} {q : Src.Profile}
    {v1 v2 : Src.Value} {o1 o2 : Sem.Obs}
    (h : ((Lam.Erase.eraseKept I c q 0 [v1, v2]).map (.con (I.ctorKey c))).bind
      Lam.Erase.Proof.obsV = some (.ctor cid [o1, o2])) :
    I.alias c = cid ∧ Correct.obsOf I v1 = some o1 ∧ Correct.obsOf I v2 = some o2 := by
  rw [Lam.Erase.eraseKept_eq_cons] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨w, ⟨vs, hkept, rfl⟩, hobsV⟩ := h
  simp only [Lam.Erase.Proof.obsV, Option.map_eq_some_iff,
    Sem.Obs.ctor.injEq, Lam.Erase.Input.ctorKey] at hobsV
  obtain ⟨os, hos, hc⟩ := hobsV
  obtain ⟨hcid, hosEq⟩ := hc
  subst hosEq
  dsimp only [Lam.Erase.eraseKept_eq_nil, Lam.Erase.eraseKept_eq_cons, pure, Option.pure_def, bind, Option.bind_some] at hkept
  split at hkept
  · cases he2 : Lam.Erase.eraseVal I v2 with
    | none => simp [he2] at hkept
    | some e2 =>
      simp only [he2, Option.bind_some] at hkept
      split at hkept
      · cases he1 : Lam.Erase.eraseVal I v1 with
        | none => simp [he1] at hkept
        | some e1 =>
          simp only [he1, Option.bind_some, Option.some.injEq] at hkept
          obtain ⟨_, rfl, rfl⟩ := hkept
          simp only [Lam.Erase.Proof.obsList] at hos
          cases ho1 : Lam.Erase.Proof.obsV e1 <;> cases ho2 : Lam.Erase.Proof.obsV e2 <;>
            simp [ho1, ho2] at hos
          obtain ⟨rfl, rfl⟩ := hos
          exact ⟨hcid, by simp [Correct.obsOf, he1, ho1], by simp [Correct.obsOf, he2, ho2]⟩
      · simp only [Option.some.injEq] at hkept
        obtain ⟨_, rfl, rfl⟩ := hkept
        simp only [Lam.Erase.Proof.obsList] at hos
        cases ho2 : Lam.Erase.Proof.obsV e2 <;> simp [ho2] at hos
  · split at hkept
    · cases he1 : Lam.Erase.eraseVal I v1 with
      | none => simp [he1] at hkept
      | some e1 =>
        simp only [he1, Option.bind_some, Option.some.injEq] at hkept
        obtain ⟨_, rfl, rfl⟩ := hkept
        simp only [Lam.Erase.Proof.obsList] at hos
        cases ho1 : Lam.Erase.Proof.obsV e1 <;> simp [ho1] at hos
    · simp only [Option.some.injEq] at hkept
      obtain ⟨_, rfl, rfl⟩ := hkept
      simp [Lam.Erase.Proof.obsList] at hos

private theorem eraseKept_one_obs {I : Lam.Erase.Input} {c cid : Src.CId} {q : Src.Profile}
    {v1 : Src.Value} {o1 : Sem.Obs}
    (h : ((Lam.Erase.eraseKept I c q 0 [v1]).map (.con (I.ctorKey c))).bind
      Lam.Erase.Proof.obsV = some (.ctor cid [o1])) :
    I.alias c = cid ∧ Correct.obsOf I v1 = some o1 := by
  rw [Lam.Erase.eraseKept_eq_cons] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨w, ⟨vs, hkept, rfl⟩, hobsV⟩ := h
  simp only [Lam.Erase.Proof.obsV, Option.map_eq_some_iff,
    Sem.Obs.ctor.injEq, Lam.Erase.Input.ctorKey] at hobsV
  obtain ⟨os, hos, hcid, hosEq⟩ := hobsV
  subst hosEq
  dsimp only [Lam.Erase.eraseKept_eq_nil, Lam.Erase.eraseKept_eq_cons, pure, Option.pure_def, bind, Option.bind_some] at hkept
  split at hkept
  · cases he1 : Lam.Erase.eraseVal I v1 with
    | none => simp [he1] at hkept
    | some e1 =>
      simp only [he1, Option.bind_some, Option.some.injEq] at hkept
      obtain ⟨_, rfl, rfl⟩ := hkept
      simp only [Lam.Erase.Proof.obsList] at hos
      cases ho1 : Lam.Erase.Proof.obsV e1 <;> simp [ho1] at hos
      subst hos
      exact ⟨hcid, by simp [Correct.obsOf, he1, ho1]⟩
  · simp only [Option.some.injEq] at hkept
    obtain ⟨_, rfl, rfl⟩ := hkept
    simp [Lam.Erase.Proof.obsList] at hos

private theorem obsOf_con_lits2_eq {I : Lam.Erase.Input} {c cid : Src.CId} {ls : Src.Levels}
    {ps : List Src.Slot} {n1 n2 m1 m2 : Nat}
    (hobs : Correct.obsOf I (.con c ls ps [.lit n1, .lit n2]) = some (.ctor cid [.nat m1, .nat m2])) :
    n1 = m1 ∧ n2 = m2 := by
  unfold Correct.obsOf at hobs
  rw [Lam.Erase.Proof.eraseVal_con] at hobs
  cases hd : I.decl? c with
  | none => simp [hd] at hobs
  | some d =>
    rw [hd] at hobs
    cases d with
    | quot kind _ _ =>
      cases kind with
      | ctor => simp [Lam.Erase.eraseNth_eq_zero, Lam.Erase.eraseVal_eq_lit, Lam.Erase.Proof.obsV] at hobs
      | _ => simp at hobs
    | ctor _ _ ind _ _ _ _ =>
      dsimp only at hobs
      cases hu : I.unbox? ind (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) with
      | some j =>
        rw [hu] at hobs
        dsimp only at hobs
        cases j with
        | zero => simp [Lam.Erase.eraseNth_eq_zero, Lam.Erase.eraseVal_eq_lit, Lam.Erase.Proof.obsV] at hobs
        | succ j' =>
          cases j' with
          | zero => simp [Lam.Erase.eraseNth_eq_zero, Lam.Erase.eraseNth_eq_succ, Lam.Erase.eraseVal_eq_lit, Lam.Erase.Proof.obsV] at hobs
          | succ _ => simp [Lam.Erase.eraseNth_eq_nil, Lam.Erase.eraseNth_eq_succ] at hobs
      | none =>
        rw [hu] at hobs
        dsimp only at hobs
        -- The native-array branch erases a two-field value to `none`.
        split at hobs
        · simp at hobs
        obtain ⟨-, h1, h2⟩ := eraseKept_two_obs hobs
        simp only [Correct.obsOf, Lam.Erase.eraseVal_eq_lit, Option.bind_some, Lam.Erase.Proof.obsV,
          Option.some.injEq, Sem.Obs.nat.injEq] at h1 h2
        exact ⟨h1, h2⟩
    | _ => simp at hobs

private theorem obsOf_con_lit1_ctor_eq {I : Lam.Erase.Input} {c cid : Src.CId} {ls : Src.Levels}
    {ps : List Src.Slot} {n : Nat} {os : List Sem.Obs}
    (hobs : Correct.obsOf I (.con c ls ps [.lit n]) = some (.ctor cid os)) :
    I.alias c = cid ∧ (os = [] ∨ os = [.nat n]) := by
  unfold Correct.obsOf at hobs
  rw [Lam.Erase.Proof.eraseVal_con] at hobs
  cases hd : I.decl? c with
  | none => simp [hd] at hobs
  | some d =>
    rw [hd] at hobs
    cases d with
    | quot kind _ _ =>
      cases kind with
      | ctor => simp [Lam.Erase.eraseNth_eq_zero, Lam.Erase.eraseVal_eq_lit, Lam.Erase.Proof.obsV] at hobs
      | _ => simp at hobs
    | ctor _ _ ind _ _ _ _ =>
      dsimp only at hobs
      cases hu : I.unbox? ind (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) with
      | some j =>
        rw [hu] at hobs
        dsimp only at hobs
        cases j with
        | zero => simp [Lam.Erase.eraseNth_eq_zero, Lam.Erase.eraseVal_eq_lit, Lam.Erase.Proof.obsV] at hobs
        | succ _ => simp [Lam.Erase.eraseNth_eq_nil, Lam.Erase.eraseNth_eq_succ] at hobs
      | none =>
        rw [hu] at hobs
        dsimp only at hobs
        split at hobs
        · -- A natively lowered `Array.mk` value erases to `.con .arr _`, which `obsV`
          -- observes as an array, never as a constructor.
          revert hobs
          split
          · split
            · cases Lam.Erase.eraseNth I 0 [.lit n] with
              | none => simp
              | some l =>
                intro h
                simp [Option.bind_eq_some_iff, Option.map_eq_some_iff, Lam.Erase.Proof.obsV] at h
            · simp
          · simp
        simp only [Lam.Erase.eraseKept_eq_nil, Lam.Erase.eraseKept_eq_cons, pure, bind, Option.bind_some] at hobs
        split at hobs
        · simp only [Lam.Erase.eraseVal_eq_lit, Option.bind_some, Option.map_some, Lam.Erase.Proof.obsV,
            Lam.Erase.Proof.obsList, Option.some.injEq, Sem.Obs.ctor.injEq,
            Lam.Erase.Input.ctorKey] at hobs
          exact ⟨hobs.1, .inr hobs.2.symm⟩
        · simp only [Option.map_some, Option.bind_some, Lam.Erase.Proof.obsV,
            Lam.Erase.Proof.obsList, Option.some.injEq, Sem.Obs.ctor.injEq,
            Lam.Erase.Input.ctorKey] at hobs
          exact ⟨hobs.1, .inl hobs.2.symm⟩
    | _ => simp at hobs

private theorem obsOf_con_nil_ctor_eq {I : Lam.Erase.Input} {c cid : Src.CId} {ls : Src.Levels}
    {ps : List Src.Slot} {os : List Sem.Obs}
    (hobs : Correct.obsOf I (.con c ls ps []) = some (.ctor cid os)) :
    I.alias c = cid ∧ os = [] := by
  unfold Correct.obsOf at hobs
  rw [Lam.Erase.Proof.eraseVal_con] at hobs
  cases hd : I.decl? c with
  | none => simp [hd] at hobs
  | some d =>
    rw [hd] at hobs
    cases d with
    | quot kind _ _ =>
      cases kind with
      | ctor => simp [Lam.Erase.eraseNth_eq_nil] at hobs
      | _ => simp at hobs
    | ctor _ _ ind _ _ _ _ =>
      dsimp only at hobs
      cases hu : I.unbox? ind (Src.Profile.normalize (Src.profileOf ls) (I.lvls c)) with
      | some j =>
        rw [hu] at hobs
        dsimp only at hobs
        cases j <;> simp [Lam.Erase.eraseNth_eq_nil] at hobs
      | none =>
        rw [hu] at hobs
        dsimp only at hobs
        -- The native-array branch erases a value with no field to `none`.
        split at hobs
        · simp at hobs
        simp only [Lam.Erase.eraseKept_eq_nil, Option.map_some, Option.bind_some, Lam.Erase.Proof.obsV,
          Lam.Erase.Proof.obsList, Option.some.injEq, Sem.Obs.ctor.injEq,
          Lam.Erase.Input.ctorKey] at hobs
        exact ⟨hobs.1, hobs.2.symm⟩
    | _ => simp at hobs

/-- Canonical `List UInt8` extraction: from `ValOk (.data dList)` and `obsOf I v = some (obsByteList bs)`,
extracts `vs : List Src.Value` with `src.asList? v = some vs` matching `bs` elementwise via `asWord? .w8`. -/
private theorem byteList_asList?_of_valOk_obs {src : Src.Program}
    {checked : Src.Relevance.Checked} {cert : SrcShape.Cert}
    {dList : Nat} {DList : SrcShape.DataDecl} {nilCtor consCtor nilCid consCid : Src.CId}
    (hcert : SrcShape.certOk src cert = true)
    (hD : cert.datas[dList]? = some DList)
    (hctors : DList.ctors = [(nilCtor, []), (consCtor, [.word .w8, .data dList])])
    (hpl : DList.params.length = 1) (hls : DList.ls = [0])
    (hpNil : src.known.listNil = some nilCtor)
    (hpCons : src.known.listCons = some consCtor)
    (hnuCons : ctorNoUnboxB src checked consCtor [0] = true)
    (hneAlias : (Lam.Erase.Input.ofProgram src checked).alias consCtor ≠ nilCid) :
    ∀ (bs : List UInt8) (v : Src.Value),
      SrcShape.ValOk src cert.sig v (.data dList) →
      Correct.obsOf (Lam.Erase.Input.ofProgram src checked) v =
        some (obsByteList nilCid consCid bs) →
      ∃ vs : List Src.Value,
        src.asList? v = some vs ∧
        List.Forall₂ (fun vh b => src.asWord? .w8 vh = some b.toNat) vs bs
  | [], v, hv, hobs => by
    obtain ⟨c, ls, ps, fs, D', j, fl, hvc, hD', hct, hps, hls', hfs⟩ := valOk_data_inv_full hv
    change cert.datas[dList]? = some D' at hD'
    rw [hD, Option.some.injEq] at hD'; subst hD'
    rw [hls] at hls'; subst hls'
    rw [hpl] at hps
    rcases hvc with rfl | ⟨-, rfl, -⟩
    swap
    · simp at hps
    cases ps with
    | nil => simp at hps
    | cons pα restP =>
      cases restP with
      | cons _ _ => simp at hps
      | nil =>
        rw [hctors] at hct
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hct
          obtain ⟨rfl, rfl⟩ := hct
          cases hfs
          exact ⟨[], by simp [Src.Program.asList?, hpNil], .nil⟩
        | succ j' =>
          cases j' with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hct
            obtain ⟨rfl, rfl⟩ := hct
            rw [obsOf_con_noUnbox hnuCons] at hobs
            simp only [obsByteList, Option.bind_eq_some_iff,
              Option.map_eq_some_iff] at hobs
            obtain ⟨_, ⟨_, _, rfl⟩, hobsV⟩ := hobs
            simp only [Lam.Erase.Proof.obsV, Option.map_eq_some_iff,
              Sem.Obs.ctor.injEq, Lam.Erase.Input.ctorKey] at hobsV
            obtain ⟨_, _, hEq, _⟩ := hobsV
            exact absurd hEq hneAlias
          | succ _ => simp at hct
  | b :: bs, v, hv, hobs => by
    obtain ⟨c, ls, ps, fs, D', j, fl, hvc, hD', hct, hps, hls', hfs⟩ := valOk_data_inv_full hv
    change cert.datas[dList]? = some D' at hD'
    rw [hD, Option.some.injEq] at hD'; subst hD'
    rw [hls] at hls'; subst hls'
    rw [hpl] at hps
    rcases hvc with rfl | ⟨-, rfl, -⟩
    swap
    · simp at hps
    cases ps with
    | nil => simp at hps
    | cons pα restP =>
      cases restP with
      | cons _ _ => simp at hps
      | nil =>
        rw [hctors] at hct
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hct
          obtain ⟨rfl, rfl⟩ := hct
          cases hfs
          obtain ⟨-, hNil⟩ := obsOf_con_nil_ctor_eq hobs
          cases hNil
        | succ j' =>
          cases j' with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hct
            obtain ⟨rfl, rfl⟩ := hct
            obtain ⟨vh, vt, rfl, hvh, hvt⟩ := hfs.two_inv
            rw [obsOf_con_noUnbox hnuCons] at hobs
            obtain ⟨-, hobsH, hobsT⟩ := eraseKept_two_obs hobs
            obtain ⟨hasW, -⟩ := asWord?_eq_of_valOk_obs hcert hvh hobsH
            obtain ⟨vs', hasL', hall'⟩ := byteList_asList?_of_valOk_obs hcert hD hctors hpl hls
              hpNil hpCons hnuCons hneAlias bs vt hvt hobsT
            exact ⟨vh :: vs', by simp [Src.Program.asList?, hpCons, hasL'], .cons hasW hall'⟩
          | succ _ => simp at hct

private theorem const0_mem_univ1_aux {V : Type w} [Ix.Kernel.SetTheory V] {env : Grounding.KEnv}
    (M : Ix.Kernel.Model V env) {n : Grounding.KKey} {ci : Ix.Kernel.ConstantInfo .anon}
    (hf : env.find? n = some ci) (hl : ci.toConstantVal.levelParams = [])
    (hty : ci.toConstantVal.type = .sort (.succ .zero))
    (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V) :
    Ix.Kernel.Denotes M.cval env φ ρ (.const n []) (M.cval n φ) ∧
      Ix.Kernel.SetTheory.Mem (M.cval n φ) (Ix.Kernel.SetTheory.univ 1 : V) := by
  refine ⟨(Grounding.den_const0 hf hl).mpr rfl, ?_⟩
  obtain ⟨T, hT, hm⟩ := Grounding.mem_key M hf φ (fun _ => Ix.Kernel.SetTheory.empty)
  rw [hty] at hT
  have hTe := Grounding.den_sort.mp hT
  simpa [Ix.Kernel.Level.eval] using hTe ▸ hm

private theorem relV_word_denotes_asWord {V : Type w} [Ix.Kernel.SetTheory V]
    {env : Grounding.KEnv} {M : Ix.Kernel.Model V env} (hL : Grounding.LawsCore M)
    {p : Src.Program} {sch : Grounding.ExtSchema} {κ : Src.CId → Grounding.KKey}
    {lpsOf : Src.CId → List Nat} {S : Src.CId → Prop} {Ok' : Src.CId → Src.Levels → Prop}
    (hN : Grounding.NatBasis env) (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V)
    {w : Src.Width} {v : Src.Value} {n : Nat} {X : V}
    (hSt : Grounding.ExtTypeStored p env sch κ S (.word w))
    (hC : Grounding.WordCanonFacts p env sch κ lpsOf S w)
    (hn : n < w.size) (hasW : p.asWord? w v = some n)
    (hRel : Grounding.RelV M p κ lpsOf S Ok' v X) :
    Ix.Kernel.Denotes M.cval env φ ρ (.app (.const (κ (sch.word w).ofNat) []) (Grounding.litE n)) X := by
  obtain ⟨tk, ta, kThm, kR, kS, hB, hT, hP, hof⟩ := hC.stored
  have hXeq := Grounding.tower_canon hL M.proj_law M.graded hN hB hT hP rfl hRel hasW φ
  rw [hXeq]
  have hmkExists : ∃ v0, p.mkWord? w n = some v0 := by
    cases v with
    | con c _ ps fs =>
      cases ps with
      | cons _ _ => simp [Src.Program.asWord?] at hasW
      | nil =>
        cases fs with
        | nil => simp [Src.Program.asWord?] at hasW
        | cons f1 r1 =>
          cases r1 with
          | cons _ _ => simp [Src.Program.asWord?] at hasW
          | nil =>
            cases f1 with
            | con c' _ ps' fs' =>
              cases ps' with
              | nil => simp [Src.Program.asWord?] at hasW
              | cons _ rps' =>
                cases rps' with
                | cons _ _ => simp [Src.Program.asWord?] at hasW
                | nil =>
                  cases fs' with
                  | nil => simp [Src.Program.asWord?] at hasW
                  | cons f2 r2 =>
                    cases r2 with
                    | cons _ _ => simp [Src.Program.asWord?] at hasW
                    | nil =>
                      cases f2 with
                      | con c'' _ ps'' fs'' =>
                        cases ps'' with
                        | nil => simp [Src.Program.asWord?] at hasW
                        | cons _ rps'' =>
                          cases rps'' with
                          | cons _ _ => simp [Src.Program.asWord?] at hasW
                          | nil =>
                            cases fs'' with
                            | nil => simp [Src.Program.asWord?] at hasW
                            | cons a r3 =>
                              cases a with
                              | lit m =>
                                cases r3 with
                                | nil => simp [Src.Program.asWord?] at hasW
                                | cons _ r4 =>
                                  cases r4 with
                                  | cons _ _ => simp [Src.Program.asWord?] at hasW
                                  | nil =>
                                    simp only [Src.Program.asWord?, Bool.and_eq_true, beq_iff_eq,
                                      decide_eq_true_eq] at hasW
                                    split at hasW
                                    · rename_i hcond
                                      obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, _⟩ := hcond
                                      exact ⟨_, by rw [Src.Program.mkWord?, ← hc1, ← hc2, ← hc3]; rfl⟩
                                    · cases hasW
                              | _ => simp [Src.Program.asWord?] at hasW
                      | _ => simp [Src.Program.asWord?] at hasW
            | _ => simp [Src.Program.asWord?] at hasW
    | _ => simp [Src.Program.asWord?] at hasW
  obtain ⟨v0, hmk⟩ := hmkExists
  exact Grounding.foValExt_word_tow M hL.nat_accel hC.eqBasis hSt hB hof hn hmk φ ρ

private theorem byteListE_den_of_relVs {V : Type w} [Ix.Kernel.SetTheory V]
    {env : Grounding.KEnv} {M : Ix.Kernel.Model V env} (hL : Grounding.LawsCore M)
    {p : Src.Program} {sch : Grounding.ExtSchema} {κ : Src.CId → Grounding.KKey}
    {lpsOf : Src.CId → List Nat} {S : Src.CId → Prop} {Ok' : Src.CId → Src.Levels → Prop}
    (hN : Grounding.NatBasis env) (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V)
    (hStW8 : Grounding.ExtTypeStored p env sch κ S (.word .w8))
    (hCW8 : Grounding.WordCanonFacts p env sch κ lpsOf S .w8)
    {T : V} (hTD : Ix.Kernel.Denotes M.cval env φ ρ (.const (κ (sch.word .w8).ind) []) T)
    (hNilD : Ix.Kernel.Denotes M.cval env φ ρ (.const (κ sch.list.nilCtor) [.zero])
      (M.cval Ix.Kernel.listNilName (fun _ => 0)))
    (hConsD : Ix.Kernel.Denotes M.cval env φ ρ (.const (κ sch.list.consCtor) [.zero])
      (M.cval Ix.Kernel.listConsName (fun _ => 0))) :
    ∀ {bs : List UInt8} {vs : List Src.Value} {Xs : List V},
      List.Forall₂ (fun vh b => p.asWord? .w8 vh = some b.toNat) vs bs →
      Grounding.RelVs M p κ lpsOf S Ok' vs Xs →
      Ix.Kernel.Denotes M.cval env φ ρ (Grounding.byteListE sch κ bs) (Grounding.listSet M T Xs)
  | [], [], [], .nil, .nil => .app hNilD hTD
  | b :: bs, vh :: vs, Xh :: Xs, .cons hasW hrest, .cons hRelH hRelT => by
    have hHd := relV_word_denotes_asWord hL hN φ ρ hStW8 hCW8 b.toBitVec.isLt hasW hRelH
    have hTl := byteListE_den_of_relVs hL hN φ ρ hStW8 hCW8 hTD hNilD hConsD hrest hRelT
    exact .app (.app (.app hConsD hTD) hHd) hTl

/-! ### 8.1 End-to-End Grounded Fixed-Width `Word` Claims (`S1-01` + `S1-07`) -/

/-- **End-to-end grounded `TypedClaimExt.typed_accepted_word` (`S1-01` + `S1-07`)**:
composes `KernelFront.accept` + `Reading.build` + `Recheck.checkCanonicalRelevance` +
`Recheck.runFir` + `Correct.groundCheckExt` (at `res = .word width`) + `checkShapeCanonWord` +
`TypedClaimExt.typed_accepted_word` to prove `y.val < width.size`, `GroundedFrontWitness`,
and `SameDenotation` with `UIntN.ofNat (litE y.val)` in every `Ix.Kernel.Model V inp.kernel.acc.env`. -/
theorem grounded_typed_accepted_word {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} {width : Src.Width}
    (hret : lp.exportReps[0]? = some retR)
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {y : G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.word width) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.WordCanonFacts f.src
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd))
      (· ∈ Correct.closureOfExt f.src root extraSeeds) width)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert}
    (hshape : checkShapeCanonWord f.src shapes 0 as.length width = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      y.val < width.size ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.app (.const (Correct.keyMap inp.kernel.rd (sch.word width).ofNat) [])
          (Grounding.litE y.val)) := by
  obtain ⟨-, root', hroot', hkey, -, -, -, -, -, -⟩ := groundCheckExt_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  unfold checkShapeCanonWord at hshape
  simp only [Bool.and_eq_true] at hshape
  obtain ⟨hcert, hstruct⟩ := hshape
  have hroot0 : f.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have harity : (as.map ZMod.val).length = Correct.arityOf f.src root' := by
    rw [List.length_map]; exact hlen
  have hcov : f.Covered c (0, as.map ZMod.val) :=
    .inl (exactDeclared_of_arity hroot harity)
  obtain ⟨hltW, kSrc, val, hrun, hobs⟩ :=
    typed_accepted_word hf hnc hlow prepared hw hexp hret hfn hbd acc hcov
      (checkShape_of_structRootOk hcert hstruct)
  obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
  have hvalOk : SrcShape.ValOk f.src shapes.sig v (.word width) := by
    have hst := SrcShape.run_structured_of_check hcert hroot0 hstruct
      (args := (as.map ZMod.val).map Src.Value.lit)
      (by simpa [List.length_map] using SrcShape.argsOk_lits (src := f.src) (sc := shapes) (as.map ZMod.val))
      kSrc
    rcases hst with ht | ⟨v', hv', hok⟩
    · rw [hsrc] at ht; cases ht
    · rw [hsrc] at hv'; cases hv'; exact hok
  obtain ⟨hasW, -⟩ := asWord?_eq_of_valOk_obs hcert hvalOk hobs
  refine ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey, hltW, ?_⟩
  intro V _ M φ ρ
  have hg' : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate (as.map ZMod.val).length .nat) (.word width) target extraSeeds = .ok sig := by
    simpa [List.length_map] using hg
  obtain ⟨M', X, -, hc, hL, hN, hSt, hX, -, -, hRel⟩ :=
    groundCheckExt_natArgs_relV hg' hroot hsrc M φ ρ
  have hS := Grounding.selRetype_selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
    (Correct.closureOfExt f.src root' extraSeeds)
  have hden := Grounding.denotes_selRetype hS M.cval φ
  have hEo' := relV_word_denotes_asWord hL hN φ ρ hSt hResC hltW hasW hRel
  rw [hc, hden] at hEo'
  exact ⟨X, hX, hEo'⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_typed_accepted_word` (`S1-07` + `S1-09`). -/
theorem grounded_typed_accepted_word_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {retR : Rep} {width : Src.Width}
    (hret : lp.exportReps[0]? = some retR)
    (hfn : retR.isFieldNat = true) (hbd : retR.fieldBound ≤ width.size)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {y : G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.word width) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.WordCanonFacts f.src
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd))
      (· ∈ Correct.closureOfExt f.src root extraSeeds) width)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert}
    (hshape : checkShapeCanonWord f.src shapes 0 as.length width = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      y.val < width.size ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.app (.const (Correct.keyMap inp.kernel.rd (sch.word width).ofNat) [])
          (Grounding.litE y.val)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hwit, -, hltW, hsame⟩ :=
    grounded_typed_accepted_word.{u + 1} hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret
      hfn hbd hg hroot hlen hResC acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} inp.kernel.acc
  exact ⟨hwit, hltW, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-! ### 8.2 End-to-End Grounded `NatTuple` (`Prod Nat Nat`) Claims (`S1-01` + `S1-07`) -/

/-- **End-to-end grounded `TypedClaimExt.typed_accepted_natTuple` (`Prod Nat Nat`, `S1-01` + `S1-07`)**:
composes `TypedClaimExt.typed_accepted_natTuple` with `RootCheckExt.rootSoundExt_of_check`
(via `grounded_ext_sameDenotation` + `Correct.groundCheckExt`) to prove `SameDenotation` with
`@Prod.mk.{0, 0} Nat Nat (litE y₁.val) (litE y₂.val)` in every `Ix.Kernel.Model V inp.kernel.acc.env`. -/
theorem grounded_typed_accepted_natTuple {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {d : Nat} (hret : lp.exportReps[0]? = some (.data d))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkeyC : entry.key = .src cid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {y₁ y₂ : G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.pair .nat .nat) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.PairResFacts
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding.pair (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)))
    (acc : Accepted prepared 0 (as.map Value.field)
      (.construct (dataQName d) (ctorNameOf idx entry.key)
        ([y₁, y₂].map Aiur.Value.field)))
    {shapes : SrcShape.Cert} {dPair : Nat}
    (hshape : checkShapeCanonPairNat f.src shapes 0 as.length dPair sch.pair.mkCtor = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.app (.app (.app (.app (.const (Correct.keyMap inp.kernel.rd sch.pair.mkCtor) [.zero, .zero])
          (.const Ix.Kernel.natName [])) (.const Ix.Kernel.natName []))
          (Grounding.litE y₁.val)) (Grounding.litE y₂.val)) := by
  obtain ⟨-, root', hroot', hkey, -, -, -, -, -, -⟩ := groundCheckExt_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  unfold checkShapeCanonPairNat at hshape
  simp only [Bool.and_eq_true] at hshape
  obtain ⟨⟨hcert, hstruct⟩, hdata⟩ := hshape
  cases hD : shapes.datas[dPair]? with
  | none => simp [hD] at hdata
  | some DPair =>
    simp only [hD, Bool.and_eq_true, decide_eq_true_eq] at hdata
    obtain ⟨⟨hctors, hpl⟩, hls⟩ := hdata
    have hroot0 : f.src.roots[0]? = some (target, root') := by
      rw [← List.head?_eq_getElem?]; exact hroot
    have harity : (as.map ZMod.val).length = Correct.arityOf f.src root' := by
      rw [List.length_map]; exact hlen
    have hcov : f.Covered c (0, as.map ZMod.val) :=
      .inl (exactDeclared_of_arity hroot harity)
    obtain ⟨kSrc, val, hrun, hobs⟩ :=
      typed_accepted_natTuple hf hnc hlow prepared hw hexp hret hget hkeyC acc hcov
        (checkShape_of_structRootOk hcert hstruct)
    obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
    have hvalOk : SrcShape.ValOk f.src shapes.sig v (.data dPair) := by
      have hst := SrcShape.run_structured_of_check hcert hroot0 hstruct
        (args := (as.map ZMod.val).map Src.Value.lit)
        (by simpa [List.length_map] using SrcShape.argsOk_lits (src := f.src) (sc := shapes) (as.map ZMod.val))
        kSrc
      rcases hst with ht | ⟨v', hv', hok⟩
      · rw [hsrc] at ht; cases ht
      · rw [hsrc] at hv'; cases hv'; exact hok
    obtain ⟨c', ls', ps', fs', D', j', fl', hvc, hD', hct', hps', hls', hfs'⟩ :=
      valOk_data_inv_full hvalOk
    change shapes.datas[dPair]? = some D' at hD'
    rw [hD, Option.some.injEq] at hD'; subst hD'
    rw [hls] at hls'; subst hls'
    rw [hpl] at hps'
    rcases hvc with rfl | ⟨-, rfl, -⟩
    swap
    · simp at hps'
    rw [hctors] at hct'
    obtain ⟨-, heq⟩ := SrcShape.getElem?_singleton_some hct'
    injection heq with hcEq hflEq; subst hcEq; subst hflEq
    obtain ⟨v1, v2, rfl, hv1, hv2⟩ := hfs'.two_inv
    obtain ⟨n1, rfl⟩ := hv1.nat_inv
    obtain ⟨n2, rfl⟩ := hv2.nat_inv
    cases ps' with
    | nil => simp at hps'
    | cons pα rest1 =>
      cases rest1 with
      | nil => simp at hps'
      | cons pβ rest2 =>
        cases rest2 with
        | cons _ _ => simp at hps'
        | nil =>
          simp only [obsNatTuple, List.map_cons, List.map_nil] at hobs
          obtain ⟨rfl, rfl⟩ := obsOf_con_lits2_eq hobs
          have hg' : Correct.groundCheckExt inp.kernel f.src c.relevance sch
              (List.replicate (as.map ZMod.val).length .nat) (.pair .nat .nat) target extraSeeds =
              .ok sig := by simpa [List.length_map] using hg
          have hO : Grounding.foValExtB f.src sch.toGrounding (Correct.keyMap inp.kernel.rd)
              (.pair .nat .nat) (.con sch.pair.mkCtor [0, 0] [pα, pβ] [.lit y₁.val, .lit y₂.val])
              (.app (.app (.app (.app (.const (Correct.keyMap inp.kernel.rd sch.pair.mkCtor)
                [.zero, .zero]) (.const Ix.Kernel.natName [])) (.const Ix.Kernel.natName []))
                (Grounding.litE y₁.val)) (Grounding.litE y₂.val)) = true := by
            simp [Grounding.foValExtB, Correct.ExtSchemaP.toGrounding, Grounding.FoTyExt.kexpr]
          exact ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
            grounded_ext_sameDenotation hg' hroot ⟨hResC, trivial, trivial⟩ hsrc hO⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_typed_accepted_natTuple` (`S1-07` + `S1-09`). -/
theorem grounded_typed_accepted_natTuple_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {d : Nat} (hret : lp.exportReps[0]? = some (.data d))
    {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkeyC : entry.key = .src cid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {y₁ y₂ : G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.pair .nat .nat) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.PairResFacts
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding.pair (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)))
    (acc : Accepted prepared 0 (as.map Value.field)
      (.construct (dataQName d) (ctorNameOf idx entry.key)
        ([y₁, y₂].map Aiur.Value.field)))
    {shapes : SrcShape.Cert} {dPair : Nat}
    (hshape : checkShapeCanonPairNat f.src shapes 0 as.length dPair sch.pair.mkCtor = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (.app (.app (.app (.app (.const (Correct.keyMap inp.kernel.rd sch.pair.mkCtor) [.zero, .zero])
          (.const Ix.Kernel.natName [])) (.const Ix.Kernel.natName []))
          (Grounding.litE y₁.val)) (Grounding.litE y₂.val)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hwit, -, hsame⟩ :=
    grounded_typed_accepted_natTuple.{u + 1} hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret
      hget hkeyC hg hroot hlen hResC acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} inp.kernel.acc
  exact ⟨hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-! ### 8.3 End-to-End Grounded `Option Nat` Claims (`S1-01` + `S1-07`) -/

/-- Kernel expression for an `Option Nat` result (`Option.none.{0} Nat` or
`Option.some.{0} Nat (litE y.val)`). -/
def optionNatKExpr (sch : Correct.ExtSchemaP) (κ : Src.CId → Grounding.KKey) :
    Option G → Grounding.KExpr
  | none => .app (.const (κ sch.opt.noneCtor) [.zero]) (.const Ix.Kernel.natName [])
  | some y =>
    .app (.app (.const (κ sch.opt.someCtor) [.zero]) (.const Ix.Kernel.natName []))
      (Grounding.litE y.val)

/-- **End-to-end grounded `TypedClaimExt.typed_accepted_optionNat` (`S1-01` + `S1-07`)**:
composes `TypedClaimExt.typed_accepted_optionNat` with `RootCheckExt.rootSoundExt_of_check`
(via `grounded_ext_sameDenotation` + `Correct.groundCheckExt`) across both `none` and `some y`! -/
theorem grounded_typed_accepted_optionNat {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {dOpt : Nat} (hret : lp.exportReps[0]? = some (.data dOpt))
    {idxNone idxSome : Nat} {noneEntry someEntry : Lam.CtorInfo} {noneCid someCid : Src.CId}
    (hgetNone : f.fir.ctors[idxNone]? = some noneEntry) (hkeyNone : noneEntry.key = .src noneCid)
    (hgetSome : f.fir.ctors[idxSome]? = some someEntry) (hkeySome : someEntry.key = .src someCid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {res : Option G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.option .nat) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.OptionResFacts
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding.opt (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)))
    (hneAlias : (Lam.Erase.Input.ofProgram f.src f.checked).alias sch.opt.someCtor ≠ noneCid)
    (acc : Accepted prepared 0 (as.map Value.field)
      (match res with
       | none => .construct (dataQName dOpt) (ctorNameOf idxNone noneEntry.key) []
       | some y => .construct (dataQName dOpt) (ctorNameOf idxSome someEntry.key) [.field y]))
    {shapes : SrcShape.Cert} {dOptShape : Nat}
    (hshape : checkShapeCanonOptionNat f.src shapes 0 as.length dOptShape
      sch.opt.noneCtor sch.opt.someCtor = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      Correct.SameDenotation.{w} inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (optionNatKExpr sch (Correct.keyMap inp.kernel.rd) res) := by
  obtain ⟨-, root', hroot', hkey, -, -, -, -, -, -⟩ := groundCheckExt_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  unfold checkShapeCanonOptionNat at hshape
  simp only [Bool.and_eq_true] at hshape
  obtain ⟨⟨hcert, hstruct⟩, hdata⟩ := hshape
  cases hD : shapes.datas[dOptShape]? with
  | none => simp [hD] at hdata
  | some DOpt =>
    simp only [hD, Bool.and_eq_true, decide_eq_true_eq] at hdata
    obtain ⟨⟨hctors, hpl⟩, hls⟩ := hdata
    have hroot0 : f.src.roots[0]? = some (target, root') := by
      rw [← List.head?_eq_getElem?]; exact hroot
    have harity : (as.map ZMod.val).length = Correct.arityOf f.src root' := by
      rw [List.length_map]; exact hlen
    have hcov : f.Covered c (0, as.map ZMod.val) :=
      .inl (exactDeclared_of_arity hroot harity)
    obtain ⟨kSrc, val, hrun, hobs⟩ :=
      typed_accepted_optionNat hf hnc hlow prepared hw hexp hret hgetNone hkeyNone hgetSome hkeySome
        acc hcov (checkShape_of_structRootOk hcert hstruct)
    obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
    have hvalOk : SrcShape.ValOk f.src shapes.sig v (.data dOptShape) := by
      have hst := SrcShape.run_structured_of_check hcert hroot0 hstruct
        (args := (as.map ZMod.val).map Src.Value.lit)
        (by simpa [List.length_map] using SrcShape.argsOk_lits (src := f.src) (sc := shapes) (as.map ZMod.val))
        kSrc
      rcases hst with ht | ⟨v', hv', hok⟩
      · rw [hsrc] at ht; cases ht
      · rw [hsrc] at hv'; cases hv'; exact hok
    obtain ⟨c', ls', ps', fs', D', j', fl', hvc, hD', hct', hps', hls', hfs'⟩ :=
      valOk_data_inv_full hvalOk
    change shapes.datas[dOptShape]? = some D' at hD'
    rw [hD, Option.some.injEq] at hD'; subst hD'
    rw [hls] at hls'; subst hls'
    rw [hpl] at hps'
    rcases hvc with rfl | ⟨-, rfl, -⟩
    swap
    · simp at hps'
    cases ps' with
    | nil => simp at hps'
    | cons pα restP =>
      cases restP with
      | cons _ _ => simp at hps'
      | nil =>
        have hg' : Correct.groundCheckExt inp.kernel f.src c.relevance sch
            (List.replicate (as.map ZMod.val).length .nat) (.option .nat) target extraSeeds =
            .ok sig := by simpa [List.length_map] using hg
        rw [hctors] at hct'
        cases j' with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hct'
          obtain ⟨rfl, rfl⟩ := hct'
          cases hfs'
          cases res with
          | none =>
            have hO : Grounding.foValExtB f.src sch.toGrounding (Correct.keyMap inp.kernel.rd)
                (.option .nat) (.con sch.opt.noneCtor [0] [pα] [])
                (optionNatKExpr sch (Correct.keyMap inp.kernel.rd) none) = true := by
              simp [Grounding.foValExtB, Correct.ExtSchemaP.toGrounding, Grounding.FoTyExt.kexpr,
                optionNatKExpr]
            exact ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
              grounded_ext_sameDenotation hg' hroot ⟨hResC, trivial⟩ hsrc hO⟩
          | some y =>
            obtain ⟨-, hNil⟩ := obsOf_con_nil_ctor_eq hobs
            cases hNil
        | succ j'' =>
          cases j'' with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at hct'
            obtain ⟨rfl, rfl⟩ := hct'
            obtain ⟨v1, rfl, hv1⟩ := hfs'.one_inv
            obtain ⟨n, rfl⟩ := hv1.nat_inv
            cases res with
            | none =>
              obtain ⟨hAl, -⟩ := obsOf_con_lit1_ctor_eq hobs
              exact absurd hAl hneAlias
            | some y =>
              obtain ⟨-, hOr⟩ := obsOf_con_lit1_ctor_eq hobs
              rcases hOr with h0 | h1
              · cases h0
              · cases h1
                have hO : Grounding.foValExtB f.src sch.toGrounding (Correct.keyMap inp.kernel.rd)
                    (.option .nat) (.con sch.opt.someCtor [0] [pα] [.lit y.val])
                    (optionNatKExpr sch (Correct.keyMap inp.kernel.rd) (some y)) = true := by
                  simp [Grounding.foValExtB, Correct.ExtSchemaP.toGrounding,
                    Grounding.FoTyExt.kexpr, optionNatKExpr]
                exact ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
                  grounded_ext_sameDenotation hg' hroot ⟨hResC, trivial⟩ hsrc hO⟩
          | succ _ => simp at hct'

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_typed_accepted_optionNat` (`S1-07` + `S1-09`). -/
theorem grounded_typed_accepted_optionNat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {dOpt : Nat} (hret : lp.exportReps[0]? = some (.data dOpt))
    {idxNone idxSome : Nat} {noneEntry someEntry : Lam.CtorInfo} {noneCid someCid : Src.CId}
    (hgetNone : f.fir.ctors[idxNone]? = some noneEntry) (hkeyNone : noneEntry.key = .src noneCid)
    (hgetSome : f.fir.ctors[idxSome]? = some someEntry) (hkeySome : someEntry.key = .src someCid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {res : Option G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.option .nat) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.OptionResFacts
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding.opt (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)))
    (hneAlias : (Lam.Erase.Input.ofProgram f.src f.checked).alias sch.opt.someCtor ≠ noneCid)
    (acc : Accepted prepared 0 (as.map Value.field)
      (match res with
       | none => .construct (dataQName dOpt) (ctorNameOf idxNone noneEntry.key) []
       | some y => .construct (dataQName dOpt) (ctorNameOf idxSome someEntry.key) [.field y]))
    {shapes : SrcShape.Cert} {dOptShape : Nat}
    (hshape : checkShapeCanonOptionNat f.src shapes 0 as.length dOptShape
      sch.opt.noneCtor sch.opt.someCtor = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (optionNatKExpr sch (Correct.keyMap inp.kernel.rd) res) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hwit, -, hsame⟩ :=
    grounded_typed_accepted_optionNat.{u + 1} hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret
      hgetNone hkeyNone hgetSome hkeySome hg hroot hlen hResC hneAlias acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} inp.kernel.acc
  exact ⟨hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-! ### 8.4 End-to-End Grounded `List UInt8` (`ByteList`) & `ByteArray` Claims (`S1-01` + `S1-07`) -/

/-- **End-to-end grounded `TypedClaimExt.typed_accepted_byteList` (`S1-01` + `S1-07`)**:
composes `TypedClaimExt.typed_accepted_byteList` with `Correct.groundCheckExt` (at
`res = .list (.word .w8)`), `Grounding.list_canon`, and `Grounding.tower_canon` to extract the
exact `bs : List UInt8` and prove `SameDenotation` with `Grounding.byteListE sch.toGrounding κ bs`
in every `Ix.Kernel.Model V inp.kernel.acc.env`. -/
theorem grounded_typed_accepted_byteList {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {dList idxNil idxCons : Nat} {nilEntry consEntry : Lam.CtorInfo} {nilCid consCid : Src.CId}
    (hret : lp.exportReps[0]? = some (.data dList))
    (hdecl : DataByteListDecl f.fir cert (scanFeatures f.fir) dList idxNil idxCons
      nilEntry consEntry nilCid consCid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {result : Aiur.Value G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.list (.word .w8)) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.ExtResCanon f.src
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd))
      (· ∈ Correct.closureOfExt f.src root extraSeeds) (.list (.word .w8)))
    (hnuCons : ctorNoUnboxB f.src f.checked sch.list.consCtor [0] = true)
    (hneAlias : (Lam.Erase.Input.ofProgram f.src f.checked).alias sch.list.consCtor ≠ nilCid)
    (acc : Accepted prepared 0 (as.map Value.field) result)
    {shapes : SrcShape.Cert} {dListShape : Nat}
    (hshape : checkShapeCanonByteList f.src shapes 0 as.length dListShape
      sch.list.nilCtor sch.list.consCtor = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      ∃ (bs : List UInt8) (heap : Aiur.Heap G) (rom : Aiur.ROM G) (value : Aiur.SourceValue G),
        WitnessIO.DataByteListRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
          (ctorNameOf idxCons consEntry.key) heap bs value ∧
        WitnessIO.dataByteListDecode (dataQName dList) (ctorNameOf idxNil nilEntry.key)
          (ctorNameOf idxCons consEntry.key) ZMod.val heap (bs.length + 1) value = some bs ∧
        WitnessIO.isValidByteList (bs.map UInt8.toNat) ∧
        DataByteListRomRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
          (ctorNameOf idxCons consEntry.key) rom bs result ∧
        Correct.SameDenotation.{w} inp.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.byteListE sch.toGrounding (Correct.keyMap inp.kernel.rd) bs) := by
  obtain ⟨-, root', hroot', hkey, -, -, -, -, -, -⟩ := groundCheckExt_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  unfold checkShapeCanonByteList at hshape
  simp only [Bool.and_eq_true] at hshape
  obtain ⟨⟨hcert, hstruct⟩, hdata⟩ := hshape
  cases hD : shapes.datas[dListShape]? with
  | none => simp [hD] at hdata
  | some DList =>
    simp only [hD, Bool.and_eq_true, decide_eq_true_eq] at hdata
    obtain ⟨⟨hctors, hpl⟩, hls⟩ := hdata
    have hroot0 : f.src.roots[0]? = some (target, root') := by
      rw [← List.head?_eq_getElem?]; exact hroot
    have harity : (as.map ZMod.val).length = Correct.arityOf f.src root' := by
      rw [List.length_map]; exact hlen
    have hcov : f.Covered c (0, as.map ZMod.val) :=
      .inl (exactDeclared_of_arity hroot harity)
    obtain ⟨bs, heap, rom, value, hRelH, hDec, hValid, hRomRel, kSrc, val, hrun, hobs⟩ :=
      typed_accepted_byteList hf hnc hlow prepared hw hexp hret hdecl acc hcov
        (checkShape_of_structRootOk hcert hstruct)
    obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
    have hvalOk : SrcShape.ValOk f.src shapes.sig v (.data dListShape) := by
      have hst := SrcShape.run_structured_of_check hcert hroot0 hstruct
        (args := (as.map ZMod.val).map Src.Value.lit)
        (by simpa [List.length_map] using SrcShape.argsOk_lits (src := f.src) (sc := shapes) (as.map ZMod.val))
        kSrc
      rcases hst with ht | ⟨v', hv', hok⟩
      · rw [hsrc] at ht; cases ht
      · rw [hsrc] at hv'; cases hv'; exact hok
    obtain ⟨hLF, hCW8⟩ := hResC
    obtain ⟨vs, hasL, hAllW8⟩ := byteList_asList?_of_valOk_obs hcert hD hctors hpl hls
      hLF.pNil hLF.pCons hnuCons hneAlias bs v hvalOk hobs
    refine ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
      bs, heap, rom, value, hRelH, hDec, hValid, hRomRel, ?_⟩
    intro V _ M φ ρ
    have hg' : Correct.groundCheckExt inp.kernel f.src c.relevance sch
        (List.replicate (as.map ZMod.val).length .nat) (.list (.word .w8)) target extraSeeds =
        .ok sig := by simpa [List.length_map] using hg
    obtain ⟨M', X, Tres, hc, hL, hN, hSt, hX, hTresD, hXmem, hRel⟩ :=
      groundCheckExt_natArgs_relV hg' hroot hsrc M φ ρ
    obtain ⟨hLT, hStW8⟩ := hSt
    obtain ⟨lc, hLC⟩ := hLF.canon
    obtain ⟨ciI, _, _, hfI, hlI, _⟩ := hLT.ind
    obtain ⟨ciN, _, _, hfN, hlN, _⟩ := hLT.nilCtor
    obtain ⟨ciK, _, _, _, _, hfK, hlK, _⟩ := hLT.consCtor
    obtain ⟨ciU8, hfU8, hlU8, htyU8⟩ := hStW8.2.ty
    obtain ⟨hU8D, hU8U⟩ := const0_mem_univ1_aux M' hfU8 hlU8 htyU8 φ ρ
    have hTres' : Ix.Kernel.Denotes M'.cval
        (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
          (Correct.closureOfExt f.src root' extraSeeds)) φ ρ
        (.app (.const (Correct.keyMap inp.kernel.rd sch.toGrounding.list.ind) [.zero])
          (.const (Correct.keyMap inp.kernel.rd (sch.toGrounding.word .w8).ind) []))
        (Ix.Kernel.SetTheory.app (M'.cval Ix.Kernel.listName (fun _ => 0))
          (M'.cval (Correct.keyMap inp.kernel.rd (sch.toGrounding.word .w8).ind) φ)) := by
      rw [← hLF.kInd]
      exact .app ((Grounding.den_const_zero1 hL.cval_params hfI hlI).mpr rfl) hU8D
    obtain rfl : Tres = Ix.Kernel.SetTheory.app (M'.cval Ix.Kernel.listName (fun _ => 0))
        (M'.cval (Correct.keyMap inp.kernel.rd (sch.toGrounding.word .w8).ind) φ) :=
      Ix.Kernel.Denotes_functional hTresD hTres'
    obtain ⟨Xs, hXeq, hRelVs, _⟩ :=
      Grounding.list_canon hL hLF.eqBasis hLF.listBasis hLC hLF.nilPin hLF.consPin
        hU8U hRel hasL hXmem
    have hNilD : Ix.Kernel.Denotes M'.cval
        (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
          (Correct.closureOfExt f.src root' extraSeeds)) φ ρ
        (.const (Correct.keyMap inp.kernel.rd sch.toGrounding.list.nilCtor) [.zero])
        (M'.cval Ix.Kernel.listNilName (fun _ => 0)) := by
      have h := (Grounding.den_const_zero1 (M := M') (φ := φ) (ρ := ρ) hL.cval_params hfN hlN).mpr rfl
      rwa [hLF.kNil] at h ⊢
    have hConsD : Ix.Kernel.Denotes M'.cval
        (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
          (Correct.closureOfExt f.src root' extraSeeds)) φ ρ
        (.const (Correct.keyMap inp.kernel.rd sch.toGrounding.list.consCtor) [.zero])
        (M'.cval Ix.Kernel.listConsName (fun _ => 0)) := by
      have h := (Grounding.den_const_zero1 (M := M') (φ := φ) (ρ := ρ) hL.cval_params hfK hlK).mpr rfl
      rwa [hLF.kCons] at h ⊢
    have hEo' := byteListE_den_of_relVs hL hN φ ρ hStW8 hCW8 hU8D hNilD hConsD hAllW8 hRelVs
    rw [← hXeq] at hEo'
    have hS := Grounding.selRetype_selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
      (Correct.closureOfExt f.src root' extraSeeds)
    have hden := Grounding.denotes_selRetype hS M.cval φ
    rw [hc, hden] at hEo'
    exact ⟨X, hX, hEo'⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_typed_accepted_byteList` (`S1-07` + `S1-09`). -/
theorem grounded_typed_accepted_byteList_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {dList idxNil idxCons : Nat} {nilEntry consEntry : Lam.CtorInfo} {nilCid consCid : Src.CId}
    (hret : lp.exportReps[0]? = some (.data dList))
    (hdecl : DataByteListDecl f.fir cert (scanFeatures f.fir) dList idxNil idxCons
      nilEntry consEntry nilCid consCid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {result : Aiur.Value G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) (.list (.word .w8)) target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.ExtResCanon f.src
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd))
      (· ∈ Correct.closureOfExt f.src root extraSeeds) (.list (.word .w8)))
    (hnuCons : ctorNoUnboxB f.src f.checked sch.list.consCtor [0] = true)
    (hneAlias : (Lam.Erase.Input.ofProgram f.src f.checked).alias sch.list.consCtor ≠ nilCid)
    (acc : Accepted prepared 0 (as.map Value.field) result)
    {shapes : SrcShape.Cert} {dListShape : Nat}
    (hshape : checkShapeCanonByteList f.src shapes 0 as.length dListShape
      sch.list.nilCtor sch.list.consCtor = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      ∃ (bs : List UInt8),
        WitnessIO.isValidByteList (bs.map UInt8.toNat) ∧
        StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.byteListE sch.toGrounding (Correct.keyMap inp.kernel.rd) bs) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hwit, -, bs, _, _, _, _, _, hValid, _, hsame⟩ :=
    grounded_typed_accepted_byteList.{u + 1} hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret
      hdecl hg hroot hlen hResC hnuCons hneAlias acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} inp.kernel.acc
  exact ⟨hwit, bs, hValid, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- **End-to-end grounded `TypedClaimExt.typed_accepted_byteArray` (`S1-01` + `S1-07`)**:
composes `TypedClaimExt.typed_accepted_byteArray` with `Correct.groundCheckExt` (at
`res = .byteArray`), `Grounding.array_canon`, and `Grounding.tower_canon` to extract the exact
`ba : ByteArray` and prove `SameDenotation` with `Grounding.byteArrayE sch.toGrounding κ ba.data.toList`
in every `Ix.Kernel.Model V inp.kernel.acc.env`. -/
theorem grounded_typed_accepted_byteArray {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {dBA dArr dList idxBaMk idxArrMk idxNil idxCons : Nat}
    {baMkEntry arrMkEntry nilEntry consEntry : Lam.CtorInfo}
    {baMkCid arrMkCid nilCid consCid : Src.CId}
    (hret : lp.exportReps[0]? = some (.data dBA))
    (hdecl : DataByteArrayDecl f.fir cert (scanFeatures f.fir) dBA dArr dList
      idxBaMk idxArrMk idxNil idxCons baMkEntry arrMkEntry nilEntry consEntry
      baMkCid arrMkCid nilCid consCid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {result : Aiur.Value G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) .byteArray target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.ByteArrayResFacts f.src
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd))
      (· ∈ Correct.closureOfExt f.src root extraSeeds))
    (hnuBA : ctorNoUnboxB f.src f.checked sch.byteArray.mkCtor [] = true)
    (hnuArr : ctorNoUnboxB f.src f.checked sch.byteArray.arrayMkCtor [0] = true)
    (hnuCons : ctorNoUnboxB f.src f.checked sch.list.consCtor [0] = true)
    (hneAlias : (Lam.Erase.Input.ofProgram f.src f.checked).alias sch.list.consCtor ≠ nilCid)
    (acc : Accepted prepared 0 (as.map Value.field) result)
    {shapes : SrcShape.Cert} {dBAShape dArrShape dListShape : Nat}
    (hshape : checkShapeCanonByteArray f.src shapes 0 as.length dBAShape dArrShape dListShape
      sch.byteArray.mkCtor sch.byteArray.arrayMkCtor sch.list.nilCtor sch.list.consCtor = true) :
    GroundedFrontWitness.{w} env limits cfg inp c f ∧
      Correct.keyOf inp.kernel.acc target = some (Correct.keyMap inp.kernel.rd root) ∧
      ∃ (ba : ByteArray) (heap : Aiur.Heap G) (rom : Aiur.ROM G) (vList : Aiur.SourceValue G)
        (rList : Aiur.Value G),
        result = .construct (dataQName dBA) (ctorNameOf idxBaMk baMkEntry.key)
          [.construct (dataQName dArr) (ctorNameOf idxArrMk arrMkEntry.key) [rList]] ∧
        WitnessIO.DataByteListRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
          (ctorNameOf idxCons consEntry.key) heap ba.data.toList vList ∧
        WitnessIO.dataByteListDecode (dataQName dList) (ctorNameOf idxNil nilEntry.key)
          (ctorNameOf idxCons consEntry.key) ZMod.val heap (ba.data.toList.length + 1) vList =
            some ba.data.toList ∧
        WitnessIO.isValidByteList (ba.data.toList.map UInt8.toNat) ∧
        DataByteListRomRel (dataQName dList) (ctorNameOf idxNil nilEntry.key)
          (ctorNameOf idxCons consEntry.key) rom ba.data.toList rList ∧
        Correct.SameDenotation.{w} inp.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.byteArrayE sch.toGrounding (Correct.keyMap inp.kernel.rd) ba.data.toList) := by
  obtain ⟨-, root', hroot', hkey, -, -, -, -, -, -⟩ := groundCheckExt_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  unfold checkShapeCanonByteArray at hshape
  simp only [Bool.and_eq_true] at hshape
  obtain ⟨⟨⟨⟨hcert, hstruct⟩, hdataBA⟩, hdataArr⟩, hdataList⟩ := hshape
  cases hDBA : shapes.datas[dBAShape]? with
  | none => simp [hDBA] at hdataBA
  | some DBA =>
  cases hDArr : shapes.datas[dArrShape]? with
  | none => simp [hDArr] at hdataArr
  | some DArr =>
  cases hDList : shapes.datas[dListShape]? with
  | none => simp [hDList] at hdataList
  | some DList =>
    simp only [hDBA, hDArr, hDList, Bool.and_eq_true, decide_eq_true_eq] at hdataBA hdataArr hdataList
    obtain ⟨⟨hctBA, hplBA⟩, hlsBA⟩ := hdataBA
    obtain ⟨⟨hctArr, hplArr⟩, hlsArr⟩ := hdataArr
    obtain ⟨⟨hctList, hplList⟩, hlsList⟩ := hdataList
    have hroot0 : f.src.roots[0]? = some (target, root') := by
      rw [← List.head?_eq_getElem?]; exact hroot
    have harity : (as.map ZMod.val).length = Correct.arityOf f.src root' := by
      rw [List.length_map]; exact hlen
    have hcov : f.Covered c (0, as.map ZMod.val) :=
      .inl (exactDeclared_of_arity hroot harity)
    obtain ⟨ba, heap, rom, vList, rList, hrEq, hRelH, hDec, hValid, hRomRel, kSrc, val, hrun, hobs⟩ :=
      typed_accepted_byteArray hf hnc hlow prepared hw hexp hret hdecl acc hcov
        (checkShape_of_structRootOk hcert hstruct)
    obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
    have hvalOk : SrcShape.ValOk f.src shapes.sig v (.data dBAShape) := by
      have hst := SrcShape.run_structured_of_check hcert hroot0 hstruct
        (args := (as.map ZMod.val).map Src.Value.lit)
        (by simpa [List.length_map] using SrcShape.argsOk_lits (src := f.src) (sc := shapes) (as.map ZMod.val))
        kSrc
      rcases hst with ht | ⟨v', hv', hok⟩
      · rw [hsrc] at ht; cases ht
      · rw [hsrc] at hv'; cases hv'; exact hok
    -- Unpack `ByteArray.mk (Array.mk vListSrc)` from `ValOk` + `obsByteArray`
    obtain ⟨cBA, lsBA, psBA, fsBA, D1, j1, fl1, hvc, hD1, hct1, hps1, hls1, hfs1⟩ :=
      valOk_data_inv_full hvalOk
    change shapes.datas[dBAShape]? = some D1 at hD1
    rw [hDBA, Option.some.injEq] at hD1; subst hD1
    rw [hlsBA] at hls1; subst hls1
    rw [hplBA] at hps1
    rcases hvc with rfl | ⟨-, -, hlen⟩
    swap
    · rw [hctBA] at hct1
      obtain ⟨-, heq1⟩ := SrcShape.getElem?_singleton_some hct1
      injection heq1 with _ hfl1; subst hfl1
      obtain ⟨_, rfl, _⟩ := hfs1.one_inv
      simp at hlen
    cases psBA with
    | cons _ _ => simp at hps1
    | nil =>
      rw [hctBA] at hct1
      obtain ⟨-, heq1⟩ := SrcShape.getElem?_singleton_some hct1
      injection heq1 with hc1 hfl1; subst hc1; subst hfl1
      obtain ⟨vArr, rfl, hvArr⟩ := hfs1.one_inv
      obtain ⟨cArr, lsArr, psArr, fsArr, D2, j2, fl2, hvc, hD2, hct2, hps2, hls2, hfs2⟩ :=
        valOk_data_inv_full hvArr
      change shapes.datas[dArrShape]? = some D2 at hD2
      rw [hDArr, Option.some.injEq] at hD2; subst hD2
      rw [hlsArr] at hls2; subst hls2
      rw [hplArr] at hps2
      rcases hvc with rfl | ⟨-, rfl, -⟩
      swap
      · simp at hps2
      cases psArr with
      | nil => simp at hps2
      | cons pArr restArr =>
        cases restArr with
        | cons _ _ => simp at hps2
        | nil =>
          rw [hctArr] at hct2
          obtain ⟨-, heq2⟩ := SrcShape.getElem?_singleton_some hct2
          injection heq2 with hc2 hfl2; subst hc2; subst hfl2
          obtain ⟨vListSrc, rfl, hvListSrc⟩ := hfs2.one_inv
          change Correct.obsOf (Lam.Erase.Input.ofProgram f.src f.checked) _ = _ at hobs
          rw [obsOf_con_noUnbox hnuBA] at hobs
          obtain ⟨-, hobsArr⟩ := eraseKept_one_obs hobs
          rw [obsOf_con_noUnbox hnuArr] at hobsArr
          obtain ⟨-, hobsList⟩ := eraseKept_one_obs hobsArr
          obtain ⟨vs, hasL, hAllW8⟩ := byteList_asList?_of_valOk_obs hcert hDList hctList hplList
            hlsList hResC.list.pNil hResC.list.pCons hnuCons hneAlias ba.data.toList vListSrc
            hvListSrc hobsList
          have hasArr : f.src.asArray? (.con sch.byteArray.arrayMkCtor [0] [pArr] [vListSrc]) =
              some vs := by
            simp [Src.Program.asArray?, hResC.pArrMk, hasL, Correct.ExtSchemaP.toGrounding]
          refine ⟨groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey,
            ba, heap, rom, vList, rList, hrEq, hRelH, hDec, hValid, hRomRel, ?_⟩
          intro V _ M φ ρ
          have hg' : Correct.groundCheckExt inp.kernel f.src c.relevance sch
              (List.replicate (as.map ZMod.val).length .nat) .byteArray target extraSeeds =
              .ok sig := by simpa [List.length_map] using hg
          obtain ⟨M', X, -, hc, hL, hN, hSt, hX, -, -, hRel⟩ :=
            groundCheckExt_natArgs_relV hg' hroot hsrc M φ ρ
          obtain ⟨hNatSt, hBA⟩ := hSt
          obtain ⟨ak, lc, hAB, hLC, hPins, hkArrInd, hkArrMk⟩ := hResC.arr
          obtain ⟨ciU8, hfU8, hlU8, htyU8⟩ := hBA.u8.ty
          obtain ⟨ciAI, _, _, hfAI, hlAI, _⟩ := hBA.arrayInd
          obtain ⟨ciAM, _, _, _, hfAM, hlAM, _⟩ := hBA.arrayMk
          obtain ⟨ciBM, _, hfBM, hlBM, htyBM⟩ := hBA.baMk
          obtain ⟨ciN, _, _, hfN, hlN, _⟩ := hBA.list.nilCtor
          obtain ⟨ciK, _, _, _, _, hfK, hlK, _⟩ := hBA.list.consCtor
          obtain ⟨hU8D, hU8U⟩ := const0_mem_univ1_aux M' hfU8 hlU8 htyU8 φ ρ
          cases hRel with
          | @con _ _ _ _ ψ cvC np nf Ps Fs ρc σc Rc _ _ hfC hPl hFl hPs hFs hFitC _ =>
            have hfBM' : (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
                (Correct.closureOfExt f.src root' extraSeeds)).find?
                (Correct.keyMap inp.kernel.rd sch.byteArray.mkCtor) = some ciBM :=
              hfBM
            rw [hfBM'] at hfC
            cases hfC
            cases hPs with
            | nil =>
              cases hFs with
              | @cons _ _ XArr _ hRelArr hFsNil =>
                cases hFsNil
                simp only [List.nil_append, List.foldl_cons, List.foldl_nil] at hX ⊢
                have hCvBM : M'.cval (Correct.keyMap inp.kernel.rd sch.byteArray.mkCtor) ψ =
                    M'.cval (Correct.keyMap inp.kernel.rd sch.byteArray.mkCtor) φ :=
                  hL.cval_params _ _ hfBM' ψ φ (fun q hq => by rw [hlBM] at hq; cases hq)
                simp only [Ix.Kernel.ConstantInfo.toConstantVal] at htyBM
                rw [htyBM] at hFitC
                cases hFitC with
                | cons hDomArr hXArrMem _ =>
                  have hDomArr' : Ix.Kernel.Denotes M'.cval
                      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
                        (Correct.closureOfExt f.src root' extraSeeds)) ψ ρc
                      (.app (.const (Correct.keyMap inp.kernel.rd sch.toGrounding.byteArray.arrayInd) [.zero])
                        (.const (Correct.keyMap inp.kernel.rd (sch.toGrounding.word .w8).ind) []))
                      (Ix.Kernel.SetTheory.app (M'.cval ak.array (fun _ => 0))
                        (M'.cval (Correct.keyMap inp.kernel.rd (sch.toGrounding.word .w8).ind) φ)) := by
                    have hU8eq : M'.cval (Correct.keyMap inp.kernel.rd (sch.toGrounding.word .w8).ind) ψ =
                        M'.cval (Correct.keyMap inp.kernel.rd (sch.toGrounding.word .w8).ind) φ :=
                      hL.cval_params _ _ hfU8 ψ φ (fun q hq => by rw [hlU8] at hq; cases hq)
                    have h1 : Ix.Kernel.Denotes M'.cval
                        (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
                          (Correct.closureOfExt f.src root' extraSeeds)) ψ ρc
                        (.const (Correct.keyMap inp.kernel.rd sch.toGrounding.byteArray.arrayInd) [.zero])
                        (M'.cval ak.array (fun _ => 0)) :=
                      (Grounding.den_const_zero1 (M := M') (φ := ψ) (ρ := ρc) hL.cval_params hfAI hlAI).mpr
                        (by rw [hkArrInd])
                    exact .app h1 (by rw [← hU8eq]; exact (Grounding.den_const0 hfU8 hlU8).mpr rfl)
                  rw [Ix.Kernel.Denotes_functional hDomArr hDomArr'] at hXArrMem
                  obtain ⟨Xs, hXArrEq, hRelVs, _⟩ :=
                    Grounding.array_canon hL hResC.list.eqBasis hResC.list.listBasis hAB hLC hPins
                      hU8U hRelArr hasArr hXArrMem
                  have hNilD : Ix.Kernel.Denotes M'.cval
                      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
                        (Correct.closureOfExt f.src root' extraSeeds)) φ ρ
                      (.const (Correct.keyMap inp.kernel.rd sch.toGrounding.list.nilCtor) [.zero])
                      (M'.cval Ix.Kernel.listNilName (fun _ => 0)) := by
                    have h := (Grounding.den_const_zero1 (M := M') (φ := φ) (ρ := ρ) hL.cval_params hfN hlN).mpr rfl
                    rwa [hResC.list.kNil] at h ⊢
                  have hConsD : Ix.Kernel.Denotes M'.cval
                      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
                        (Correct.closureOfExt f.src root' extraSeeds)) φ ρ
                      (.const (Correct.keyMap inp.kernel.rd sch.toGrounding.list.consCtor) [.zero])
                      (M'.cval Ix.Kernel.listConsName (fun _ => 0)) := by
                    have h := (Grounding.den_const_zero1 (M := M') (φ := φ) (ρ := ρ) hL.cval_params hfK hlK).mpr rfl
                    rwa [hResC.list.kCons] at h ⊢
                  have hListDen := byteListE_den_of_relVs hL hN φ ρ ⟨hNatSt, hBA.u8⟩ hResC.w8
                    hU8D hNilD hConsD hAllW8 hRelVs
                  have hArrMkD : Ix.Kernel.Denotes M'.cval
                      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
                        (Correct.closureOfExt f.src root' extraSeeds)) φ ρ
                      (.const (Correct.keyMap inp.kernel.rd sch.toGrounding.byteArray.arrayMkCtor) [.zero])
                      (M'.cval ak.arrayMk (fun _ => 0)) :=
                    (Grounding.den_const_zero1 (M := M') (φ := φ) (ρ := ρ) hL.cval_params hfAM hlAM).mpr
                      (by rw [hkArrMk])
                  have hEo' : Ix.Kernel.Denotes M'.cval
                      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
                        (Correct.closureOfExt f.src root' extraSeeds)) φ ρ
                      (Grounding.byteArrayE sch.toGrounding (Correct.keyMap inp.kernel.rd) ba.data.toList)
                      (Ix.Kernel.SetTheory.app
                        (M'.cval (Correct.keyMap inp.kernel.rd sch.byteArray.mkCtor) ψ) XArr) := by
                    rw [hCvBM, hXArrEq, Grounding.arraySet]
                    exact .app ((Grounding.den_const0 hfBM hlBM).mpr rfl) (.app (.app hArrMkD hU8D) hListDen)
                  have hS := Grounding.selRetype_selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
                    (Correct.closureOfExt f.src root' extraSeeds)
                  have hden := Grounding.denotes_selRetype hS M.cval φ
                  rw [hc] at hX
                  rw [hc, hden] at hEo'
                  exact ⟨_, hX, hEo'⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_typed_accepted_byteArray` (`S1-07` + `S1-09`). -/
theorem grounded_typed_accepted_byteArray_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits}
    {cfg : Recheck.Config} {inp : Recheck.Input} {c : Recheck.Cert} {f : Recheck.FrontFir}
    (hacc : Src.KernelFront.accept env limits = .ok inp.kernel.acc)
    (hrd : Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance cfg inp c.table c.relevance = true)
    (hf : Recheck.runFir cfg inp.program c = .ok f)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram f.fir cert = true)
    (hlow : TypedLower.lowerProgram f.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {dBA dArr dList idxBaMk idxArrMk idxNil idxCons : Nat}
    {baMkEntry arrMkEntry nilEntry consEntry : Lam.CtorInfo}
    {baMkCid arrMkCid nilCid consCid : Src.CId}
    (hret : lp.exportReps[0]? = some (.data dBA))
    (hdecl : DataByteArrayDecl f.fir cert (scanFeatures f.fir) dBA dArr dList
      idxBaMk idxArrMk idxNil idxCons baMkEntry arrMkEntry nilEntry consEntry
      baMkCid arrMkCid nilCid consCid)
    {sch : Correct.ExtSchemaP} {target : Ixon.Address} {root : Src.CId}
    {extraSeeds : List Src.CId} {sig : List Correct.FoTyExtP × Correct.FoTyExtP}
    {as : List G} {result : Aiur.Value G}
    (hg : Correct.groundCheckExt inp.kernel f.src c.relevance sch
      (List.replicate as.length .nat) .byteArray target extraSeeds = .ok sig)
    (hroot : f.src.roots.head? = some (target, root))
    (hlen : as.length = Correct.arityOf f.src root)
    (hResC : Grounding.ByteArrayResFacts f.src
      (Grounding.selEnv f.src inp.kernel.acc.env (Correct.keyMap inp.kernel.rd)
        (Correct.closureOfExt f.src root extraSeeds))
      sch.toGrounding (Correct.keyMap inp.kernel.rd)
      (Correct.lpsMap inp.kernel.acc.env (Correct.keyMap inp.kernel.rd))
      (· ∈ Correct.closureOfExt f.src root extraSeeds))
    (hnuBA : ctorNoUnboxB f.src f.checked sch.byteArray.mkCtor [] = true)
    (hnuArr : ctorNoUnboxB f.src f.checked sch.byteArray.arrayMkCtor [0] = true)
    (hnuCons : ctorNoUnboxB f.src f.checked sch.list.consCtor [0] = true)
    (hneAlias : (Lam.Erase.Input.ofProgram f.src f.checked).alias sch.list.consCtor ≠ nilCid)
    (acc : Accepted prepared 0 (as.map Value.field) result)
    {shapes : SrcShape.Cert} {dBAShape dArrShape dListShape : Nat}
    (hshape : checkShapeCanonByteArray f.src shapes 0 as.length dBAShape dArrShape dListShape
      sch.byteArray.mkCtor sch.byteArray.arrayMkCtor sch.list.nilCtor sch.list.consCtor = true) :
    GroundedFrontWitness.{u + 1} env limits cfg inp c f ∧
      ∃ ba : ByteArray,
        WitnessIO.isValidByteList (ba.data.toList.map UInt8.toNat) ∧
        StrongModelDenotesEqVSet hΩ inp.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap inp.kernel.rd root) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.byteArrayE sch.toGrounding (Correct.keyMap inp.kernel.rd) ba.data.toList) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hwit, -, ba, _, _, _, _, _, _, _, hValid, _, hsame⟩ :=
    grounded_typed_accepted_byteArray.{u + 1} hacc hrd hcanonRel hf hnc hlow prepared hw hexp hret
      hdecl hg hroot hlen hResC hnuBA hnuArr hnuCons hneAlias acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} inp.kernel.acc
  exact ⟨hwit, ba, hValid, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

end ExtendedGrounding

/-! ## 9. Byte-Level `Driver.frontCertified` End-to-End Grounding (`S1-01` + `S1-06`) -/

/-- **Byte-level end-to-end grounded theorem from `Driver.frontCertified` (`S1-01` + `S1-06`)**:
starting directly from raw `.ixe` closure bytes and equations JSON passed to `Driver.frontCertified`,
extracts Ixon decoding, `KernelFront.accept`, `defaultModeCheck`, `Reading.build`,
`checkCanonicalRelevance`, and `Recheck.runFir` via `Driver.frontCertified_spec`, and composes with
`grounded_typed_accepted_nat` to conclude `SameDenotation` in every `Ix.Kernel.Model V`. -/
theorem grounded_driver_frontCertified_nat {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontCertified bytes equations roots noInlineAddrs limits opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd root) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hrunFir⟩ := Driver.frontCertified_spec hfr
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hrunFir hnc hlow prepared hw hexp hret
      hfn hg hroot hlen acc hshape
  exact ⟨hdec, hmode, hwit, hkey, hsame⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_driver_frontCertified_nat` (`S1-06` + `S1-09`). -/
theorem grounded_driver_frontCertified_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontCertified bytes equations roots noInlineAddrs limits opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hdec, hmode, hwit, -, hsame⟩ :=
    grounded_driver_frontCertified_nat.{u + 1} hfr hnc hlow prepared hw hexp hret hfn hg hroot
      hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hdec, hmode, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- Byte-level end-to-end grounded theorem from `Driver.frontAutoCertified` (`S1-01` + `S1-06`). -/
theorem grounded_driver_frontAutoCertified_nat {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontAutoCertified bytes roots limits noInlineAddrs opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd root) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hrunFir⟩ := Driver.frontAutoCertified_spec hfr
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hrunFir hnc hlow prepared hw hexp hret
      hfn hg hroot hlen acc hshape
  exact ⟨hdec, hmode, hwit, hkey, hsame⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_driver_frontAutoCertified_nat`. -/
theorem grounded_driver_frontAutoCertified_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontAutoCertified bytes roots limits noInlineAddrs opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hdec, hmode, hwit, -, hsame⟩ :=
    grounded_driver_frontAutoCertified_nat.{u + 1} hfr hnc hlow prepared hw hexp hret hfn hg hroot
      hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hdec, hmode, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- Byte-level end-to-end grounded theorem from `Driver.frontGrounded` (`S1-06` + `S1-12`):
in addition to `grounded_driver_frontCertified_nat`, exposes the `Driver.frontGrounded` table
grounding witnesses (`Src.Table.validateGrounded`, no opaque-by-value entries, only grounded
`Resolve` entries, and no guess entries). -/
theorem grounded_driver_frontGrounded_nat {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontGrounded bytes equations roots noInlineAddrs limits opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      (∃ table,
        Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
        Src.Table.validateGrounded fr.cfg.table { fr.input.program with table } = .ok ()) ∧
      (∀ c, fr.levels.src.table.isOpaqueByValue c = false) ∧
      (∀ c r, fr.levels.src.table.resolveOf c = some r → Driver.groundedResolveOk r = true) ∧
      (∀ c, fr.levels.src.table.guessOf c = none) ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd root) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hrunFir, hvg, -, hnoOpAll, hresOk, hnoGuess⟩ :=
    Driver.frontGrounded_spec hfr
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hrunFir hnc hlow prepared hw hexp hret
      hfn hg hroot hlen acc hshape
  exact ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, hkey, hsame⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_driver_frontGrounded_nat`. -/
theorem grounded_driver_frontGrounded_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontGrounded bytes equations roots noInlineAddrs limits opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      (∃ table,
        Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
        Src.Table.validateGrounded fr.cfg.table { fr.input.program with table } = .ok ()) ∧
      (∀ c, fr.levels.src.table.isOpaqueByValue c = false) ∧
      (∀ c r, fr.levels.src.table.resolveOf c = some r → Driver.groundedResolveOk r = true) ∧
      (∀ c, fr.levels.src.table.guessOf c = none) ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, -, hsame⟩ :=
    grounded_driver_frontGrounded_nat.{u + 1} hfr hnc hlow prepared hw hexp hret hfn hg hroot
      hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- Byte-level end-to-end grounded theorem from `Driver.frontAutoGrounded` (`S1-06` + `S1-12`). -/
theorem grounded_driver_frontAutoGrounded_nat {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontAutoGrounded bytes roots limits noInlineAddrs opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      (∃ table,
        Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
        Src.Table.validateGrounded fr.cfg.table { fr.input.program with table } = .ok ()) ∧
      (∀ c, fr.levels.src.table.isOpaqueByValue c = false) ∧
      (∀ c r, fr.levels.src.table.resolveOf c = some r → Driver.groundedResolveOk r = true) ∧
      (∀ c, fr.levels.src.table.guessOf c = none) ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd root) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hrunFir, hvg, -, hnoOpAll, hresOk, hnoGuess⟩ :=
    Driver.frontAutoGrounded_spec hfr
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hrunFir hnc hlow prepared hw hexp hret
      hfn hg hroot hlen acc hshape
  exact ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, hkey, hsame⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_driver_frontAutoGrounded_nat`. -/
theorem grounded_driver_frontAutoGrounded_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontAutoGrounded bytes roots limits noInlineAddrs opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      (∃ table,
        Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
        Src.Table.validateGrounded fr.cfg.table { fr.input.program with table } = .ok ()) ∧
      (∀ c, fr.levels.src.table.isOpaqueByValue c = false) ∧
      (∀ c r, fr.levels.src.table.resolveOf c = some r → Driver.groundedResolveOk r = true) ∧
      (∀ c, fr.levels.src.table.guessOf c = none) ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, -, hsame⟩ :=
    grounded_driver_frontAutoGrounded_nat.{u + 1} hfr hnc hlow prepared hw hexp hret hfn hg hroot
      hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-! ## 10. `resourceModeCheck` Semantic Bridge (`S1-10`) -/

section ResourceModeBridge

private theorem allDefault_forIn_ok {s : IxCK.Resource.Subject}
    (step : Address → Option Bool × Unit → Except String (ForInStep (Option Bool × Unit)))
    (hstep : ∀ a st,
      step a st = match s.store a with
        | some c =>
          match IxCK.Resource.recordWellFormed a c with
          | Except.error err => Except.error err
          | Except.ok _ =>
            match IxCK.Resource.recordDefault c with
            | Except.error err => Except.error err
            | Except.ok v =>
              if v = true then Except.ok (ForInStep.yield (none, ()))
              else Except.ok (ForInStep.done (some false, ()))
        | none => Except.ok (ForInStep.yield (none, ()))) :
    ∀ (xs : List Address) (st res : Option Bool × Unit),
      forIn (m := Except String) xs st step = Except.ok res →
      st = (none, ()) →
      res.1 ≠ some true ∧
      (res.1 = none →
        ∀ a ∈ xs, ∀ c, s.store a = some c →
          IxCK.Resource.recordWellFormed a c = .ok () ∧ IxCK.Resource.recordDefault c = .ok true)
  | [], st, res, h, hst => by
    subst hst
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨?_, ?_⟩
    · intro hc; cases hc
    · intro _ _ ha; cases ha
  | x :: xs, st, res, h, hst => by
    subst hst
    rw [List.forIn_cons, hstep x (none, ())] at h
    cases hx : s.store x with
    | none =>
      rw [hx] at h
      dsimp only at h
      simp only [bind, Except.bind] at h
      obtain ⟨hne, hall⟩ := allDefault_forIn_ok step hstep xs (none, ()) res h rfl
      refine ⟨hne, fun hr a ha c hsc => ?_⟩
      rcases List.mem_cons.mp ha with rfl | htl
      · rw [hx] at hsc; cases hsc
      · exact hall hr a htl c hsc
    | some cx =>
      rw [hx] at h
      dsimp only at h
      cases hwf : IxCK.Resource.recordWellFormed x cx with
      | error _ => rw [hwf] at h; simp [bind, Except.bind] at h
      | ok u =>
        cases u
        rw [hwf] at h
        dsimp only at h
        cases hdef : IxCK.Resource.recordDefault cx with
        | error _ => rw [hdef] at h; simp [bind, Except.bind] at h
        | ok b =>
          rw [hdef] at h
          dsimp only at h
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
              Except.ok.injEq] at h
            subst h
            refine ⟨?_, ?_⟩
            · intro hc; cases hc
            · intro hr; cases hr
          | true =>
            simp only [↓reduceIte, bind, Except.bind] at h
            obtain ⟨hne, hall⟩ := allDefault_forIn_ok step hstep xs (none, ()) res h rfl
            refine ⟨hne, fun hr a ha c hsc => ?_⟩
            rcases List.mem_cons.mp ha with rfl | htl
            · rw [hx] at hsc; injection hsc with hcEq; subst hcEq
              exact ⟨hwf, hdef⟩
            · exact hall hr a htl c hsc

/-- Specification of `IxCK.Resource.allDefault s = .ok true`: the closure walk completed,
the run table is empty, and every record in `(Reading.make s).closure` is both well-formed and
all-default (`recordDefault c = .ok true`). -/
theorem allDefault_spec {s : IxCK.Resource.Subject}
    (h : IxCK.Resource.allDefault s = .ok true) :
    (IxCK.Resource.Reading.make s).walked = true ∧
      s.runTable.isEmpty = true ∧
      ∀ a ∈ (IxCK.Resource.Reading.make s).closure.toList, ∀ c, s.store a = some c →
        IxCK.Resource.recordWellFormed a c = .ok () ∧ IxCK.Resource.recordDefault c = .ok true := by
  unfold IxCK.Resource.allDefault at h
  dsimp only at h
  generalize hcw : IxCK.Resource.closureOf s.store (s.seeds ++ s.runTable ++ s.externs)
      IxCK.Resource.closureFuel = cw at h
  cases hw : cw.2 with
  | false =>
    rw [hw] at h
    simp [pure, Except.pure] at h
  | true =>
    rw [hw] at h
    simp only [↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    rw [← Array.forIn_toList] at h
    split at h
    · cases h
    · rename_i res hloop
      obtain ⟨hne, hall⟩ := allDefault_forIn_ok (s := s) _
        (fun a _ => by
          cases s.store a with
          | none => rfl
          | some c =>
            dsimp only
            cases IxCK.Resource.recordWellFormed a c with
            | error _ => rfl
            | ok _ =>
              dsimp only
              cases IxCK.Resource.recordDefault c <;> rfl) cw.1.toList (none, ()) res hloop rfl
      cases hr : res.1 with
      | some b =>
        rw [hr] at h
        simp only [Except.ok.injEq] at h
        subst h
        exact absurd hr hne
      | none =>
        rw [hr] at h
        simp only [Except.ok.injEq] at h
        have hmakeCl : (IxCK.Resource.Reading.make s).closure = cw.1 := by
          unfold IxCK.Resource.Reading.make; dsimp only; rw [hcw]
        have hmakeWk : (IxCK.Resource.Reading.make s).walked = cw.2 := by
          unfold IxCK.Resource.Reading.make; dsimp only; rw [hcw]
        refine ⟨by rw [hmakeWk, hw], h, ?_⟩
        rw [hmakeCl]
        exact hall hr

/-- Any subject passing `allDefault s = .ok true` with `rolesDisjointOk s = true` and a reading
`Reads lim env s P` is `ModeSafe lim env s` (proved via `F5.unchecked_default_body_ok` + `F4.f4`). -/
theorem allDefault_modeSafe_of_reads {lim : IxCK.Resource.OracleLimits}
    {env : Ix.Kernel.Env .anon} {s : IxCK.Resource.Subject} {P : IxCK.Resource.Prog}
    (hall : IxCK.Resource.allDefault s = .ok true)
    (hrdj : IxCK.Resource.rolesDisjointOk s = true)
    (hreads : IxCK.Resource.Reads lim env s P) :
    IxCK.Resource.ModeSafe lim env s := by
  obtain ⟨_, hrtEmpty, hdefAll⟩ := allDefault_spec hall
  have hroles := IxCK.Resource.Proof.rolesDisjointFromInductives_of_ok hrdj
  obtain ⟨_, rt, hrt, _, _, hfindElim, _, _, _⟩ := IxCK.Resource.Proof.readProg_elim hreads
  have hctors := IxCK.Resource.Proof.readProg_ctorsIndexed hreads hroles
  have hrtNil : rt = #[] := by
    have h0 : (IxCK.Resource.Reading.make s).runTable
        (IxCK.Resource.oracleClassifier env (IxCK.Resource.ctorShapes (IxCK.Resource.Reading.make s)) lim) =
        .ok #[] := by
      unfold IxCK.Resource.Reading.runTable
      dsimp only [IxCK.Resource.Reading.make]
      simp [hrtEmpty]
    rw [h0] at hrt
    exact (Except.ok.inj hrt).symm
  have hModeOk : IxCK.Resource.Proof.ModeOk P := by
    refine ⟨hctors, fun r params res rc rs body hfind => ?_⟩
    obtain ⟨c, hmem, hst, _, hrd⟩ := hfindElim r _ hfind
    refine ⟨(IxCK.Resource.Proof.readDef_body_struct hrt hrd).1,
      (IxCK.Resource.Proof.readDef_body_struct hrt hrd).2, Or.inr ?_⟩
    have hdefC : IxCK.Resource.recordDefault c = .ok true := (hdefAll r.block hmem c hst).2
    have hrtNone : rt.find? (·.1 == r) = none := by rw [hrtNil]; rfl
    have hmd := (IxCK.Resource.Proof.readDef_body_modesDefault hrt hrtNone hst hdefC hrd).2
    exact IxCK.Resource.Proof.unchecked_default_body_ok (bad := #[]) hreads hrt hrtNone hst hdefC hrd
      (fun a c' ha hst' _ => (hdefAll a ha c' hst').2)
      (IxCK.Resource.Proof.termTouchesNonDefault_empty hmd)
  refine ⟨⟨P, hreads⟩, fun P' hreads' _ _ r _ params res rc rs t hfind ext hext h args hinp fuel k => ?_⟩
  have hEq : P' = P := by
    unfold IxCK.Resource.Reads at hreads hreads'
    rw [hreads] at hreads'
    exact (Except.ok.inj hreads').symm
  subst hEq
  exact IxCK.Resource.Proof.f4 P' hModeOk r params res rc rs t hfind ext hext h args hinp fuel k

/-- **Semantic soundness of `Src.KernelFront.resourceModeCheck` (`S1-10`)**:
connects `KernelFront.Proof.resourceModeCheck_spec` directly to `IxCK.Resource.Proof.checkSound`,
`IxCK.Resource.Proof.readsRespectErasure`, and `allDefault_modeSafe_of_reads`. On the slow path the
checked subject has the run table bound: `runTableOf s acc.eqns`, the targets of the closure's
equations whose source record is not all-default, which the reader takes as roots beside the
seeds. -/
theorem resourceModeCheck_sound {acc : Src.KernelFront.Accepted}
    (h : Src.KernelFront.resourceModeCheck acc = .ok ()) :
    let s := Src.KernelFront.resourceSubject acc
    (∀ a c, (a, c) ∈ acc.constants → IxCK.Resource.recordWellFormed a c = .ok ()) ∧
    (∀ lim P, IxCK.Resource.Reads lim acc.env s P → IxCK.Resource.RespectsErasure s P) ∧
    ((IxCK.Resource.allDefault s = .ok true ∧
        ∀ lim P, IxCK.Resource.rolesDisjointOk s = true → IxCK.Resource.Reads lim acc.env s P →
          IxCK.Resource.ModeSafe lim acc.env s) ∨
      ∃ seeds, Src.KernelFront.modeCheckSeeds s = .ok seeds ∧
        IxCK.Resource.ModeSafe Src.KernelFront.modeCheckLimits.oracle acc.env
          { s with seeds, runTable := Src.KernelFront.runTableOf s acc.eqns }) := by
  obtain ⟨hwf, hbranch⟩ := Src.KernelFront.resourceModeCheck_spec h
  refine ⟨hwf, fun lim P hr => IxCK.Resource.Proof.readsRespectErasure lim acc.env _ P hr, ?_⟩
  rcases hbranch with hall | ⟨seeds, n, fp, hseeds, hchk⟩
  · exact .inl ⟨hall, fun lim P hrdj hr => allDefault_modeSafe_of_reads hall hrdj hr⟩
  · exact .inr ⟨seeds, hseeds, IxCK.Resource.Proof.checkSound (fun _ _ => True)
      Src.KernelFront.modeCheckLimits acc.env
      { Src.KernelFront.resourceSubject acc with
        seeds := seeds
        runTable := Src.KernelFront.runTableOf (Src.KernelFront.resourceSubject acc) acc.eqns }
      n fp trivial hchk⟩

/-- **End-to-end `Driver.frontCertified` resource-mode semantic bridge (`S1-10`)**:
connects `Driver.frontCertified`'s `defaultModeCheck` (`resourceModeCheck_spec`) directly to
`IxCK.Resource.Proof.checkSound` and `IxCK.Resource.Proof.readsRespectErasure`! -/
theorem driver_frontCertified_resourceMode_sound {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontCertified bytes equations roots noInlineAddrs limits opts = .ok fr) :
    let acc := fr.input.kernel.acc
    let s := Src.KernelFront.resourceSubject acc
    (∀ a c, (a, c) ∈ acc.constants → IxCK.Resource.recordWellFormed a c = .ok ()) ∧
    (∀ lim P, IxCK.Resource.Reads lim acc.env s P → IxCK.Resource.RespectsErasure s P) ∧
    ((IxCK.Resource.allDefault s = .ok true ∧
        ∀ lim P, IxCK.Resource.rolesDisjointOk s = true → IxCK.Resource.Reads lim acc.env s P →
          IxCK.Resource.ModeSafe lim acc.env s) ∨
      ∃ seeds, Src.KernelFront.modeCheckSeeds s = .ok seeds ∧
        IxCK.Resource.ModeSafe Src.KernelFront.modeCheckLimits.oracle acc.env
          { s with seeds, runTable := Src.KernelFront.runTableOf s acc.eqns }) :=
  resourceModeCheck_sound (Driver.frontCertified_spec hfr).2.2.1

/-- **Unified disjunction-free `ModeSafe` corollary for `Driver.frontCertified` (`S1-10`)**:
collapses both the `allDefault` fast path and the `IxCK.Resource.check` slow path into a single
`IxCK.Resource.ModeSafe` conclusion whenever the closure reads at `modeCheckLimits.oracle` with
`rolesDisjointOk`. The subject is the one the gate decided: on the fast path the
resource subject itself (no run table), on the slow path its checked seeds with the run table
bound to `runTableOf s acc.eqns`, the targets of the closure's equations whose source record is
not all-default, which the reader takes as roots beside the seeds. -/
theorem driver_frontCertified_resourceMode_modeSafe_of_reads {bytes : ByteArray}
    {equations : Lean.Json} {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontCertified bytes equations roots noInlineAddrs limits opts = .ok fr)
    (hrdj : IxCK.Resource.rolesDisjointOk (Src.KernelFront.resourceSubject fr.input.kernel.acc) = true)
    (hreads : ∃ P, IxCK.Resource.Reads Src.KernelFront.modeCheckLimits.oracle fr.input.kernel.acc.env
      (Src.KernelFront.resourceSubject fr.input.kernel.acc) P) :
    ∃ seeds rt,
      ((seeds = (Src.KernelFront.resourceSubject fr.input.kernel.acc).seeds ∧
          rt = (Src.KernelFront.resourceSubject fr.input.kernel.acc).runTable) ∨
        (Src.KernelFront.modeCheckSeeds (Src.KernelFront.resourceSubject fr.input.kernel.acc) =
            .ok seeds ∧
          rt = Src.KernelFront.runTableOf (Src.KernelFront.resourceSubject fr.input.kernel.acc)
            fr.input.kernel.acc.eqns)) ∧
      IxCK.Resource.ModeSafe Src.KernelFront.modeCheckLimits.oracle fr.input.kernel.acc.env
        { Src.KernelFront.resourceSubject fr.input.kernel.acc with seeds, runTable := rt } := by
  obtain ⟨-, -, hdisj⟩ := driver_frontCertified_resourceMode_sound hfr
  rcases hdisj with ⟨_, hfast⟩ | ⟨seeds, hseeds, hsafe⟩
  · obtain ⟨P, hP⟩ := hreads
    exact ⟨(Src.KernelFront.resourceSubject fr.input.kernel.acc).seeds,
      (Src.KernelFront.resourceSubject fr.input.kernel.acc).runTable, .inl ⟨rfl, rfl⟩,
      hfast _ P hrdj hP⟩
  · exact ⟨seeds, _, .inr ⟨hseeds, rfl⟩, hsafe⟩

end ResourceModeBridge

/-! ## 11. Pin-Independence (`S1-12`) & Guess-Completeness (`S1-11`) Composition -/

section PinsAndGuess

/-- **Pin-independence of grounded compilation (`S1-12`)**:
composes `groundCheck_spec`, `CsimpQuot.pins_verified_by_groundCheckWPP`,
`CsimpQuot.pins_verified_by_groundCheck`, and `CsimpQuot.groundCheck_pins_invariant` to prove
that hardcoded hashes in `KernelFront.pinsOfTable` / `Src.Pins` are completely outside the TCB:
1. Every pinned constant (`Nat`, `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false`, `Eq`, `.prim`
   ops, and every `.word` tower/bridge/statement) has its kernel declaration and type directly
   verified against `selEnv src k.acc.env (keyMap k.rd) (closureOf src root)`.
2. Swapping `src.known.pins` to ANY `pins' : Src.Pins` leaves `IxCC.Grounding.groundCheck`
   literally unchanged. -/
theorem grounded_pins_independent_of_source {k : Src.KernelFront.Kernel} {src : Src.Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : Correct.View}
    {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k src checked ann view target = .ok abi)
    (hroot : src.roots.head? = some (target, root)) :
    Grounding.PinsVerifiedWPP src
      (Grounding.selEnv src k.acc.env (Correct.keyMap k.rd) (Correct.closureOf src root))
      (Correct.keyMap k.rd)
      (Correct.lpsMap k.acc.env (Correct.keyMap k.rd))
      (Correct.closureOf src root) ∧
    ∀ (pins' : Src.Pins) (env : Grounding.KEnv) (κ : Src.CId → Grounding.KKey)
      (lpsOf : Src.CId → List Nat) (Sl : List Src.CId),
      Grounding.groundCheck { src with known := { src.known with pins := pins' } }
          env κ lpsOf ann Sl =
        Grounding.groundCheck src env κ lpsOf ann Sl := by
  obtain ⟨root', _, hroot', -, -, -, hG, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  exact ⟨Grounding.pins_verified_by_groundCheckWPP hG.check,
    fun pins' env κ lpsOf Sl => Grounding.groundCheck_pins_invariant src pins' env κ lpsOf ann Sl⟩

/-- **`S1-12` TCB elimination export (`pins_tcb_eliminated`)**:
alias of `Correct.pins_independent_of_source` proving that once `Correct.groundCheck` accepts,
every pinned constant is verified directly in `k.acc.env` and `IxCC.Grounding.groundCheck` is
invariant under replacing `src.known.pins` with any `pins' : Src.Pins`. -/
theorem pins_tcb_eliminated {k : Src.KernelFront.Kernel} {src : Src.Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : Correct.View}
    {target : Ixon.Address} {abi : Correct.Abi}
    (hg : Correct.groundCheck k src checked ann view target = .ok abi) :
    (∃ (κ : Src.CId → Grounding.KKey) (lpsOf : Src.CId → List Nat) (Sl : List Src.CId),
      Grounding.PinsVerifiedWPP src (Grounding.selEnv src k.acc.env κ Sl) κ lpsOf Sl) ∧
    (∀ (pins' : Src.Pins) (env : Grounding.KEnv) (κ : Src.CId → Grounding.KKey)
      (lpsOf : Src.CId → List Nat) (Sl : List Src.CId),
      Grounding.groundCheck { src with known := { src.known with pins := pins' } }
          env κ lpsOf ann Sl =
        Grounding.groundCheck src env κ lpsOf ann Sl) :=
  Correct.pins_independent_of_source hg

/-- **`S1-12` Direct `groundCheck` pin-source independence (`groundCheck_independent_of_pins_source`)**:
for any `src`, replacing `src.known.pins` with ANY `pins' : Src.Pins` preserves
`IxCC.Grounding.groundCheck` identically and verifies `Grounding.PinsVerifiedBase` directly
against `env` via `CsimpQuot.pins_verified_by_groundCheck`. -/
theorem groundCheck_independent_of_pins_source (src : Src.Program) (pins' : Src.Pins)
    (env : Grounding.KEnv) (κ : Src.CId → Grounding.KKey) (lpsOf : Src.CId → List Nat)
    (ann : Src.Relevance.Ann) (Sl : List Src.CId)
    (h : Grounding.groundCheck src env κ lpsOf ann Sl = true) :
    Grounding.groundCheck { src with known := { src.known with pins := pins' } }
        env κ lpsOf ann Sl = true ∧
      Grounding.PinsVerifiedBase src env κ Sl := by
  refine ⟨?_, Grounding.pins_verified_by_groundCheck h⟩
  rw [Grounding.groundCheck_pins_invariant]
  exact h

/-- **End-to-end grounded guess-completeness over `Recheck.runFir` (`S1-11`)**:
composes `KernelFront.accept` (via `acceptedEnv_strongModel`, eliminating any abstract `Model`
parameter!), `Recheck.runFir` → `Recheck.front_table_guess_validated` (from `GuessBridge`),
and `IxCCGrounding.Guess.runG_guess_complete_of_cert`:
for every complete `guess` entry in the certificate-rebuilt table `t` (`f.src.table.guess = t.guess`),
the checker **must accept** the true witness `v_true` (`b = true`, `vRes = .con boolTrueC [] [] []`,
and `Src.RunG { P with table := t } ls cid xs v_true`), ruling out the `checker _ _ := false`
obstruction end-to-end! -/
theorem grounded_guess_complete_of_cert (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {t : Src.Table} (ht : Src.Table.ofCert cfg.table P c.table = .ok t)
    {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {S : Src.CId → Prop} {Ok : Src.CId → Src.Levels → Prop}
    {ls : Src.Levels} {cid : Src.CId} {g : Src.GuessEntry} {xs : List Src.Value}
    {v_true vRes : Src.Value} {b : Bool} {kf kc : Nat}
    (hg : f.src.table.guessOf cid = some g)
    (hComp : g.comp?.isSome = true)
    (hEnvCorr : Grounding.Guess.GuessEnvCorr { P with table := t } k.acc.env κ (lpsOf cid)
      cid g.checker g.thm g.comp? ∧ lpsOf g.checker = lpsOf cid)
    (hBoolF : Grounding.Guess.GuessBoolFalseBasis k.acc.env)
    (hbfPin : ∀ boolFalseC, P.known.boolFalse = some boolFalseC →
      κ boolFalseC = Ix.Kernel.boolFalseName)
    (hlen : xs.length = g.arity)
    (hSubj : Src.runAt { P with table := t } kf ls cid xs = .ok v_true)
    (hChkTerm : Src.runAt { P with table := t } kc ls g.checker (xs ++ [v_true]) = .ok vRes)
    (hAsBool : ({ P with table := t } : Src.Program).asBool? vRes = some b)
    (hModelHyps : ∀ (M : Ix.Kernel.Model V k.acc.env),
      (∀ k', Grounding.AllP M { P with table := t } κ lpsOf S Ok k') ∧
      Grounding.Guess.DomDenEq M { P with table := t } κ (lpsOf cid) ∧
      (∀ (d : Src.CId) (ls' : Src.Levels) (φ' : Ix.Kernel.LevelParam → Nat)
          (ρ0' : Ix.Kernel.BVarIdx → V) (Xs' : List V) (TR' : V),
        Grounding.LvAt φ' (lpsOf d) ls' → Grounding.Guess.CallFits M κ d φ' ρ0' Xs' TR' →
        S d ∧ Ok d ls' ∧ Grounding.AppChain (M.cval (κ d) φ') Xs') ∧
      ∃ (φ : Ix.Kernel.LevelParam → Nat) (ρ0 : Ix.Kernel.BVarIdx → V) (Xs : List V) (TR : V),
        M.cval Ix.Kernel.boolTrueName φ ≠ M.cval Ix.Kernel.boolFalseName φ ∧
        Grounding.LvAt φ (lpsOf cid) ls ∧
        Grounding.RelVs M { P with table := t } κ lpsOf S Ok xs Xs ∧
        Grounding.Guess.CallFits M κ cid φ ρ0 Xs TR) :
    f.src.table.guess = t.guess ∧
    (∀ cid' g', f.src.table.guessOf cid' = some g' → Src.Table.Guess.validateGuess P cid' g' = .ok ()) ∧
    ∃ boolTrueC cv,
      P.known.boolTrue = some boolTrueC ∧
      b = true ∧
      vRes = .con boolTrueC [] [] [] ∧
      Src.evalConst { P with table := t } kc ls g.checker = .ok cv ∧
      Src.applyAll { P with table := t } kc cv ((xs ++ [v_true]).map .val) =
        .ok (.con boolTrueC [] [] []) ∧
      Src.runAt { P with table := t } kc ls g.checker (xs ++ [v_true]) =
        .ok (.con boolTrueC [] [] []) ∧
      Src.RunG { P with table := t } ls cid xs v_true := by
  obtain ⟨t', ht', hgtEq, hValAll⟩ := Recheck.front_table_guess_validated (Recheck.runFir_spec hf).1
  have htEq : t' = t := by rw [ht'] at ht; exact Except.ok.inj ht
  subst htEq
  have hgT : t'.guessOf cid = some g := by
    unfold Src.Table.guessOf at hg ⊢
    rwa [← hgtEq]
  obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
  obtain ⟨hAll, hDom, hSrcOk, φ, ρ0, Xs, TR, hBoolNe, hlv, hxs, hfit⟩ := hModelHyps sm.model
  refine ⟨hgtEq, hValAll, ?_⟩
  exact Grounding.Guess.runG_guess_complete_of_cert (M := sm.model) ht' hAll hgT hComp
    hEnvCorr hDom hBoolF hbfPin hSrcOk hBoolNe hlv hxs hlen hfit hSubj hChkTerm hAsBool

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_guess_complete_of_cert` (`S1-11` + `S1-09`). -/
theorem grounded_guess_complete_of_cert_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {t : Src.Table} (ht : Src.Table.ofCert cfg.table P c.table = .ok t)
    {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {S : Src.CId → Prop} {Ok : Src.CId → Src.Levels → Prop}
    {ls : Src.Levels} {cid : Src.CId} {g : Src.GuessEntry} {xs : List Src.Value}
    {v_true vRes : Src.Value} {b : Bool} {kf kc : Nat}
    (hg : f.src.table.guessOf cid = some g)
    (hComp : g.comp?.isSome = true)
    (hEnvCorr : Grounding.Guess.GuessEnvCorr { P with table := t } k.acc.env κ (lpsOf cid)
      cid g.checker g.thm g.comp? ∧ lpsOf g.checker = lpsOf cid)
    (hBoolF : Grounding.Guess.GuessBoolFalseBasis k.acc.env)
    (hbfPin : ∀ boolFalseC, P.known.boolFalse = some boolFalseC →
      κ boolFalseC = Ix.Kernel.boolFalseName)
    (hlen : xs.length = g.arity)
    (hSubj : Src.runAt { P with table := t } kf ls cid xs = .ok v_true)
    (hChkTerm : Src.runAt { P with table := t } kc ls g.checker (xs ++ [v_true]) = .ok vRes)
    (hAsBool : ({ P with table := t } : Src.Program).asBool? vRes = some b)
    (hModelHyps :
      let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      ∀ (M : Ix.Kernel.Model Ix.Kernel.VSet.{u} k.acc.env),
        (∀ k', Grounding.AllP M { P with table := t } κ lpsOf S Ok k') ∧
        Grounding.Guess.DomDenEq M { P with table := t } κ (lpsOf cid) ∧
        (∀ (d : Src.CId) (ls' : Src.Levels) (φ' : Ix.Kernel.LevelParam → Nat)
            (ρ0' : Ix.Kernel.BVarIdx → Ix.Kernel.VSet.{u}) (Xs' : List Ix.Kernel.VSet.{u})
            (TR' : Ix.Kernel.VSet.{u}),
          Grounding.LvAt φ' (lpsOf d) ls' → Grounding.Guess.CallFits M κ d φ' ρ0' Xs' TR' →
          S d ∧ Ok d ls' ∧ Grounding.AppChain (M.cval (κ d) φ') Xs') ∧
        ∃ (φ : Ix.Kernel.LevelParam → Nat) (ρ0 : Ix.Kernel.BVarIdx → Ix.Kernel.VSet.{u})
            (Xs : List Ix.Kernel.VSet.{u}) (TR : Ix.Kernel.VSet.{u}),
          M.cval Ix.Kernel.boolTrueName φ ≠ M.cval Ix.Kernel.boolFalseName φ ∧
          Grounding.LvAt φ (lpsOf cid) ls ∧
          Grounding.RelVs M { P with table := t } κ lpsOf S Ok xs Xs ∧
          Grounding.Guess.CallFits M κ cid φ ρ0 Xs TR) :
    f.src.table.guess = t.guess ∧
    (∀ cid' g', f.src.table.guessOf cid' = some g' → Src.Table.Guess.validateGuess P cid' g' = .ok ()) ∧
    ∃ boolTrueC cv,
      P.known.boolTrue = some boolTrueC ∧
      b = true ∧
      vRes = .con boolTrueC [] [] [] ∧
      Src.evalConst { P with table := t } kc ls g.checker = .ok cv ∧
      Src.applyAll { P with table := t } kc cv ((xs ++ [v_true]).map .val) =
        .ok (.con boolTrueC [] [] []) ∧
      Src.runAt { P with table := t } kc ls g.checker (xs ++ [v_true]) =
        .ok (.con boolTrueC [] [] []) ∧
      Src.RunG { P with table := t } ls cid xs v_true := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_guess_complete_of_cert Ix.Kernel.VSet.{u} hf ht hg hComp hEnvCorr hBoolF
    hbfPin hlen hSubj hChkTerm hAsBool hModelHyps

/-- **End-to-end grounded guess-completeness all the way into `Fir.run` (`S1-11` + `GuessBridge`)**:
composes `acceptedEnv_strongModel` + `IxCCGrounding.Guess.runG_guess_complete_of_relV` directly on
`f.src` + `Recheck.front_fir_guess_forward` (from `IxCC.Recheck.Proof.GuessBridge`) to prove that
a forward-complete guess entry at root 0 accepts the true witness `v_true`, admits `Src.RunG`,
and compiles forward across `Recheck.runFir` into `Fir.run` with `Fir.Proof.VR` and equal
observations! -/
theorem grounded_guess_complete_to_fir (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {target : Ixon.Address} {root : Src.CId} {gExp : Fir.FunId}
    (hsrc : f.src.roots[0]? = some (target, root))
    (hexp : f.fir.exports[0]? = some gExp)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : Recheck.StructuredArgs f srcArgs firArgs)
    (hexact : Recheck.ExactDeclaredFO f.src 0 firArgs.length)
    (hAgree : Recheck.GuessObsAgree f.src f.srcObs)
    {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {S : Src.CId → Prop} {Ok : Src.CId → Src.Levels → Prop}
    {g : Src.GuessEntry} {v_true vRes : Src.Value} {b : Bool} {kf kc : Nat}
    (hg : f.src.table.guessOf root = some g)
    (hvc : Src.Table.Guess.validateGuessComplete f.src root g = .ok ())
    (hEnvCorr : Grounding.Guess.GuessEnvCorr f.src k.acc.env κ (lpsOf root)
      root g.checker g.thm g.comp? ∧ lpsOf g.checker = lpsOf root)
    (hBoolF : Grounding.Guess.GuessBoolFalseBasis k.acc.env)
    (hbfPin : ∀ boolFalseC, f.src.known.boolFalse = some boolFalseC →
      κ boolFalseC = Ix.Kernel.boolFalseName)
    (hlen : srcArgs.length = g.arity)
    (hSubj : Src.run f.src kf root srcArgs = .ok v_true)
    (hChkTerm : Src.run f.src kc g.checker (srcArgs ++ [v_true]) = .ok vRes)
    (hAsBool : f.src.asBool? vRes = some b)
    (hModelHyps : ∀ (M : Ix.Kernel.Model V k.acc.env),
      (∀ k', Grounding.AllP M f.src κ lpsOf S Ok k') ∧
      Grounding.Guess.DomDenEq M f.src κ (lpsOf root) ∧
      (∀ (d : Src.CId) (ls' : Src.Levels) (φ' : Ix.Kernel.LevelParam → Nat)
          (ρ0' : Ix.Kernel.BVarIdx → V) (Xs' : List V) (TR' : V),
        Grounding.LvAt φ' (lpsOf d) ls' → Grounding.Guess.CallFits M κ d φ' ρ0' Xs' TR' →
        S d ∧ Ok d ls' ∧ Grounding.AppChain (M.cval (κ d) φ') Xs') ∧
      ∃ (φ : Ix.Kernel.LevelParam → Nat) (ρ0 : Ix.Kernel.BVarIdx → V) (Xs : List V) (TR : V),
        M.cval Ix.Kernel.boolTrueName φ ≠ M.cval Ix.Kernel.boolFalseName φ ∧
        Grounding.LvAt φ (lpsOf root) [] ∧
        Grounding.RelVs M f.src κ lpsOf S Ok srcArgs Xs ∧
        Grounding.Guess.CallFits M κ root φ ρ0 Xs TR) :
    (∃ boolTrueC,
      f.src.known.boolTrue = some boolTrueC ∧
      b = true ∧
      vRes = .con boolTrueC [] [] [] ∧
      Src.run f.src kc g.checker (srcArgs ++ [v_true]) = .ok (.con boolTrueC [] [] []) ∧
      Src.RunG f.src [] root srcArgs v_true) ∧
    (∃ kFir vAnf w, Fir.run f.fir kFir gExp firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs v_true = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors) := by
  obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
  obtain ⟨hAll, hDom, hSrcOk, φ, ρ0, Xs, TR, hBoolNe, hlv, hxs, hfit⟩ := hModelHyps sm.model
  have hlenXs : Xs.length = g.arity := by
    rw [Grounding.Guess.valDenList_length (Grounding.Guess.valDenList_of_relVs hxs), hlen]
  obtain ⟨_, _, _, _, hfitC⟩ :=
    Grounding.Guess.validateGuessComplete_ground sm.model hvc hEnvCorr.1 hDom hlenXs hfit
  obtain ⟨fv, hevF, happF⟩ := Grounding.Guess.runAt_eq_ok_iff.mp hSubj
  obtain ⟨hSf, hOkf, hChainF⟩ := hSrcOk root [] φ ρ0 Xs TR hlv hfit
  have hfv := (hAll kf).evalConst [] root fv φ hevF hSf hOkf hlv
  have hv_true := (hAll kf).applyAll fv (srcArgs.map .val) v_true (sm.model.cval (κ root) φ) Xs
    happF hfv (Grounding.Guess.relSlots_of_relVs hxs) hChainF
  have hChkOk := hSrcOk g.checker [] φ ρ0 (Xs ++ [Xs.foldl Ix.Kernel.SetTheory.app (sm.model.cval (κ root) φ)])
    (sm.model.cval Grounding.Guess.boolKey φ) (by rwa [hEnvCorr.2]) hfitC
  obtain ⟨boolTrueC, _, hbt, hbTrue, hvResEq, _, _, hChkTrue, hRunG⟩ :=
    Grounding.Guess.runG_guess_complete_of_relV sm.model hAll hg hvc hEnvCorr.1 hEnvCorr.2
      hDom hBoolF hbfPin hBoolNe hlv hxs hlen hfit hChkOk hv_true hChkTerm hAsBool
  exact ⟨⟨boolTrueC, hbt, hbTrue, hvResEq, hChkTrue, hRunG⟩,
    Recheck.front_fir_guess_forward hf hsrc hexp hargs hexact hAgree hRunG⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_guess_complete_to_fir` (`S1-11` + `S1-09`). -/
theorem grounded_guess_complete_to_fir_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {target : Ixon.Address} {root : Src.CId} {gExp : Fir.FunId}
    (hsrc : f.src.roots[0]? = some (target, root))
    (hexp : f.fir.exports[0]? = some gExp)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : Recheck.StructuredArgs f srcArgs firArgs)
    (hexact : Recheck.ExactDeclaredFO f.src 0 firArgs.length)
    (hAgree : Recheck.GuessObsAgree f.src f.srcObs)
    {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {S : Src.CId → Prop} {Ok : Src.CId → Src.Levels → Prop}
    {g : Src.GuessEntry} {v_true vRes : Src.Value} {b : Bool} {kf kc : Nat}
    (hg : f.src.table.guessOf root = some g)
    (hvc : Src.Table.Guess.validateGuessComplete f.src root g = .ok ())
    (hEnvCorr : Grounding.Guess.GuessEnvCorr f.src k.acc.env κ (lpsOf root)
      root g.checker g.thm g.comp? ∧ lpsOf g.checker = lpsOf root)
    (hBoolF : Grounding.Guess.GuessBoolFalseBasis k.acc.env)
    (hbfPin : ∀ boolFalseC, f.src.known.boolFalse = some boolFalseC →
      κ boolFalseC = Ix.Kernel.boolFalseName)
    (hlen : srcArgs.length = g.arity)
    (hSubj : Src.run f.src kf root srcArgs = .ok v_true)
    (hChkTerm : Src.run f.src kc g.checker (srcArgs ++ [v_true]) = .ok vRes)
    (hAsBool : f.src.asBool? vRes = some b)
    (hModelHyps :
      let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      ∀ (M : Ix.Kernel.Model Ix.Kernel.VSet.{u} k.acc.env),
        (∀ k', Grounding.AllP M f.src κ lpsOf S Ok k') ∧
        Grounding.Guess.DomDenEq M f.src κ (lpsOf root) ∧
        (∀ (d : Src.CId) (ls' : Src.Levels) (φ' : Ix.Kernel.LevelParam → Nat)
            (ρ0' : Ix.Kernel.BVarIdx → Ix.Kernel.VSet.{u}) (Xs' : List Ix.Kernel.VSet.{u})
            (TR' : Ix.Kernel.VSet.{u}),
          Grounding.LvAt φ' (lpsOf d) ls' → Grounding.Guess.CallFits M κ d φ' ρ0' Xs' TR' →
          S d ∧ Ok d ls' ∧ Grounding.AppChain (M.cval (κ d) φ') Xs') ∧
        ∃ (φ : Ix.Kernel.LevelParam → Nat) (ρ0 : Ix.Kernel.BVarIdx → Ix.Kernel.VSet.{u})
            (Xs : List Ix.Kernel.VSet.{u}) (TR : Ix.Kernel.VSet.{u}),
          M.cval Ix.Kernel.boolTrueName φ ≠ M.cval Ix.Kernel.boolFalseName φ ∧
          Grounding.LvAt φ (lpsOf root) [] ∧
          Grounding.RelVs M f.src κ lpsOf S Ok srcArgs Xs ∧
          Grounding.Guess.CallFits M κ root φ ρ0 Xs TR) :
    (∃ boolTrueC,
      f.src.known.boolTrue = some boolTrueC ∧
      b = true ∧
      vRes = .con boolTrueC [] [] [] ∧
      Src.run f.src kc g.checker (srcArgs ++ [v_true]) = .ok (.con boolTrueC [] [] []) ∧
      Src.RunG f.src [] root srcArgs v_true) ∧
    (∃ kFir vAnf w, Fir.run f.fir kFir gExp firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs v_true = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_guess_complete_to_fir Ix.Kernel.VSet.{u} hf hsrc hexp hargs hexact hAgree hg hvc
    hEnvCorr hBoolF hbfPin hlen hSubj hChkTerm hAsBool hModelHyps

end PinsAndGuess

/-! ## 12. Axiom Footprint Pins -/

/--
info: 'IxCC.AiurBackend.GroundCompose.returnsCanon_of_checkShapeCanonNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms returnsCanon_of_checkShapeCanonNat

/--
info: 'IxCC.AiurBackend.GroundCompose.returnsCanon_of_checkShapeCanonEnum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms returnsCanon_of_checkShapeCanonEnum

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat_defEq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_nat_defEq_eq

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat_defEq_eq_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_nat_defEq_eq_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_enum

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_enum_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_enum_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_accepted_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_accepted_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_src_to_fir_forward_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_src_to_fir_forward_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_src_to_fir_forward_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_src_to_fir_forward_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_src_to_fir_forward_nat_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_src_to_fir_forward_nat_of_shape

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_ext_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_ext_sameDenotation

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_word

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_word_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_word_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_natTuple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_natTuple

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_natTuple_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_natTuple_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_optionNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_optionNat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_optionNat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_optionNat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_byteList

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteList_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_byteList_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteArray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_byteArray

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteArray_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_byteArray_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontCertified_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontCertified_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontCertified_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontCertified_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoCertified_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontAutoCertified_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoCertified_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontAutoCertified_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontGrounded_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontGrounded_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontGrounded_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontGrounded_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoGrounded_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontAutoGrounded_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoGrounded_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontAutoGrounded_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.resourceModeCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms resourceModeCheck_sound

/--
info: 'IxCC.AiurBackend.GroundCompose.driver_frontCertified_resourceMode_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms driver_frontCertified_resourceMode_sound

/--
info: 'IxCC.AiurBackend.GroundCompose.driver_frontCertified_resourceMode_modeSafe_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms driver_frontCertified_resourceMode_modeSafe_of_reads

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_pins_independent_of_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_pins_independent_of_source

/--
info: 'IxCC.AiurBackend.GroundCompose.pins_tcb_eliminated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pins_tcb_eliminated

/--
info: 'IxCC.AiurBackend.GroundCompose.groundCheck_independent_of_pins_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms groundCheck_independent_of_pins_source

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_guess_complete_of_cert

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_of_cert_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_guess_complete_of_cert_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_to_fir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_guess_complete_to_fir

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_to_fir_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_guess_complete_to_fir_VSet

end IxCC.AiurBackend.GroundCompose
