import IxCCAiur.Progress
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

set_option autoImplicit false

namespace IxCC.AiurBackend.GroundCompose

open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Progress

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
  have hN' := (Grounding.coreFacts_of_checkWPL hG.check).2.1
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


end IxCC.AiurBackend.GroundCompose
