module

public import IxCK.Kernel.Model.Inductives.BlockDeclRun

public section

/-!
# The nested recursors' stage: the facts beside the class induction

The facts the recursors' stage (`nestedRecStage`, `DeclBlockStep.lean`)
reads beside the class induction, one producer each, at the target
check's run (`TargetRecRun`).
-/

namespace Ix.Kernel

variable {md : Mode}

/-! ## `hnd`: the family's names are distinct -/

/-- **`hnd` at any majors**: the stored family's names are distinct —
positionally the records' (`recStageG_recNames`), which the pins record
as distinct (`RecPinsF.nodup`). -/
theorem recStageG_nodup {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} {env : (Env md)} {p : (BlockParts md)}
    {cvTas : List (ConstantVal md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))} {mem : Nat → Prop}
    (h : RecStageG ops env p cvTas ctorsAs rs mem) : (rs.map (·.1.name)).Nodup := by
  obtain ⟨hpins, hlenR, hall⟩ := recStageG_recNames h
  have hmap : rs.map (·.1.name) = p.recs.map (·.cvR.name) := by
    refine List.ext_getElem? (fun i => ?_)
    by_cases hi : i < p.recs.length
    · obtain ⟨rc, r, hrc, hr, hname, -, -, -⟩ := hall i hi
      simp only [List.getElem?_map, hrc, hr, Option.map_some]
      rw [hname]
    · rw [List.getElem?_eq_none (by simp only [List.length_map, hlenR]; omega),
        List.getElem?_eq_none (by simp only [List.length_map]; omega)]
  rw [hmap]
  exact hpins.nodup

/-! ## A `.nested` firing's pins mention no empty slot

The pins are the major domain's parameter arguments (lowered), read off
the STORED recursor type, which is annotated and so mentions no empty
projection slot (`recStage_cvFacts`). -/

namespace Expr

variable {T : Key md} {i : Nat}

/-- Lifting the loose variables creates no `.proj` node. -/
theorem NoProjAt.of_liftLooseBVars {k : Nat} :
    ∀ {e : (Expr md)} {c : Nat}, NoProjAt T i (e.liftLooseBVars k c) → NoProjAt T i e := by
  intro e
  induction e with
  | bvar j => intro _ _; simp
  | fvar idx ty ih => intro c h; simpa [Expr.liftLooseBVars] using h
  | sort u => intro _ _; simp
  | const n us => intro _ _; simp
  | lit l => intro _ _; simp
  | app f a ihf iha =>
    intro c h
    simp only [Expr.liftLooseBVars, noProjAt_app] at h
    exact noProjAt_app.mpr ⟨ihf h.1, iha h.2⟩
  | lam ty b m ihty ihb =>
    intro c h
    simp only [Expr.liftLooseBVars, noProjAt_lam] at h
    exact noProjAt_lam.mpr ⟨ihty h.1, ihb h.2⟩
  | forallE ty b m ihty ihb =>
    intro c h
    simp only [Expr.liftLooseBVars, noProjAt_forallE] at h
    exact noProjAt_forallE.mpr ⟨ihty h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro c h
    simp only [Expr.liftLooseBVars, noProjAt_letE] at h
    exact noProjAt_letE.mpr ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj s j e ih =>
    intro c h
    simp only [Expr.liftLooseBVars, noProjAt_proj] at h
    exact noProjAt_proj.mpr ⟨h.1, ih h.2⟩

end Expr

end Ix.Kernel

namespace Ix.Kernel.Model
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (CheckMode Env Expr Level ConstantVal ConstantInfo BlockParts TargetMajor)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-! ## `ctorsIn`, `ctor`: the carried constructors are stored at the major's parameter count

At a member major, the constructors' core record (`BlockCtorsCore`); at
an outside major, the carrier's coverage of the container's block
(`tgtOutCls_of`: the recorded constructors ARE the ones the target
check read off the environment). -/

section Ctors

variable {F : Nat} {envC : (Env md)} {pp : (BlockParts md)} {cvTas : List (ConstantVal md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))} {nested : Bool}
  {block : List (ConstantInfo md)} {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
  {mpC : EnvModelM V μ envC} {pk : Nat → BlockMemberPick md} {uOfD : Nat → (LevelParam → Nat) → Nat}
  {ppsOf : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)} {isRec : Bool}
  {A : Nat → (LevelParam → Nat) → AnnotTerm}

/-- **`ctor` from the constructors' storage**: carried constructors
stored at the major's parameter count have their types bound (the
environment's well-formedness) and read (`EnvModelM.type_reads`).  Any
recursor stage whose carried constructors are stored has `ctor`. -/
theorem tgtRecCtor_seam_of_find {envC : (Env md)} {mpC : EnvModelM V μ envC}
    {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}
    (hfind0 : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name
          = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) :
    ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2) ∧
        ConstsBound envC cA.1.type ∧
        ∀ ψ : LevelParam → Nat,
          denoteMeta mpC.base2.acval envC ψ 0 cA.1.type
            = some (blockRecCtorTy mpC.base2.acval envC (tgtRs out) j i ψ) := by
  intro j r hr i cA hcA
  have hfind := hfind0 j r hr i cA hcA
  have hmem := List.mem_of_find?_eq_some hfind
  have hwfC := mpC.base2.wf _ hmem
  have hrd : (tgtRs out).getD j default = r := by rw [List.getD_eq_getElem?_getD, hr]; rfl
  have hsel : (((tgtRs out).getD j default).2.2.2.getD i default) = cA := by
    rw [hrd, List.getD_eq_getElem?_getD, hcA]; rfl
  refine ⟨hfind, constsBound_of_constsResolve _ hwfC.2.2.1, fun ψ => ?_⟩
  obtain ⟨ta, hta⟩ := mpC.type_reads _ hmem ψ
  change denoteMeta mpC.base2.acval envC ψ 0 cA.1.type = some ta at hta
  rw [blockRecCtorTy, hsel, hta]
  rfl

end Ctors


section Pins

variable {F : Nat} {envC : (Env md)} {pp : (BlockParts md)} {cvTas : List (ConstantVal md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {rs : List ((ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat))} {mem : Nat → Prop}

omit [SetTheory V] in
/-- **A `.nested` firing's pins mention no empty
projection slot** — they are subterms of the stored (annotated) recursor
type, lowered. -/
theorem tgtFire_pinsNoProj {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} (h : Ix.Kernel.RecStageG ops envC pp cvTas ctorsAs rs mem)
    {resolves : (Expr md) → Bool} {Ms : Nat → (TargetMajor md)} :
    ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      rs[j]? = some r → ∀ (cA : (ConstantVal md) × Nat) lvls pins,
        Ix.Kernel.tgtFireOf resolves pp.toBlockShape Ms j r cA = .nested lvls pins →
        ∀ pin ∈ pins, ∀ (T : Key md) (i : Nat), envC.findProj? T i = none →
          Expr.NoProjAt T i pin := by
  intro j r hr cA lvls pins hf pin hpin T i hT
  obtain ⟨-, -, -, pre, dom, body, bm, D, hs, -, hargs⟩ := Ix.Kernel.tgtFireOf_nested hf
  have hty := (Ix.Kernel.recStage_cvFacts h r (List.mem_of_getElem? hr)).2.2.2 T i hT
  have hb := Expr.NoProjAt.stripPis _ hs hty
  have hdom := (Expr.noProjAt_forallE.mp hb).1
  have hmem : pin.liftLooseBVars (pp.toBlockShape.majorIdxAt j - pp.toBlockShape.rulePrefixAt j) 0
      ∈ dom.getAppArgs := by
    rw [hargs]
    exact List.mem_append_left _ (List.mem_map_of_mem hpin)
  exact Expr.NoProjAt.of_liftLooseBVars (Expr.NoProjAt.getAppArgs hdom _ hmem)

end Pins

/-! ## The target field domains' length -/

/-! ## `eqP`: the target rule data read alike at valuations agreeing on the recursor's parameters

At ANY major, by the reading's level footprint (`lpDefF`,
`denoteMeta_params_extF`): the major's levels and parameters are read
off the recursor type's major domain (the checked type names only the
recursor's level parameters), the fired constructor's type names only
its own (a member's are the block's, a container's are instantiated at
the major's levels, as many as the container's own), and opening at
fvars keeps the footprint. -/

section Params

omit [SetTheory V] in
/-- Opening a telescope at fvars keeps the footprint, in the openers'
types and in the body. -/
theorem lpDefF_openPisAtFvars {ps : List LevelParam} :
    ∀ (n : Nat) (e : (Expr md)) (i : Nat) {fvs : List (Expr md)} {body : (Expr md)},
      Ix.Kernel.openPisAtFvars n e i = some (fvs, body) → lpDefF ps e = true →
      (∀ x ∈ fvs, lpDefF ps x.fvarTypeD = true) ∧ lpDefF ps body = true
  | 0, e, i, fvs, body, h, he => by
    simp only [Ix.Kernel.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => (nomatch hx), he⟩
  | n + 1, e, i, fvs, body, h, he => by
    cases e with
    | forallE dom b m =>
      simp only [Ix.Kernel.openPisAtFvars] at h
      split at h
      · next fvs' e' hrec =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [lpDefF, Bool.and_eq_true] at he
        obtain ⟨h1, h2⟩ := lpDefF_openPisAtFvars n _ (i + 1) hrec
          (lpDefF_instantiate1 (v := .fvar i dom) rfl _ _ he.1.2)
        refine ⟨fun x hx => ?_, h2⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact he.1.1
        · exact h1 x hx
      · exact nomatch h
    | _ => simp [Ix.Kernel.openPisAtFvars] at h

/-- The opened domains read alike at valuations agreeing on their
footprint. -/
theorem readOpenedDoms_params {env : (Env md)} (m : EnvModel V env) {ps : List LevelParam}
    {ψ₁ ψ₂ : LevelParam → Nat} (hq : ∀ q ∈ ps, ψ₁ q = ψ₂ q) :
    ∀ (d : Nat) (fvs : List (Expr md)), (∀ x ∈ fvs, lpDefF ps x.fvarTypeD = true) →
      readOpenedDoms m.acval env ψ₁ d fvs = readOpenedDoms m.acval env ψ₂ d fvs
  | _, [], _ => rfl
  | d, x :: xs, h => by
    simp only [readOpenedDoms]
    rw [denoteMeta_params_extF m hq _ _ (h x List.mem_cons_self),
      readOpenedDoms_params m hq (d + 1) xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

variable {F : Nat} {envC : (Env md)} {pp : (BlockParts md)} {cvTas : List (ConstantVal md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))} {nested : Bool}
  {block : List (ConstantInfo md)} {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}

end Params

end Ix.Kernel.Model
