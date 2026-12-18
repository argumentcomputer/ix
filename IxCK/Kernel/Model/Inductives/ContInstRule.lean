module

public import IxCK.Kernel.Model.Inductives.ContInst
public import IxCK.Kernel.Model.Inductives.BlockRecData

public import IxCK.Kernel.Model.Annot.EnvModelL

public section

/-!
# A recursor rule's data at an OUTSIDE major

The target check opens a rule of a recursor whose major is an outside
container `C us ds` (`TargetRuleRun`): the constructor at the major's
instantiation (`instPisWith M.ds (targetCtorAt M c)`, levels
instantiated), then its `nF` fields at the rule's prefix depth
(`openPisAtFvars nF crest rP`).  `instCtor_open` reads that opening
through the container's clause (`instCtor_read`): the fields' domains
are the recorded fields substituted by `instTau`, the conclusion the
recorded result — the member's former at the parameters and the
recorded result indices, substituted.  With `instCtor_fit`/`instCtor_decode` this is
what the rule data (`fdoms`, `es`, `mk`) read at an outside class.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantVal)

universe w

variable {V : Type w} [SetTheory V] {env : (Env md)} {φ : LevelParam → Nat}

section Inst

variable {μ : Ix.Kernel.CheckMode} (mp : EnvModelL V μ env) {D : LfpDatum md V}
  (hD : D ∈ mp.lfpBlocks) (hnN : D.names.Nodup) (hkN : D.names.length = D.k) {lps : List LevelParam}
  (hlps : ∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
      cv.levelParams = lps)
  (hnd : lps.Nodup) {us : List Level} (hul : us.length = lps.length) {hi : Nat} {ds : List (Expr md)}
  (hds : ∀ x ∈ ds, Expr.WScoped hi x ∧ x.looseBVarsBounded 0 = true) {dsa : List AnnotTerm}
  (hdsa : DenoteMetaSpine mp.base2.acval env φ hi ds dsa)
  (hlenP : (D.params (Level.substFn φ lps us)).length = ds.length)

include hD hnN hkN hlps hnd hul hds hdsa hlenP

omit hnN hkN in
/-- **The opened instantiated constructor, read**: constructor
`(c, j)` of `D` at the levels `us` and the parameters `ds`, opened at
depth `hi` over its `nF` fields: the fields' domains read as the
recorded fields substituted by `instTau` (each opener at its own
depth), and the conclusion reads as the recorded result substituted. -/
theorem instCtor_open {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c) {cv : (ConstantVal md)}
    {nF : Nat} (hfc : env.find? (D.ctorName c j) = some (.ctorInfo cv ds.length nF))
    {crest : (Expr md)}
    (hcr : Ix.Kernel.instPisWith ds (cv.type.instantiateLevelParams cv.levelParams us)
      = some crest)
    {fvsF : List (Expr md)} {cbody : (Expr md)}
    (hfld : Ix.Kernel.openPisAtFvars nF crest hi = some (fvsF, cbody)) :
    cv.levelParams = lps ∧ ∃ ab : List (Nat × Nat × AnnotTerm),
      (∃ Tys : List AnnotTerm, Tys.length = D.k ∧
        (∀ mm, mm < D.k → ∃ cvm caps ty, env.find? (D.member mm) = some (.indInfo cvm caps) ∧
          Ix.Kernel.instPisWith (canonParams ds.length) cvm.type = some ty ∧
          denoteMeta mp.base2.acval env (Level.substFn φ lps us) (ds.length + mm) ty
            = some (Tys.getD mm default)) ∧
        FieldsEqOn V (D.params (Level.substFn φ lps us) ++ Tys).reverse (ab.map (·.2.2))
          (D.fields (Level.substFn φ lps us) c j)) ∧ ab.length = nF ∧
      readOpenedDoms mp.base2.acval env φ hi fvsF
        = (AnnotTerm.substTele (instTau mp φ D us hi ds) 0 ab).map (·.2.2) ∧
      (∀ (l : Nat) (x : (Expr md)), fvsF[l]? = some x →
        denoteMeta mp.base2.acval env φ (hi + l) x.fvarTypeD
          = some (((AnnotTerm.substTele (instTau mp φ D us hi ds) 0 ab).map (·.2.2)).getD l
              default)) ∧
      denoteMeta mp.base2.acval env φ (hi + nF) cbody
        = some (AnnotTerm.substAV (instTau mp φ D us hi ds)
            (AnnotTerm.mkAppN (.bvar (nF + (D.k - 1 - c)))
              (D.resIdx (Level.substFn φ lps us) c j)) nF) ∧
      denoteMeta mp.base2.acval env φ hi crest
        = some (mkPisAV (AnnotTerm.substTele (instTau mp φ D us hi ds) 0 ab)
            (AnnotTerm.substAV (instTau mp φ D us hi ds)
              (AnnotTerm.mkAppN (.bvar (nF + (D.k - 1 - c)))
                (D.resIdx (Level.substFn φ lps us) c j)) nF)) := by
  obtain ⟨hlp, crest', ab, hcr', hTy, hlab, hrd⟩ :=
    instCtor_read mp hD hlps hnd hul hds hdsa hlenP hc hj hfc
  rw [hcr] at hcr'
  obtain rfl := Option.some.inj hcr'
  refine ⟨hlp, ab, hTy, hlab, ?_⟩
  have hrd' := hrd
  rw [hlab] at hrd'
  obtain ⟨pps, b, hst, hb, hlen, hbind⟩ := denoteMeta_openPis nF hfld hrd
  have hstEq := stripPisAV_mkPisAV (AnnotTerm.substTele (instTau mp φ D us hi ds) 0 ab)
    (AnnotTerm.substAV (instTau mp φ D us hi ds)
      (AnnotTerm.mkAppN (.bvar (nF + (D.k - 1 - c)))
        (D.resIdx (Level.substFn φ lps us) c j)) ab.length)
  rw [substTele_length, hlab] at hstEq
  rw [hlab] at hst
  rw [hstEq] at hst
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst.symm)
  refine ⟨?_, fun l x hx => ?_, hb, hrd'⟩
  · exact readOpenedDoms_eq fvsF _ hi
      (by rw [openPisAtFvars_length _ hfld, substTele_length, hlab])
      (fun i x hx => by
        obtain ⟨q, hq, -, hd⟩ := hbind i x hx
        exact ⟨q, hq, hd⟩)
  · obtain ⟨q, hq, -, hd⟩ := hbind l x hx
    rw [hd, List.getD_eq_getElem?_getD, List.getElem?_map, hq]
    rfl

end Inst

end Ix.Kernel.Model
