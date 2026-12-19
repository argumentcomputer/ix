import IxCC.Fir.Proof.Shape

/-! # Checking shapes that refine a pass's shapes

A Fir-to-Fir pass of this package decides its rewrites from a function's certificate shapes
`fsh`. Code under a `Fir.Shape.CodeOk.caseNatBound` arm is checked under a narrowing of `fsh`
(`FunShapes.refineVar`), and a join point pushed there is checked under the narrowing in force
at its `jp`. `ShapesRefine fsc fsh` says that every value of a variable's `fsc` shape is a value
of its `fsh` shape, with the same result and join shapes, so the pass's decisions over `fsh` stay
sound for code checked under `fsc`. `JStackRefines` is the join-stack invariant in which every
entry is checked under its own refinement of `fsh`. -/

namespace IxCC.AiurBackend

open IxCC.Fir
open IxCC.Fir.Shape

/-- `fsc` refines `fsh`: a value fitting a variable's `fsc` shape fits its `fsh` shape, and the
result and join shapes coincide. -/
structure ShapesRefine (cert : ShapeCert) (enc : ArrEnc) (fsc fsh : FunShapes) : Prop where
  var : ∀ z v, ValOk cert enc (fsc.var z) v → ValOk cert enc (fsh.var z) v
  ret : fsc.ret = fsh.ret
  joins : fsc.joins = fsh.joins

namespace ShapesRefine

variable {cert : ShapeCert} {enc : ArrEnc}

theorem refl (fs : FunShapes) : ShapesRefine cert enc fs fs :=
  ⟨fun _ _ h => h, rfl, rfl⟩

theorem trans {fs₁ fs₂ fs₃ : FunShapes} (h₁ : ShapesRefine cert enc fs₁ fs₂)
    (h₂ : ShapesRefine cert enc fs₂ fs₃) : ShapesRefine cert enc fs₁ fs₃ :=
  ⟨fun z v h => h₂.var z v (h₁.var z v h), h₁.ret.trans h₂.ret, h₁.joins.trans h₂.joins⟩

theorem refineVar {fsc fsh : FunShapes} (hR : ShapesRefine cert enc fsc fsh) (x : Var)
    (bound : Nat) : ShapesRefine cert enc (fsc.refineVar x bound) fsh :=
  ⟨fun z v h => hR.var z v
      (Fir.Proof.Shape.leSound enc cert _ _ _ (Fir.Proof.Shape.refineVar_le fsc x bound z) h),
    (Fir.Proof.Shape.refineVar_ret fsc x bound).trans hR.ret,
    (Fir.Proof.Shape.refineVar_joins fsc x bound).trans hR.joins⟩

theorem join {fsc fsh : FunShapes} (hR : ShapesRefine cert enc fsc fsh) (j : JoinId) :
    fsc.join j = fsh.join j := by
  simp only [FunShapes.join, hR.joins]

theorem envOk {fsc fsh : FunShapes} {ρ : Env} (hR : ShapesRefine cert enc fsc fsh)
    (h : EnvOk cert enc fsc ρ) : EnvOk cert enc fsh ρ :=
  fun y v hy => hR.var y v (h y v hy)

end ShapesRefine

/-- A join stack whose every entry was pushed by a checked `jp` under a refinement of `fsh`. -/
inductive JStackRefines (P : Program) (cert : ShapeCert) (enc : ArrEnc) (fsh : FunShapes) :
    List JEntry → Prop
  | nil : JStackRefines P cert enc fsh []
  | cons {e : JEntry} {fs_e : FunShapes} {rest : List JEntry} :
      ShapesRefine cert enc fs_e fsh →
      EnvOk cert enc fs_e e.env → ParamsOk fs_e e.params (fs_e.join e.id) →
      CodeOk P cert fs_e e.body →
      JStackRefines P cert enc fsh rest → JStackRefines P cert enc fsh (e :: rest)

namespace JStackRefines

variable {P : Program} {cert : ShapeCert} {enc : ArrEnc} {fsh : FunShapes}

/-- A refining join stack is a join stack of checked code for any `fs` sharing `fsh`'s result
and join shapes. -/
theorem jStackOk {fs : FunShapes} (hret : fs.ret = fsh.ret) (hjoins : fs.joins = fsh.joins) :
    ∀ {J : List JEntry}, JStackRefines P cert enc fsh J → JStackOk P cert enc fs J
  | _, .nil => .nil
  | _, .cons hR henv hparams hbody hrest =>
    .cons (hR.ret.trans hret.symm) (hR.joins.trans hjoins.symm) henv hparams hbody
      (jStackOk hret hjoins hrest)

theorem lookupJ {j : JoinId} :
    ∀ {J : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackRefines P cert enc fsh J → Fir.lookupJ j J = some (e, rest) →
      ∃ fs_e, ShapesRefine cert enc fs_e fsh ∧
        e.id = j ∧ EnvOk cert enc fs_e e.env ∧ ParamsOk fs_e e.params (fs_e.join j) ∧
        CodeOk P cert fs_e e.body ∧ JStackRefines P cert enc fsh rest
  | [], _, _, _, h => by simp [Fir.lookupJ] at h
  | e' :: J', e, rest, .cons hR henv hparams hbody hrest, h => by
    simp only [Fir.lookupJ] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [heq] at hparams
      exact ⟨_, hR, heq, henv, hparams, hbody, hrest⟩
    · exact lookupJ hrest h

end JStackRefines

end IxCC.AiurBackend
