import IxCCGrounding.Heads
import IxCCGrounding.Subst

/-!
# The projection of a constructor under the `Prop` guard (`IxCCGrounding.ProjGuard`)

`Heads.proj_con` reads a field out of a constructor value through `LawsCore.proj_ctor`, which holds
where the structure's sort is not zero, so the `proj` conjunct used to refuse every structure that
can be a proposition (`NeverProp`), `And` among them (reached through `instDecidableAnd`, i.e. any
`if h : a ∧ b` in executable code). `Ix.Kernel.ProjLaw` itself (the field `proj_law` of every
`Ix.Kernel.Model`) states the projection of a constructor under a weaker guard: wherever the
structure sort is zero, so is the field's (Lean's `infer_proj`: a projection out of a proposition
is a proof). The guard holds at every level at a structure whose sort is never zero, and at a
structure whose field sort is always zero, a proposition or not (`And`, `Iff`: every field is a
proof).

* `eval_eq_zero_of_always`: a level whose zero-ness datum is `ifAllZero []` is zero at every
  assignment.
* `projVal_ctor_of_guard`: `ProjLaw`'s projection of a constructor at the constructor's own level
  parameters, under the guard.
* `proj_conG`: `proj_con` with "the structure is stored as an inductive, and its structure sort is
  never zero or the field's sort always zero" in place of `NeverProp` and "the structure sort is
  never zero".

New theorems only (IxMP lane R, task 3). -/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel

universe w

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- A level whose zero-ness datum is `ifAllZero []` ("always zero") evaluates to zero. -/
theorem eval_eq_zero_of_always {s : Level} (h : Level.zeronessOf s = PropWhen.ifAllZero [])
    (ψ : LevelParam → Nat) : Level.eval ψ s = 0 := by
  have := holds_zeronessOf ψ s
  rw [h, PropWhen.holds_ifAllZero] at this
  simp only [List.all_nil] at this
  exact beq_iff_eq.mp this.symm

/-- **`ProjLaw`'s projection of a constructor under its `Prop` guard**: at a stored structure whose
table entry names the constructor, where the structure sort zero implies the field sort zero, field
`i` of the constructor applied to parameters and fields that fit its type is the field. -/
theorem projVal_ctor_of_guard (M : Model V env) {T : KKey} {i : Nat} {entry : ProjEntry .anon}
    (hent : env.findProj? T i = some entry) {cvC : ConstantVal .anon} {nP nF : Nat}
    (hC : env.find? entry.ctor = some (.ctorInfo cvC nP nF))
    {cvT : ConstantVal .anon} {caps : IndCaps .anon} (hT : env.find? T = some (.indInfo cvT caps))
    {φ : LevelParam → Nat}
    (hguard : Level.eval φ entry.structSort = 0 → Level.eval φ entry.fieldSort = 0)
    {ρ σ : BVarIdx → V} {R : KExpr} {Ps Fs : List V} {Y : V}
    (hPl : Ps.length = nP) (hFl : Fs.length = nF)
    (hfit : Fits M.cval env φ ρ cvC.type (Ps ++ Fs) σ R) (hY : Fs[i]? = some Y) :
    projVal M.cval T i entry ((Ps ++ Fs).foldl app (M.cval entry.ctor φ)) = Y := by
  obtain ⟨hlps, cvC', hC', hClps, -, hval⟩ := M.proj_law T i entry cvT caps hent hT
  rw [hC] at hC'
  simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hC'
  obtain ⟨rfl, rfl, rfl⟩ := hC'
  have hsub : Level.substFn φ entry.levelParams (entry.levelParams.map Level.param) = φ :=
    substFn_self φ entry.levelParams
  have hF : Denotes M.cval env φ ρ (.const T (entry.levelParams.map Level.param)) (M.cval T φ) := by
    have h1 := Denotes.const (cval := M.cval) (env := env) (φ := φ) (ρ := ρ)
      (us := entry.levelParams.map Level.param) hT (by simp [ConstantInfo.toConstantVal, hlps])
    simpa only [ConstantInfo.toConstantVal, hlps, hsub] using h1
  have hK : Denotes M.cval env φ ρ (.const entry.ctor (entry.levelParams.map Level.param))
      (M.cval entry.ctor φ) := by
    have h1 := Denotes.const (cval := M.cval) (env := env) (φ := φ) (ρ := ρ)
      (us := entry.levelParams.map Level.param) hC (by simp [ConstantInfo.toConstantVal, hClps])
    simpa only [ConstantInfo.toConstantVal, hClps, hsub] using h1
  obtain ⟨hproj, -⟩ := hval (entry.levelParams.map Level.param) φ ρ _ _ (by simp) hF hK
  have hget : (Ps ++ Fs).getD (entry.numParams + i) empty = Y := by
    rw [List.getD_eq_getElem?_getD, ← hPl, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, hY, Option.getD_some]
  have hguard' : Level.eval (Level.substFn φ entry.levelParams (entry.levelParams.map Level.param))
      entry.structSort = 0 →
      Level.eval (Level.substFn φ entry.levelParams (entry.levelParams.map Level.param))
        entry.fieldSort = 0 := by
    rw [hsub]
    exact hguard
  have hfit' : Fits M.cval env φ ρ
      (cvC.type.instantiateLevelParams cvC.levelParams (entry.levelParams.map Level.param))
      (Ps ++ Fs) σ R := by
    rw [hClps, inst_self]
    exact hfit
  rw [hproj hguard' σ R (Ps ++ Fs) (by simp [hPl, hFl]) hfit', hget]

/-- **E6, the projection of a constructor value, under the `Prop` guard**: what the projection
node denotes is the field, when the structure is stored as an inductive whose table entry names the
constructor, and its structure sort is never zero or the field's sort is always zero (the two cases
in which `ProjLaw`'s guard holds at every level). -/
theorem proj_conG (M : Model V env) {Ts : KKey} {i : Nat}
    {entry : ProjEntry .anon} (hent : env.findProj? Ts i = some entry)
    {cvC : ConstantVal .anon} {np nf : Nat} (hc : env.find? entry.ctor = some (.ctorInfo cvC np nf))
    {cvT : ConstantVal .anon} {caps : IndCaps .anon} (hT : env.find? Ts = some (.indInfo cvT caps))
    (hss : Level.zeronessOf entry.structSort = PropWhen.never ∨
      Level.zeronessOf entry.fieldSort = PropWhen.ifAllZero [])
    {φ : LevelParam → Nat} {ρ σ : BVarIdx → V} {R : KExpr} {Ps Fs : List V}
    (hP : Ps.length = np) (hFl : Fs.length = nf)
    (hfit : Fits M.cval env φ ρ cvC.type (Ps ++ Fs) σ R)
    {Y : V} (hY : Fs[i]? = some Y) {φ0 : LevelParam → Nat} {ρ0 : BVarIdx → V} {e : KExpr}
    (he : Denotes M.cval env φ0 ρ0 e ((Ps ++ Fs).foldl app (M.cval entry.ctor φ))) :
    Denotes M.cval env φ0 ρ0 (.proj Ts i e) Y := by
  have h := Denotes.proj_table hent he
  have hguard : Level.eval φ entry.structSort = 0 → Level.eval φ entry.fieldSort = 0 := by
    rcases hss with hn | ha
    · intro h0
      exact absurd h0 (eval_ne_zero_of_never hn φ)
    · intro _
      exact eval_eq_zero_of_always ha φ
  rwa [projVal_ctor_of_guard M hent hc hT hguard hP hFl hfit hY] at h

end IxCC.Grounding
