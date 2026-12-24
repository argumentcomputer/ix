module

public import IxCK.Kernel.Cached.CheckerC
public import IxCK.Kernel.Inductives.BlockInstallF
public import IxCK.Kernel.Verify.EnvWF
import IxCK.Kernel.Verify.Cached.GuardsC
import IxCK.Kernel.Verify.CheckerF
import IxCK.Kernel.Verify.EnvBound

public section

/-!
# Soundness of the uniform installer's runtime well-formedness guards (`BlockWFC`)

The cached uniform inductive installer (`IxCK/Kernel/Cached/CheckerC.lean`)
guards every intermediate environment extension with `newConstsWFC`, a single
pass of `constWFC` over the constants pushed since the previous checkpoint
(`newConstsC`).

This module proves:
* `exprWFC_sound`, `nestedFireWFC_sound`, `constWFC_sound`: `constWFC` at a
  canonical index `mkFEnv env` implies `ConstWF env c`;
* `pushAll_env`, `pushAll_visibleBelow`, `pushAll_mkFEnv`, `newConstsC_pushAll`:
  `FEnv.pushAll L` extends `env.consts` by `L.reverse`, advances `visibleBelow`
  by `L.length`, preserves canonicity, and has `newConstsC fe (FEnv.pushAll L fe) = L.reverse`;
* `newConstsWFC_envWF`: if `EnvWF fe.env`, `fe = mkFEnv fe.env`,
  `fe' = FEnv.pushAll L fe`, and `newConstsWFC fe fe' = true`, then
  `EnvWF fe'.env ∧ fe' = mkFEnv fe'.env`.
-/

namespace Ix.Kernel

/-! ## `ConstWF` / `EnvWF` extension and `FEnv.pushAll` lemmas -/

/-- `ConstWF` is monotone under any environment extension that preserves
resolved names. -/
theorem ConstWF.of_find {env env' : Env md}
    (hf : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true)
    {c : ConstantInfo md} (hc : ConstWF env c) : ConstWF env' c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩ := hc
  refine ⟨h1, h2, Expr.constsResolve_of_find hf h3, h4, fun cv value hint heq =>
    let ⟨g1, g2, g3, g4⟩ := h5 cv value hint heq
    ⟨g1, g2, Expr.constsResolve_of_find hf g3, g4⟩, ?_,
    fun tbl heq =>
      let ⟨g0, g⟩ := h8 tbl heq
      ⟨g0, fun i b hb =>
        let ⟨g1, g2, g3, g4⟩ := g i b hb
        ⟨g1, g2, Expr.constsResolve_of_find hf g3, g4⟩⟩, h9⟩
  intro cv mI rP rules heq r hr
  obtain ⟨g1, g2, g3, g4, g5⟩ := h6 cv mI rP rules heq r hr
  refine ⟨g1, g2, Expr.constsResolve_of_find hf g3, g4, ?_⟩
  intro lvls pins hfr
  obtain ⟨n1, n2, n3, n4⟩ := g5 lvls pins hfr
  exact ⟨n1, n2, fun pin hpin =>
    let ⟨p1, p2, p3, p4⟩ := n3 pin hpin
    ⟨p1, p2, Expr.constsResolve_of_find hf p3, p4⟩, n4⟩

/-- Prepending constants preserves resolved names. -/
theorem Env.find?_append_isSome (new : List (ConstantInfo md)) (env : Env md) (n : Key md)
    (h : (env.find? n).isSome = true) :
    (Env.find? ⟨new ++ env.consts⟩ n).isSome = true := by
  induction new with
  | nil => exact h
  | cons c cs ih =>
    change (Env.find? ⟨c :: (cs ++ env.consts)⟩ n).isSome = true
    rw [Env.find?_cons]
    split
    · rfl
    · exact ih

/-- Extending `env` with a prefix of well-formed constants preserves `EnvWF`. -/
theorem EnvWF.append {env : Env md} {new : List (ConstantInfo md)}
    (henv : EnvWF env)
    (hnew : ∀ c ∈ new, ConstWF ⟨new ++ env.consts⟩ c) :
    EnvWF ⟨new ++ env.consts⟩ := by
  intro c hc
  rcases List.mem_append.mp hc with hmem | hmem
  · exact hnew c hmem
  · exact ConstWF.of_find (Env.find?_append_isSome new env) (henv c hmem)

@[simp] theorem FEnv.pushAll_nil (fe : FEnv md) : FEnv.pushAll [] fe = fe := rfl

@[simp] theorem pushAll_single (ci : ConstantInfo md) (fe : FEnv md) :
    FEnv.pushAll [ci] fe = fe.push ci := rfl

theorem pushAll_append (L₁ L₂ : List (ConstantInfo md)) :
    ∀ (fe : FEnv md), FEnv.pushAll (L₁ ++ L₂) fe = FEnv.pushAll L₂ (FEnv.pushAll L₁ fe) := by
  induction L₁ with
  | nil => intro fe; rfl
  | cons ci rest ih =>
    intro fe
    simp only [List.cons_append, FEnv.pushAll]
    exact ih (fe.push ci)

theorem pushAll_env (L : List (ConstantInfo md)) :
    ∀ (fe : FEnv md), (FEnv.pushAll L fe).env = ⟨L.reverse ++ fe.env.consts⟩ := by
  induction L with
  | nil => intro fe; rfl
  | cons ci rest ih =>
    intro fe
    rw [FEnv.pushAll, ih (fe.push ci)]
    show Env.mk (rest.reverse ++ ci :: fe.env.consts) =
      Env.mk ((ci :: rest).reverse ++ fe.env.consts)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]

theorem pushAll_visibleBelow (L : List (ConstantInfo md)) :
    ∀ (fe : FEnv md), (FEnv.pushAll L fe).visibleBelow = fe.visibleBelow + L.length := by
  induction L with
  | nil => intro fe; simp [FEnv.pushAll]
  | cons ci rest ih =>
    intro fe
    rw [FEnv.pushAll, ih (fe.push ci)]
    show (fe.visibleBelow + 1) + rest.length = fe.visibleBelow + (rest.length + 1)
    omega

/-- `FEnv.pushAll` on a canonical index is the canonical index of the reversed
prefix extension. -/
theorem pushAll_mkFEnv (L : List (ConstantInfo md)) :
    ∀ (env : Env md), FEnv.pushAll L (mkFEnv env) = mkFEnv ⟨L.reverse ++ env.consts⟩ := by
  induction L with
  | nil => intro env; rfl
  | cons ci rest ih =>
    intro env
    rw [FEnv.pushAll, push_mkFEnv, ih ⟨ci :: env.consts⟩]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- `consBlockIndsF` is an instance of `FEnv.pushAll`. -/
theorem consBlockIndsF_exists_pushAll (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (fe : FEnv md),
      ∃ L, consBlockIndsF p₁ isRec cvTas i fe = FEnv.pushAll L fe
  | [], _, _ => ⟨[], rfl⟩
  | cvTa :: rest, i, fe => by
    obtain ⟨L, hL⟩ := consBlockIndsF_exists_pushAll p₁ isRec rest (i + 1)
      (fe.push (.indInfo cvTa (blockCapsAt p₁ i isRec)))
    exact ⟨.indInfo cvTa (blockCapsAt p₁ i isRec) :: L, hL⟩

/-- `consSumCtorsF` is an instance of `FEnv.pushAll`. -/
theorem consSumCtorsF_exists_pushAll (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)) (fe : FEnv md),
      ∃ L, consSumCtorsF nP cs fe = FEnv.pushAll L fe
  | [], _ => ⟨[], rfl⟩
  | c :: cs, fe => by
    obtain ⟨L, hL⟩ := consSumCtorsF_exists_pushAll nP cs (fe.push (.ctorInfo c.1 nP c.2))
    exact ⟨.ctorInfo c.1 nP c.2 :: L, hL⟩

/-- `consBlockCtorsF` is an instance of `FEnv.pushAll`. -/
theorem consBlockCtorsF_exists_pushAll (nP : Nat) :
    ∀ (ctorsAs : List (List (ConstantVal md × Nat))) (fe : FEnv md),
      ∃ L, consBlockCtorsF nP ctorsAs fe = FEnv.pushAll L fe
  | [], _ => ⟨[], rfl⟩
  | cs :: rest, fe => by
    obtain ⟨L₁, hL₁⟩ := consSumCtorsF_exists_pushAll nP cs fe
    obtain ⟨L₂, hL₂⟩ := consBlockCtorsF_exists_pushAll nP rest (consSumCtorsF nP cs fe)
    refine ⟨L₁ ++ L₂, ?_⟩
    rw [consBlockCtorsF, hL₂, hL₁, pushAll_append]

/-- `consBlockRecsBareF` is an instance of `FEnv.pushAll`. -/
theorem consBlockRecsBareF_exists_pushAll (p : BlockShape md) :
    ∀ (m : Nat) (xs : List (ConstantVal md × Nat)) (fe : FEnv md),
      ∃ L, consBlockRecsBareF p m xs fe = FEnv.pushAll L fe
  | _, [], _ => ⟨[], rfl⟩
  | m, (cvRa, _) :: rest, fe => by
    obtain ⟨L, hL⟩ := consBlockRecsBareF_exists_pushAll p (m + 1) rest
      (fe.push (.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) []))
    exact ⟨.recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) [] :: L, hL⟩

end Ix.Kernel

namespace Ix.Kernel.Cached

open Ix.Kernel

/-! ## Soundness of the runtime well-formedness guards -/

/-- `exprWFC` at a canonical index establishes `ConstWF`'s per-expression
clauses. -/
theorem exprWFC_sound {env : Env md} {lps : List LevelParam} {k : Nat} {e : Expr md}
    (h : exprWFC (mkFEnv env) lps k e = true) :
    e.hasFvar = false ∧
    e.allLevelParamsDefined lps = true ∧
    e.constsResolve env = true ∧
    e.looseBVarsBounded k = true := by
  unfold exprWFC at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Expr.allLevelParamsDefinedC_spec,
    constsResolveFC_spec, constsResolveF_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- `nestedFireWFC` at a canonical index establishes `ConstWF`'s nested-rule
clause. -/
theorem nestedFireWFC_sound {env : Env md} {cv : ConstantVal md} {mI rP : Nat}
    {lvls : List Level} {pins : List (Expr md)}
    (h : nestedFireWFC (mkFEnv env) cv mI rP lvls pins = true) :
    rP ≤ mI ∧
    (∀ l ∈ lvls, l.allParamsDefined cv.levelParams = true) ∧
    (∀ pin ∈ pins, pin.hasFvar = false ∧
      pin.allLevelParamsDefined cv.levelParams = true ∧
      pin.constsResolve env = true ∧
      pin.looseBVarsBounded rP = true) ∧
    ∃ pre dom body bm D,
      cv.type.stripPis mI = some (pre, .forallE dom body bm) ∧
      dom.getAppFn = .const D lvls ∧
      dom.getAppArgs =
        pins.map (Expr.liftLooseBVars (mI - rP) 0) ++
          (List.range (mI - rP)).map
            (fun i => Expr.bvar (mI - rP - 1 - i)) := by
  unfold nestedFireWFC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hle, hlvls⟩, hpins⟩, hmaj⟩ := h
  refine ⟨hle, List.all_eq_true.mp hlvls, ?_, ?_⟩
  · intro pin hpin
    exact exprWFC_sound (List.all_eq_true.mp hpins pin hpin)
  · cases hst : cv.type.stripPis mI with
    | none => rw [hst] at hmaj; exact nomatch hmaj
    | some q =>
      rw [hst] at hmaj
      obtain ⟨pre, e⟩ := q
      cases e with
      | forallE dom body bm =>
        dsimp only at hmaj
        simp only [Bool.and_eq_true] at hmaj
        obtain ⟨hfn, hargs⟩ := hmaj
        cases hget : dom.getAppFn with
        | const D us =>
          rw [hget] at hfn
          exact ⟨pre, dom, body, bm, D, rfl, by rw [hget, eq_of_beq hfn], eq_of_beq hargs⟩
        | _ => rw [hget] at hfn; exact nomatch hfn
      | _ => exact nomatch hmaj

/-- **Soundness of `constWFC`**: passing the runtime constant guard at a
canonical index implies `ConstWF`. -/
theorem constWFC_sound {env : Env md} {c : ConstantInfo md}
    (h : constWFC (mkFEnv env) c = true) : ConstWF env c := by
  unfold constWFC at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨htype, hbody⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := exprWFC_sound htype
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · intro cv value hint heq
    subst heq
    exact exprWFC_sound hbody
  · intro cv mI rP rules heq r hr
    subst heq
    have hrule := List.all_eq_true.mp hbody r hr
    simp only [Bool.and_eq_true] at hrule
    obtain ⟨hrhs, hfire⟩ := hrule
    obtain ⟨g1, g2, g3, g4⟩ := exprWFC_sound hrhs
    refine ⟨g1, g2, g3, g4, ?_⟩
    intro lvls pins hf
    rw [hf] at hfire
    exact nestedFireWFC_sound hfire
  · intro tbl heq
    subst heq
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    obtain ⟨hsize, hall⟩ := hbody
    refine ⟨hsize, fun i b hb => ?_⟩
    exact exprWFC_sound ((Array.all_eq_true_iff_forall_mem.mp hall) b (Array.mem_of_getElem? hb))
  · intro cv caps heq
    subst heq
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hbody
    obtain ⟨hu, he⟩ := hbody
    refine ⟨fun hunit => ?_, fun heta => ?_⟩
    · rcases hu with hu | hu
      · rw [hunit] at hu; exact nomatch hu
      · exact hu
    · rcases he with he | he
      · rw [heta] at he; exact nomatch he
      · exact he

/-- The constants `FEnv.pushAll L fe` holds above `fe` are exactly `L.reverse`. -/
theorem newConstsC_pushAll (L : List (ConstantInfo md)) (fe : FEnv md) :
    newConstsC fe (FEnv.pushAll L fe) = L.reverse := by
  unfold newConstsC
  rw [pushAll_env, pushAll_visibleBelow, Nat.add_sub_cancel_left]
  rw [← List.length_reverse (as := L), List.take_left]

/-- **Soundness of `newConstsWFC`**: checking `newConstsWFC` across a
`FEnv.pushAll` extension from a canonical, well-formed index preserves both
`EnvWF` and canonicity. -/
theorem newConstsWFC_envWF {fe fe' : FEnv md} {L : List (ConstantInfo md)}
    (henv : EnvWF fe.env) (hcanon : fe = mkFEnv fe.env)
    (hpush : fe' = FEnv.pushAll L fe) (hwf : newConstsWFC fe fe' = true) :
    EnvWF fe'.env ∧ fe' = mkFEnv fe'.env := by
  have hfe' : fe' = mkFEnv ⟨L.reverse ++ fe.env.consts⟩ := by
    rw [hpush, hcanon, pushAll_mkFEnv]; rfl
  have hfe'_env : fe'.env = ⟨L.reverse ++ fe.env.consts⟩ := by
    rw [hfe']; rfl
  have hcanon' : fe' = mkFEnv fe'.env := by
    rw [hfe'_env]; exact hfe'
  refine ⟨?_, hcanon'⟩
  unfold newConstsWFC at hwf
  rw [hpush, newConstsC_pushAll] at hwf
  have hall := List.all_eq_true.mp hwf
  rw [hfe'_env]
  refine EnvWF.append henv fun c hc => ?_
  have hcwf : constWFC (mkFEnv ⟨L.reverse ++ fe.env.consts⟩) c = true := by
    rw [← hfe', hpush]
    exact hall c hc
  exact constWFC_sound hcwf

/-- Corollary of `newConstsWFC_envWF` when the extended canonical index is
already expressed as `mkFEnv ⟨new ++ env.consts⟩`. -/
theorem newConstsWFC_envWF_of_append {env : Env md} {new : List (ConstantInfo md)}
    {fe fe' : FEnv md} (henv : EnvWF env) (hfe : fe = mkFEnv env)
    (hfe' : fe' = mkFEnv ⟨new ++ env.consts⟩) (hwf : newConstsWFC fe fe' = true) :
    EnvWF fe'.env := by
  have hpush : fe' = FEnv.pushAll new.reverse fe := by
    rw [hfe', hfe, pushAll_mkFEnv, List.reverse_reverse]
  have hfe_env : fe.env = env := by rw [hfe]; rfl
  exact (newConstsWFC_envWF (hfe_env ▸ henv) (by rw [hfe_env]; exact hfe) hpush hwf).1

end Ix.Kernel.Cached
