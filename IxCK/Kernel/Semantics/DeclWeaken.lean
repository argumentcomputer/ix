module

public import IxCK.Kernel.Semantics.DeclJ
public import IxCK.Kernel.Semantics.DeclIndJ
public import IxCK.Kernel.Semantics.Inductives.DeclNativeJ
public import IxCK.Kernel.Semantics.Inductives.DeclNativeExtJ
public import IxCK.Kernel.Semantics.Inductives.DeclNativeRecLateSplitJ
import IxCK.Kernel.Verify.Inductives.StructWF
import IxCK.Kernel.Verify.Inductives.FixInv

@[expose] public section

/-!
# Environment weakening for declaration records (`DeclRunJ`)

Every declaration judgement record over a judgement package (`Judgements`,
`Semantics/DeclJ.lean`) whose core judgements (`annot`, `infer`, `defeq`, `sort`)
weaken along `EnvExt` (`JudgementsWeaken`) weakens along any environment extension
`hx : EnvExt env X` in which the declaration's newly installed constants are fresh:

* `ConstantValRunJ.weaken` / `ConstantValCheckJ.weaken` — constant-header front door;
* `ValueFrontRunJ.weaken` — value front door;
* `DeclThmRunJ.weaken`, `DeclOpaqueRunJ.weaken`, `DeclDefnRunJ.weaken` (including
  monotonicity of all five `Nat`/div-mod environment guards), `DeclAxiomRunJ.weaken`
  (including `stdAxiomOk` monotonicity and the no-install arms), `DeclBasisRun.weaken`;
* `DeclIndRunJ.weaken` — modeled inductive route (`IndMembersRunJ`, `ProvisionRecsRunJ`,
  `IotaRuleRunJ`, `IndRecsRunJ`);
* `DeclNativeRunJ.weaken`, `DeclNativeNoRecRunJ.weaken`, `DeclRecTwinRunJ.weaken`, and
  `IndRoutesJ.weaken` — native inductive routes and twin recursor route;
* `DeclRunJ.weaken`, `DeclRunJ.weaken_modeled`, and `DeclRunJ.weaken_indRoutes` —
  declaration-kind dispatch.

Throughout, when a step installs constants `added` (`env₂ = ⟨added ++ env.consts⟩`),
the weakened step installs the exact same list `added` over `X`
(`⟨added ++ X.consts⟩`).
-/

namespace Ix.Kernel

/-! ## `EnvExt` combinators -/

theorem EnvExt.find?_eq_none_of {env X : Env md} (hx : EnvExt env X) {k : Key md}
    (hX : X.find? k = none) : env.find? k = none := by
  cases h : env.find? k with
  | none => rfl
  | some _ =>
    have hf := hx.find h
    rw [hX] at hf
    exact nomatch hf

theorem EnvExt.findCV? {env X : Env md} (hx : EnvExt env X) {k : Key md} {cv : ConstantVal md}
    (h : env.findCV? k = some cv) : X.findCV? k = some cv := by
  unfold Env.findCV? at h ⊢
  obtain ⟨ci, hci, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hx.find hci]
  rfl

/-- Consing the same non-inductive constant onto both sides preserves `EnvExt`
unconditionally. -/
theorem EnvExt.cons_same_nonind {env X : Env md} (hx : EnvExt env X) {c : ConstantInfo md}
    (hni : ∀ cv caps, c ≠ .indInfo cv caps) :
    EnvExt ⟨c :: env.consts⟩ ⟨c :: X.consts⟩ where
  find := fun {k} {_} h => by
    rw [Env.find?_cons] at h ⊢
    by_cases hck : c.name = k
    · rw [if_pos hck] at h ⊢; exact h
    · rw [if_neg hck] at h ⊢; exact hx.find h
  tables := fun {T} {cv} {caps} hT => by
    rw [Env.find?_cons] at hT
    by_cases hcT : c.name = T
    · rw [if_pos hcT] at hT
      exact absurd (Option.some.inj hT) (hni cv caps)
    · rw [if_neg hcT] at hT
      rw [Env.find?_cons, Env.find?_cons]
      by_cases hcp : c.name = projTableName T
      · rw [if_pos hcp, if_pos hcp]
      · rw [if_neg hcp, if_neg hcp]
        exact hx.tables hT

/-- Consing the same constant onto both sides preserves `EnvExt` whenever an inductive's
projection table is fresh in `X`. -/
theorem EnvExt.cons_same {env X : Env md} (hx : EnvExt env X) {c : ConstantInfo md}
    (hpt : ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none) :
    EnvExt ⟨c :: env.consts⟩ ⟨c :: X.consts⟩ where
  find := fun {k} {_} h => by
    rw [Env.find?_cons] at h ⊢
    by_cases hck : c.name = k
    · rw [if_pos hck] at h ⊢; exact h
    · rw [if_neg hck] at h ⊢; exact hx.find h
  tables := fun {T} {cv} {caps} hT => by
    rw [Env.find?_cons] at hT
    by_cases hcT : c.name = T
    · rw [if_pos hcT] at hT
      obtain rfl := Option.some.inj hT
      have hTname : cv.name = T := hcT
      rw [Env.find?_cons, Env.find?_cons]
      by_cases hcp : (ConstantInfo.indInfo cv caps).name = projTableName T
      · rw [if_pos hcp, if_pos hcp]
      · rw [if_neg hcp, if_neg hcp]
        have hXnone : X.find? (projTableName T) = none := by
          rw [← hTname]; exact hpt cv caps rfl
        rw [hXnone, hx.find?_eq_none_of hXnone]
    · rw [if_neg hcT] at hT
      rw [Env.find?_cons, Env.find?_cons]
      by_cases hcp : c.name = projTableName T
      · rw [if_pos hcp, if_pos hcp]
      · rw [if_neg hcp, if_neg hcp]
        exact hx.tables hT

/-- Appending the same list of non-inductive constants onto both sides preserves `EnvExt`. -/
theorem EnvExt.append_same_nonind {env X : Env md} (hx : EnvExt env X) :
    ∀ {cs : List (ConstantInfo md)},
      (∀ c ∈ cs, ∀ cv caps, c ≠ .indInfo cv caps) →
      EnvExt ⟨cs ++ env.consts⟩ ⟨cs ++ X.consts⟩
  | [], _ => hx
  | c :: cs, hni =>
    (EnvExt.append_same_nonind hx fun x hx' => hni x (List.mem_cons_of_mem c hx')).cons_same_nonind
      (hni c List.mem_cons_self)

theorem EnvExt.consSumCtors_same {nP : Nat} :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {env X : Env md},
      EnvExt env X → EnvExt (consSumCtors nP ctorsA env) (consSumCtors nP ctorsA X)
  | [], _, _, hx => hx
  | _ :: _, _, _, hx =>
    EnvExt.consSumCtors_same (hx.cons_same_nonind fun _ _ h => nomatch h)

end Ix.Kernel

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key Level LevelParam ConstantVal ConstantInfo IndCaps
  InductiveShape NativeParts RecRule RecFieldKind ReducibilityHint BasisKind Declaration
  EnvExt consSumCtors sumRules nativeFieldsOk nativeOpenedOk nativeCaps nativeCapsAt
  openPisAtFvars projTableName projFnName auxKey eqName eqA natName natZeroName
  natSuccName boolName boolTrueName boolFalseName natPredName natBeqName natBleName
  natOpNames natDivModNames natOpDeps natOpEquations natOpGuard natOpCod natOpTyPinned
  natOpStoredOk natLitSupported divModEnvGuard divModCertGuard divModCertsGuard
  divModCertStmts divModCertApplied stdAxiomOk propextName choiceName sorryAxName
  quotSoundName basisPinHit recRuleKOf recRuleEtaOf recRuleBits nestedRuleShape
  checkNativeRules checkStructProjTable checkNativeTable EnvWF)

/-! ## Weakening package -/

/-- A judgement package whose four environment-dependent relations weaken along `EnvExt`. -/
structure JudgementsWeaken (J : Judgements md) : Prop where
  annot : ∀ {E X : Env md} {d : Nat} {e e' : Expr md},
    EnvExt E X → J.annot E d e e' → J.annot X d e e'
  infer : ∀ {E X : Env md} {d : Nat} {e t : Expr md},
    EnvExt E X → J.infer E d e t → J.infer X d e t
  defeq : ∀ {E X : Env md} {d : Nat} {a b : Expr md},
    EnvExt E X → J.defeq E d a b → J.defeq X d a b
  sort : ∀ {E X : Env md} {d : Nat} {t : Expr md} {u : Level},
    EnvExt E X → J.sort E d t u → J.sort X d t u

/-! ## Lookup and syntax helpers -/

/-- If a key is absent from `added ++ env` and absent from `X`, it is absent from
`added ++ X`. -/
theorem find?_append_none_of_base {env X : Env md} {k : Key md} :
    ∀ {added : List (ConstantInfo md)},
      (⟨added ++ env.consts⟩ : Env md).find? k = none → X.find? k = none →
      (⟨added ++ X.consts⟩ : Env md).find? k = none
  | [], _, hX => hX
  | c :: cs, he, hX => by
    change Env.find? ⟨c :: (cs ++ env.consts)⟩ k = none at he
    change Env.find? ⟨c :: (cs ++ X.consts)⟩ k = none
    rw [Ix.Kernel.Env.find?_cons] at he ⊢
    split at he
    · exact nomatch he
    · next hne =>
      rw [if_neg hne]
      exact find?_append_none_of_base he hX

/-- The constructor constants prepended by `consSumCtors`, in storage order. -/
def sumCtorInfos (nP : Nat) (ctorsA : List (ConstantVal md × Nat)) : List (ConstantInfo md) :=
  (ctorsA.map fun c => ConstantInfo.ctorInfo c.1 nP c.2).reverse

theorem consSumCtors_eq_append (nP : Nat) :
    ∀ (ctorsA : List (ConstantVal md × Nat)) (env : Env md),
      consSumCtors nP ctorsA env = ⟨sumCtorInfos nP ctorsA ++ env.consts⟩
  | [], _ => rfl
  | c :: cs, env => by
    simp only [consSumCtors, consSumCtors_eq_append nP cs, sumCtorInfos, List.map_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem constsResolve_piResult {env : Env md} :
    ∀ {e : Expr md}, e.constsResolve env = true → e.piResult.constsResolve env = true
  | .forallE _ b _, h => by
    simp only [Ix.Kernel.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Expr.piResult]
    exact constsResolve_piResult h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h
  | .lam _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

theorem constsResolve_getAppFn {env : Env md} :
    ∀ {e : Expr md}, e.constsResolve env = true → e.getAppFn.constsResolve env = true
  | .app f _, h => by
    simp only [Ix.Kernel.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Expr.getAppFn]
    exact constsResolve_getAppFn h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => h

theorem constsResolveShallow_ext {E X : Env md} (hx : EnvExt E X) {e : Expr md}
    (h : e.constsResolveShallow E = true) : e.constsResolveShallow X = true :=
  constsResolve_ext hx h

theorem piResult_of_stripPis :
    ∀ {k : Nat} {e body : Expr md} {bs : List (Expr md × Ix.Kernel.BinderMeta)},
      e.stripPis k = some (bs, body) → e.piResult = body.piResult
  | 0, _, _, _, h => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]
  | _ + 1, .forallE _ b _, _, _, h => by
    simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h', heq⟩ := h
    obtain ⟨-, rfl⟩ := Prod.mk.inj heq
    simp only [Ix.Kernel.Expr.piResult]
    exact piResult_of_stripPis h'
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Ix.Kernel.Expr.stripPis] at h

theorem piResult_mkAppN :
    ∀ (args : List (Expr md)) (f : Expr md),
      f.piResult = f → (Expr.mkAppN f args).piResult = Expr.mkAppN f args
  | [], _, hf => hf
  | a :: as, f, _ => piResult_mkAppN as (.app f a) rfl

/-- Every stored constructor's type has all its referenced constants resolving in `env`. -/
def CtorTypesResolve (env : Env md) : Prop :=
  ∀ {k : Key md} {cv : ConstantVal md} {cnP cnF : Nat},
    env.find? k = some (.ctorInfo cv cnP cnF) → cv.type.constsResolve env = true

theorem ctorTypesResolve_of_envWF {env : Env md} (henv : EnvWF env) : CtorTypesResolve env :=
  fun h => (henv _ (List.mem_of_find?_eq_some h)).2.2.1

theorem Forall₂.imp {α β : Type} {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, Forall₂ R l₁ l₂ → Forall₂ S l₁ l₂
  | [], [], .nil => .nil
  | _, _, .cons hr hrest => .cons (hRS _ _ hr) (Forall₂.imp hRS hrest)

theorem Forall₂.imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β},
      Forall₂ R l₁ l₂ → (∀ a ∈ l₁, ∀ b ∈ l₂, R a b → S a b) → Forall₂ S l₁ l₂
  | [], [], .nil, _ => .nil
  | a :: _, b :: _, .cons hr hrest, hRS =>
    .cons (hRS a List.mem_cons_self b List.mem_cons_self hr)
      (Forall₂.imp_mem hrest fun x hx y hy =>
        hRS x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

/-! ## Monotonicity of environment guards -/

theorem natLitSupported_ext {env X : Env md} (hx : EnvExt env X)
    (h : natLitSupported env = true) : natLitSupported X = true := by
  simp only [natLitSupported, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases hf : env.find? natName with
    | none => rw [hf] at h1; exact nomatch h1
    | some _ => rw [hx.find hf]; rw [hf] at h1; exact h1
  · cases hf : env.find? natZeroName with
    | none => rw [hf] at h2; exact nomatch h2
    | some _ => rw [hx.find hf]; rw [hf] at h2; exact h2
  · cases hf : env.find? natSuccName with
    | none => rw [hf] at h3; exact nomatch h3
    | some _ => rw [hx.find hf]; rw [hf] at h3; exact h3

theorem natOpCod_ext {env X : Env md} (hx : EnvExt env X) {c : Key md} {e : Expr md}
    (h : natOpCod env c e = true) : natOpCod X c e = true := by
  unfold natOpCod at h ⊢
  split
  · next hc =>
    rw [if_pos hc] at h
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    cases hf : env.find? boolName with
    | none => rw [hf] at h; exact nomatch h.2
    | some _ => rw [hx.find hf]; rw [hf] at h; exact h.2
  · next hc =>
    rw [if_neg hc] at h
    exact h

theorem natOpTyPinned_ext {env X : Env md} (hx : EnvExt env X) {c : Key md} {ty : Expr md}
    (h : natOpTyPinned env c ty = true) : natOpTyPinned X c ty = true := by
  unfold natOpTyPinned at h ⊢
  split
  · next hc =>
    rw [if_pos hc] at h
    cases ty with
    | forallE _ _ _ =>
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, natOpCod_ext hx h.2⟩
    | _ => exact nomatch h
  · next hc =>
    rw [if_neg hc] at h
    cases ty with
    | forallE _ body _ =>
      cases body with
      | forallE _ _ _ =>
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, natOpCod_ext hx h.2⟩
      | _ => exact nomatch h
    | _ => exact nomatch h

theorem natOpStoredOk_ext {env X : Env md} (hx : EnvExt env X) {n : Key md}
    (h : natOpStoredOk env n = true) : natOpStoredOk X n = true := by
  unfold natOpStoredOk at h ⊢
  cases hf : env.find? n with
  | none => rw [hf] at h; exact nomatch h
  | some ci =>
    rw [hx.find hf]
    rw [hf] at h
    cases ci with
    | defnInfo _ _ _ =>
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, natOpTyPinned_ext hx h.2⟩
    | _ => exact nomatch h

theorem natOpGuard_ext {env X : Env md} (hx : EnvExt env X) {c : Key md}
    (h : natOpGuard env c = true) : natOpGuard X c = true := by
  unfold natOpGuard at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨hlit, hdeps⟩, hbool⟩ := h
  refine ⟨⟨natLitSupported_ext hx hlit, ?_⟩, ?_⟩
  · rw [List.all_eq_true] at hdeps ⊢
    intro n hn
    have hdn := hdeps n hn
    cases hf : env.find? n with
    | none => rw [hf] at hdn; exact nomatch hdn
    | some _ => rw [hx.find hf]; rw [hf] at hdn; exact hdn
  · split
    · next hc =>
      rw [if_pos hc] at hbool
      simp only [Bool.and_eq_true] at hbool ⊢
      refine ⟨?_, ?_⟩
      · cases hf : env.find? boolTrueName with
        | none => rw [hf] at hbool; exact nomatch hbool.1
        | some _ => rw [hx.find hf]; rw [hf] at hbool; exact hbool.1
      · cases hf : env.find? boolFalseName with
        | none => rw [hf] at hbool; exact nomatch hbool.2
        | some _ => rw [hx.find hf]; rw [hf] at hbool; exact hbool.2
    · rfl

theorem divModEnvGuard_ext {env X : Env md} (hx : EnvExt env X) {c : Key md}
    (h : divModEnvGuard env c = true) : divModEnvGuard X c = true := by
  unfold divModEnvGuard at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hg, hdeps⟩, heq⟩, hbt⟩, hbf⟩ := h
  refine ⟨⟨⟨⟨natOpGuard_ext hx hg, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true] at hdeps ⊢
    intro n hn
    exact natOpStoredOk_ext hx (hdeps n hn)
  · cases hf : env.find? eqName with
    | none => rw [hf] at heq; exact nomatch heq
    | some _ => rw [hx.find hf]; rw [hf] at heq; exact heq
  · cases hf : env.find? boolTrueName with
    | none => rw [hf] at hbt; exact nomatch hbt
    | some _ => rw [hx.find hf]; rw [hf] at hbt; exact hbt
  · cases hf : env.find? boolFalseName with
    | none => rw [hf] at hbf; exact nomatch hbf
    | some _ => rw [hx.find hf]; rw [hf] at hbf; exact hbf

theorem divModCertGuard_ext {env X : Env md} (hx : EnvExt env X) {c : Key md}
    {annVal : Expr md} {hyps : List (Expr md)} {eqE proof : Expr md}
    (h : divModCertGuard env c annVal hyps eqE proof = true) :
    divModCertGuard X c annVal hyps eqE proof = true := by
  unfold divModCertGuard at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, constsResolve_ext hx h4⟩, ?_⟩, constsResolve_ext hx h6⟩
  rw [List.all_eq_true] at h5 ⊢
  intro e he
  exact constsResolve_ext hx (h5 e he)

theorem divModCertsGuard_ext {env X : Env md} (hx : EnvExt env X) {proofs : List (Expr md)}
    {c : Key md} {annVal : Expr md}
    (h : divModCertsGuard proofs env c annVal = true) :
    divModCertsGuard proofs X c annVal = true := by
  unfold divModCertsGuard at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro p hp
  exact divModCertGuard_ext hx (h p hp)

theorem stdAxiomOk_ext {env X : Env md} (hx : EnvExt env X) {cvA : ConstantVal md}
    (h : stdAxiomOk env cvA = true) : stdAxiomOk X cvA = true := by
  unfold stdAxiomOk at h ⊢
  split
  · next hc1 =>
    rw [if_pos hc1] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨heq, hiff⟩, hintro⟩, hrec⟩, hpin⟩ := h
    refine ⟨⟨⟨⟨hx.find heq, ?_⟩, ?_⟩, ?_⟩, hpin⟩
    · cases hf : env.find? Ix.Kernel.iffName with
      | none => rw [hf] at hiff; exact nomatch hiff
      | some _ => rw [hx.find hf]; rw [hf] at hiff; exact hiff
    · cases hf : env.find? Ix.Kernel.iffIntroName with
      | none => rw [hf] at hintro; exact nomatch hintro
      | some _ => rw [hx.find hf]; rw [hf] at hintro; exact hintro
    · cases hf : env.find? Ix.Kernel.iffRecName with
      | none => rw [hf] at hrec; exact nomatch hrec
      | some _ => rw [hx.find hf]; rw [hf] at hrec; exact hrec
  · next hc1 =>
    rw [if_neg hc1] at h
    split
    · next hc2 =>
      rw [if_pos hc2] at h
      simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨⟨⟨hne, hni⟩, hnr⟩, hpin⟩ := h
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hpin⟩
      · cases hf : env.find? Ix.Kernel.nonemptyName with
        | none => rw [hf] at hne; exact nomatch hne
        | some _ => rw [hx.find hf]; rw [hf] at hne; exact hne
      · cases hf : env.find? Ix.Kernel.nonemptyIntroName with
        | none => rw [hf] at hni; exact nomatch hni
        | some _ => rw [hx.find hf]; rw [hf] at hni; exact hni
      · cases hf : env.find? Ix.Kernel.nonemptyRecName with
        | none => rw [hf] at hnr; exact nomatch hnr
        | some _ => rw [hx.find hf]; rw [hf] at hnr; exact hnr
    · next hc2 =>
      rw [if_neg hc2] at h
      exact nomatch h

theorem stdAxiomOk_false_of_ne (env : Env md) {cvA : ConstantVal md}
    (h1 : cvA.name ≠ propextName) (h2 : cvA.name ≠ choiceName) :
    stdAxiomOk env cvA = false := by
  unfold stdAxiomOk
  rw [if_neg h1, if_neg h2]

theorem stdAxiomOk_name_eq {env : Env md} {cvA : ConstantVal md}
    (h : stdAxiomOk env cvA = true) :
    cvA.name = propextName ∨ cvA.name = choiceName := by
  unfold stdAxiomOk at h
  by_cases h1 : cvA.name = propextName
  · exact Or.inl h1
  · rw [if_neg h1] at h
    by_cases h2 : cvA.name = choiceName
    · exact Or.inr h2
    · rw [if_neg h2] at h; exact nomatch h

theorem recRuleKOf_eq_of_ext {env X : Env md} (hx : EnvExt env X) {ctor : Key md}
    {cvj : ConstantVal md} {cnP cnF : Nat}
    (hctor : env.find? ctor = some (.ctorInfo cvj cnP cnF))
    (hres : cvj.type.constsResolve env = true) :
    recRuleKOf X.find? ctor = recRuleKOf env.find? ctor := by
  unfold recRuleKOf
  rw [hctor, hx.find hctor]
  dsimp only
  have hfn : cvj.type.piResult.getAppFn.constsResolve env = true :=
    constsResolve_getAppFn (constsResolve_piResult hres)
  cases hd : cvj.type.piResult.getAppFn with
  | const T _ =>
    rw [hd] at hfn
    simp only [Ix.Kernel.Expr.constsResolve] at hfn
    obtain ⟨cT, hcT⟩ := Option.isSome_iff_exists.mp hfn
    dsimp only
    rw [hcT, hx.find hcT]
  | _ => rfl

theorem recRuleEtaOf_eq_of_ext {env X : Env md} (hx : EnvExt env X) {recName ctor : Key md}
    {cvj : ConstantVal md} {cnP cnF : Nat}
    (hctor : env.find? ctor = some (.ctorInfo cvj cnP cnF))
    (hres : cvj.type.constsResolve env = true) :
    recRuleEtaOf X.find? recName ctor = recRuleEtaOf env.find? recName ctor := by
  unfold recRuleEtaOf
  rw [hctor, hx.find hctor]
  dsimp only
  have hfn : cvj.type.piResult.getAppFn.constsResolve env = true :=
    constsResolve_getAppFn (constsResolve_piResult hres)
  cases hd : cvj.type.piResult.getAppFn with
  | const T _ =>
    rw [hd] at hfn
    simp only [Ix.Kernel.Expr.constsResolve] at hfn
    obtain ⟨cT, hcT⟩ := Option.isSome_iff_exists.mp hfn
    dsimp only
    rw [hcT, hx.find hcT]
  | _ => rfl

theorem recRuleBits_eq_of_ext {env X : Env md} (hx : EnvExt env X) {recName : Key md}
    {rl : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat}
    (hctor : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF))
    (hres : cvj.type.constsResolve env = true) :
    recRuleBits X.find? recName rl = recRuleBits env.find? recName rl := by
  unfold recRuleBits
  rw [recRuleKOf_eq_of_ext hx hctor hres, recRuleEtaOf_eq_of_ext hx hctor hres]

theorem consumeWrapper_ext {env X : Env md} (hx : EnvExt env X) {t a : Expr md}
    (h : consumeWrapper env.find? t = some a) : consumeWrapper X.find? t = some a := by
  obtain ⟨w, us, rest, rfl, hw⟩ := consumeWrapper_inv h
  apply consumeWrapper_mkAppN
  unfold wrapperArity at hw ⊢
  cases hfw : env.find? w with
  | none => rw [hfw] at hw; exact nomatch hw
  | some _ => rw [hx.find hfw]; rw [hfw] at hw; exact hw

theorem ConsumeStar.ext {env X : Env md} (hx : EnvExt env X) {t a : Expr md}
    (h : ConsumeStar env.find? t a) : ConsumeStar X.find? t a := by
  induction h with
  | refl t => exact .refl t
  | step hc _ ih => exact .step (consumeWrapper_ext hx hc) ih

theorem WrapRel.ext {env X : Env md} (hx : EnvExt env X) {g d : Expr md}
    (h : WrapRel env.find? g d) : WrapRel X.find? g d :=
  WrapRel.rec
    (motive_1 := fun g d _ => WrapRel X.find? g d)
    (motive_2 := fun t t' _ => WrapDom X.find? t t')
    (bvar := fun i => .bvar i)
    (fvar := fun _ ih => .fvar ih)
    (sort := fun h => .sort h)
    (const := fun h => .const h)
    (lit := fun l => .lit l)
    (app := fun _ _ ihf iha => .app ihf iha)
    (lam := fun hpw _ _ ihd ihb => .lam hpw ihd ihb)
    (forallE := fun hpw _ _ ihd ihb => .forallE hpw ihd ihb)
    (letE := fun _ _ _ iht ihv ihb => .letE iht ihv ihb)
    (proj := fun _ ih => .proj ih)
    (zeta := fun _ ih => .zeta ih)
    (keep := fun _ ih => .keep ih)
    (consume := fun hc _ ih => .consume (consumeWrapper_ext hx hc) ih)
    h

theorem SymWrapT.ext {env X : Env md} (hx : EnvExt env X) {g d : Expr md}
    (h : SymWrapT env.find? g d) : SymWrapT X.find? g d := by
  induction h with
  | bvar i => exact .bvar i
  | fvar i t t' => exact .fvar i t t'
  | sort h => exact .sort h
  | const h => exact .const h
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lamL hpw hs _ _ ihw ihb => exact .lamL hpw (hs.ext hx) ihw ihb
  | lamR hpw hs _ _ ihw ihb => exact .lamR hpw (hs.ext hx) ihw ihb
  | forallEL hpw hs _ _ ihw ihb => exact .forallEL hpw (hs.ext hx) ihw ihb
  | forallER hpw hs _ _ ihw ihb => exact .forallER hpw (hs.ext hx) ihw ihb
  | proj _ ih => exact .proj ih

theorem TwinRuleMatch.ext {env X : Env md} (hx : EnvExt env X) {f : Key md → Key md}
    {tyW' rhsC rhsW' : Expr md} (h : TwinRuleMatch env.find? f tyW' rhsC rhsW') :
    TwinRuleMatch X.find? f tyW' rhsC rhsW' :=
  ⟨h.1.ext hx, h.2⟩

theorem nestedRuleShape_ext {env' X' envSelf XSelf : Env md}
    (hx' : EnvExt env' X') (hxSelf : EnvExt envSelf XSelf)
    {cvName : Key md} {lps : List LevelParam} {tyA : Expr md} {mI rP cnP j : Nat}
    {lvls : List Level} {pins : List (Expr md)}
    (h : nestedRuleShape env' envSelf cvName lps tyA mI rP cnP j = some (lvls, pins)) :
    nestedRuleShape X' XSelf cvName lps tyA mI rP cnP j = some (lvls, pins) := by
  unfold nestedRuleShape at h ⊢
  split at h
  · next hcond =>
    split
    · cases hst : tyA.stripPis mI with
      | none => rw [hst] at h; exact nomatch h
      | some p =>
        rw [hst] at h
        cases p with
        | mk _ rest =>
          dsimp only at h ⊢
          cases rest with
          | forallE dom _ _ =>
            dsimp only at h ⊢
            cases hfn : dom.getAppFn with
            | const _ _ =>
              rw [hfn] at h
              dsimp only at h ⊢
              split at h
              · next hok =>
                split
                · exact h
                · next hnok =>
                  exfalso
                  apply hnok
                  refine ⟨hok.1, hok.2.1, hok.2.2.1, ?_, hok.2.2.2.2⟩
                  have hall := List.all_eq_true.mp hok.2.2.2.1
                  refine List.all_eq_true.mpr fun pin hpin => ?_
                  have hp := hall pin hpin
                  simp only [Bool.and_eq_true] at hp ⊢
                  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2⟩, constsResolve_ext hxSelf hp.1.2⟩, hp.2⟩
              · exact nomatch h
            | _ => rw [hfn] at h; exact nomatch h
          | _ => exact nomatch h
    · next hnc =>
      exfalso
      apply hnc
      obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp hcond.1
      exact ⟨by rw [hx'.findCV? hcv]; rfl, hcond.2⟩
  · exact nomatch h

theorem nativeOpenedOk_ext {env X : Env md} (hx : EnvExt env X) {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {cty : Expr md} {nF : Nat}
    {ks : List RecFieldKind}
    (h : nativeOpenedOk env T lps nP nIdx cty nF ks = true) :
    nativeOpenedOk X T lps nP nIdx cty nF ks = true := by
  unfold nativeOpenedOk at h ⊢
  cases ho1 : openPisAtFvars nP cty 0 with
  | none => rw [ho1] at h; exact nomatch h
  | some p1 =>
    rw [ho1] at h
    cases p1 with
    | mk fvsP crest =>
      dsimp only at h ⊢
      cases ho2 : openPisAtFvars nF crest nP with
      | none => rw [ho2] at h; exact nomatch h
      | some p2 =>
        rw [ho2] at h
        cases p2 with
        | mk xFvs xrest =>
          dsimp only at h ⊢
          simp only [Bool.and_eq_true] at h ⊢
          obtain ⟨hrest, hfields⟩ := h
          refine ⟨?_, ?_⟩
          · rw [List.all_eq_true] at hrest ⊢
            intro e he
            exact constsResolveShallow_ext hx (hrest e he)
          · rw [List.all_eq_true] at hfields ⊢
            intro i hi
            have hfi := hfields i hi
            cases hx_i : xFvs[i]? with
            | none => rw [hx_i] at hfi; exact nomatch hfi
            | some x =>
              rw [hx_i] at hfi
              dsimp only at hfi ⊢
              cases hks : ks.getD i .ordinary with
              | ordinary =>
                rw [hks] at hfi
                dsimp only at hfi ⊢
                exact constsResolveShallow_ext hx hfi
              | recursive =>
                rw [hks] at hfi
                dsimp only at hfi ⊢
                simp only [Bool.and_eq_true] at hfi ⊢
                obtain ⟨⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hr6⟩ := hfi
                refine ⟨⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, ?_⟩, hr5⟩, hr6⟩
                rw [List.all_eq_true] at hr4 ⊢
                intro e he
                exact constsResolveShallow_ext hx (hr4 e he)
              | reflexive =>
                rw [hks] at hfi
                dsimp only at hfi ⊢
                cases ho3 : openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
                | none => rw [ho3] at hfi; exact nomatch hfi
                | some p3 =>
                  rw [ho3] at hfi
                  cases p3 with
                  | mk afvs body =>
                    dsimp only at hfi ⊢
                    simp only [Bool.and_eq_true] at hfi ⊢
                    obtain ⟨⟨⟨⟨⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩, hx5⟩, hx6⟩, hx7⟩, hx8⟩ := hfi
                    refine ⟨⟨⟨⟨⟨⟨⟨hx1, ?_⟩, hx3⟩, hx4⟩, hx5⟩, ?_⟩, hx7⟩, hx8⟩
                    · rw [List.all_eq_true] at hx2 ⊢
                      intro a ha
                      exact constsResolveShallow_ext hx (hx2 a ha)
                    · rw [List.all_eq_true] at hx6 ⊢
                      intro e he
                      exact constsResolveShallow_ext hx (hx6 e he)
              | negative => rw [hks] at hfi; exact nomatch hfi
              | unsupported => rw [hks] at hfi; exact nomatch hfi

theorem nativeFieldsOk_ext {env X : Env md} (hx : EnvExt env X) {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {ctorsA : List (ConstantVal md × Nat)}
    {kinds : List (List RecFieldKind)}
    (h : nativeFieldsOk env T lps nP nIdx ctorsA kinds = true) :
    nativeFieldsOk X T lps nP nIdx ctorsA kinds = true := by
  unfold nativeFieldsOk at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨hlen, hall⟩ := h
  refine ⟨hlen, ?_⟩
  rw [List.all_eq_true] at hall ⊢
  intro j hj
  have hfj := hall j hj
  cases hc : ctorsA[j]? with
  | none => rw [hc] at hfj; exact nomatch hfj
  | some cA =>
    rw [hc] at hfj
    dsimp only at hfj ⊢
    cases hk : kinds[j]? with
    | none => rw [hk] at hfj; exact nomatch hfj
    | some ks =>
      rw [hk] at hfj
      dsimp only at hfj ⊢
      simp only [Bool.and_eq_true] at hfj ⊢
      exact ⟨hfj.1, nativeOpenedOk_ext hx hfj.2⟩

theorem checkNativeRules_ext {envR XR : Env md} (hx : EnvExt envR XR)
    {rlps : List LevelParam} {T : Key md} {lps : List LevelParam} {elim : LevelParam}
    {large : Bool} {nP nIdx : Nat} {tty : Expr md}
    {ctors : List (Key md × Nat × Expr md × List Nat)} {recC : Key md} {rlvls : List Level} :
    ∀ {k j : Nat} {rhss : List (Expr md)},
      checkNativeRules (m := Ix.Kernel.CheckM md) envR rlps T lps elim large nP nIdx
        tty ctors recC rlvls k j = .ok rhss →
      checkNativeRules (m := Ix.Kernel.CheckM md) XR rlps T lps elim large nP nIdx
        tty ctors recC rlvls k j = .ok rhss
  | 0, _, _, h => h
  | k + 1, j, rhss, h => by
    unfold checkNativeRules at h ⊢
    obtain ⟨rhs, hrh, h⟩ := Ix.Kernel.exceptBind_ok h
    by_cases h1 : (rhs.allLevelParamsDefined rlps && rhs.constsResolve envR &&
        rhs.looseBVarsBounded 0 && !rhs.hasFvar) = true
    · rw [if_pos h1] at h
      have h1X : (rhs.allLevelParamsDefined rlps && rhs.constsResolve XR &&
          rhs.looseBVarsBounded 0 && !rhs.hasFvar) = true := by
        simp only [Bool.and_eq_true] at h1 ⊢
        exact ⟨⟨⟨h1.1.1.1, constsResolve_ext hx h1.1.1.2⟩, h1.1.2⟩, h1.2⟩
      obtain ⟨rest, hrest, h⟩ := Ix.Kernel.exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hrestX := checkNativeRules_ext hx hrest
      rw [hrh]
      simp only [bind, Except.bind]
      rw [if_pos h1X]
      simp only [hrestX, pure, Except.pure]
    · rw [if_neg h1] at h
      exfalso
      simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem checkStructProjTable_ext {env X envOut : Env md} (hx : EnvExt env X)
    {T C : Key md} {lps : List LevelParam} {nP nF : Nat} {rs : Level}
    {guards : List Level} {off : Nat} {cvCa : ConstantVal md}
    (hfn : (List.range nF).all (fun j => (X.find? (projFnName T j)).isNone) = true)
    (ht : X.find? (projTableName T) = none)
    (h : checkStructProjTable (m := Ix.Kernel.CheckM md) T C lps nP nF rs guards off
      cvCa env = .ok envOut) :
    ∃ tbl : Ix.Kernel.ProjTable md,
      envOut = ⟨.projInfo tbl :: env.consts⟩ ∧
      checkStructProjTable (m := Ix.Kernel.CheckM md) T C lps nP nF rs guards off
        cvCa X = .ok ⟨.projInfo tbl :: X.consts⟩ := by
  obtain ⟨bodies, hb, ⟨hsize, hall⟩, -, -, rfl⟩ := Ix.Kernel.checkStructProjTable_inv h
  have hallX : bodies.all (fun b => !b.hasFvar &&
      b.allLevelParamsDefined lps && b.constsResolve X &&
      b.looseBVarsBounded (nP + 1)) = true := by
    refine Array.all_eq_true_iff_forall_mem.mpr fun b hbm => ?_
    have hbi := (Array.all_eq_true_iff_forall_mem.mp hall) b hbm
    simp only [Bool.and_eq_true] at hbi ⊢
    exact ⟨⟨⟨hbi.1.1.1, hbi.1.1.2⟩, constsResolve_ext hx hbi.1.2⟩, hbi.2⟩
  exact ⟨⟨T, lps, nP, C, nF, rs, bodies, guards, off⟩, rfl,
    checkStructProjTable_of hb ⟨hsize, hallX⟩ hfn ht⟩

theorem sumRules_eq_of_ext {env X : Env md} (hx : EnvExt env X) {recName : Key md}
    {nP mI rP : Nat} {recTy : Expr md} :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {rhss : List (Expr md)},
      (∀ c ∈ ctorsA, env.find? c.1.name = some (.ctorInfo c.1 nP c.2) ∧
        ∃ T us, (c.1.type.piResult).getAppFn = .const T us ∧ (env.find? T).isSome = true) →
      sumRules X.find? recName nP mI rP recTy ctorsA rhss =
        sumRules env.find? recName nP mI rP recTy ctorsA rhss
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, rhs :: rhss, hctors => by
    simp only [sumRules]
    obtain ⟨hfc, T, us, hfn, hT⟩ := hctors c List.mem_cons_self
    obtain ⟨cT, hcT⟩ := Option.isSome_iff_exists.mp hT
    have hK : recRuleKOf X.find? c.1.name = recRuleKOf env.find? c.1.name := by
      unfold recRuleKOf
      rw [hfc, hx.find hfc]
      dsimp only
      rw [hfn]
      dsimp only
      rw [hcT, hx.find hcT]
    have hE : recRuleEtaOf X.find? recName c.1.name = recRuleEtaOf env.find? recName c.1.name := by
      unfold recRuleEtaOf
      rw [hfc, hx.find hfc]
      dsimp only
      rw [hfn]
      dsimp only
      rw [hcT, hx.find hcT]
    have hbits : recRuleBits X.find? recName
        { ctor := c.1.name, nfields := c.2, ctorParams := nP,
          fire := if Expr.recRulePlain recTy mI rP nP c.1.levelParams then .plain else .inert,
          rhs := rhs, paramsBlind := true } =
        recRuleBits env.find? recName
        { ctor := c.1.name, nfields := c.2, ctorParams := nP,
          fire := if Expr.recRulePlain recTy mI rP nP c.1.levelParams then .plain else .inert,
          rhs := rhs, paramsBlind := true } := by
      unfold recRuleBits
      rw [hK, hE]
    rw [hbits, sumRules_eq_of_ext hx (fun c' hc' => hctors c' (List.mem_cons_of_mem c hc'))]

/-! ## Constant-header, value, axiom, and basis weakening -/

/-- Constant-header front door weakens along `EnvExt` whenever the constant name is fresh
in `X`. -/
theorem ConstantValRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {cv : ConstantVal md} {type' : Expr md}
    (hx : EnvExt env X) (hf : (X.find? cv.name).isNone = true)
    (h : ConstantValRunJ J env cv type') :
    ConstantValRunJ J X cv type' := by
  obtain ⟨-, hres, hsh, hnd, hbv, hfv, hann, hlp, hcr, stype, u, hinf, hsort⟩ := h
  exact ⟨hf, hres, hsh, hnd, hbv, hfv, hJ.annot hx hann, hlp, constsResolve_ext hx hcr,
    stype, u, hJ.infer hx hinf, hJ.sort hx hsort⟩

/-- Checked constant header weakens along `EnvExt` whenever the constant name is fresh in `X`. -/
theorem ConstantValCheckJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {cv cv' : ConstantVal md}
    (hx : EnvExt env X) (hf : X.find? cv.name = none)
    (h : ConstantValCheckJ J env cv cv') :
    ConstantValCheckJ J X cv cv' := by
  obtain ⟨type', hrun, rfl⟩ := h
  exact ⟨type', hrun.weaken hJ hx (Option.isNone_iff_eq_none.mpr hf), rfl⟩

/-- Value front door weakens along `EnvExt`. -/
theorem ValueFrontRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {cv : ConstantVal md} {value type' value' : Expr md}
    (hx : EnvExt env X) (h : ValueFrontRunJ J env cv value type' value') :
    ValueFrontRunJ J X cv value type' value' := by
  obtain ⟨hbv, hfv, hann, hlp, hcr, vtype, hinf, hdeq⟩ := h
  exact ⟨hbv, hfv, hJ.annot hx hann, hlp, constsResolve_ext hx hcr,
    vtype, hJ.infer hx hinf, hJ.defeq hx hdeq⟩

/-- Theorem declaration record weakens along `EnvExt`, adding the exact same constant. -/
theorem DeclThmRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {cv : ConstantVal md} {value : Expr md}
    (hx : EnvExt env X) (hf : X.find? cv.name = none)
    (h : DeclThmRunJ J env cv value env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ DeclThmRunJ J X cv value ⟨added ++ X.consts⟩ := by
  obtain ⟨type', value', hcv, ⟨stype, u, hinf, hsort, hzero⟩, hvf, rfl⟩ := h
  refine ⟨[.thmInfo ⟨cv.name, cv.levelParams, type'⟩ (J.thmValue value value')], rfl,
    type', value', hcv.weaken hJ hx (Option.isNone_iff_eq_none.mpr hf),
    ⟨stype, u, hJ.infer hx hinf, hJ.sort hx hsort, hzero⟩, hvf.weaken hJ hx, rfl⟩

/-- Opaque declaration record weakens along `EnvExt`, adding the exact same constant. -/
theorem DeclOpaqueRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {cv : ConstantVal md} {value : Expr md}
    (hx : EnvExt env X) (hf : X.find? cv.name = none)
    (h : DeclOpaqueRunJ J env cv value env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ DeclOpaqueRunJ J X cv value ⟨added ++ X.consts⟩ := by
  obtain ⟨type', value', hcv, hvf, rfl⟩ := h
  refine ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
    type', value', hcv.weaken hJ hx (Option.isNone_iff_eq_none.mpr hf), hvf.weaken hJ hx, rfl⟩

theorem NatEqsRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {eqs : List (Expr md × Expr md)}
    (hx : EnvExt env X) (h : NatEqsRunJ J env eqs) :
    NatEqsRunJ J X eqs :=
  fun eq heq => hJ.defeq hx (h eq heq)

theorem DivModCertsJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {c : Key md} {annVal : Expr md}
    (hx : EnvExt env X) :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      DivModCertsJ J env c annVal stmts proofs →
      DivModCertsJ J X c annVal stmts proofs
  | _, _, .nil => .nil
  | _, _, .cons hg hann hinf hdeq rest =>
    .cons (divModCertGuard_ext hx hg) (hJ.annot hx hann) (hJ.infer hx hinf) (hJ.defeq hx hdeq)
      (DivModCertsJ.weaken hJ hx rest)

theorem DivModCertRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X X₂ : Env md} {c : Key md} {value' : Expr md}
    (hx : EnvExt env X) (hx₂ : EnvExt env₂ X₂)
    (h : DivModCertRunJ J env env₂ c value') :
    DivModCertRunJ J X X₂ c value' := by
  obtain ⟨hgd, proofs, hcg, hcerts⟩ := h
  exact ⟨divModEnvGuard_ext hx₂ hgd, proofs, divModCertsGuard_ext hx hcg,
    hcerts.weaken hJ hx⟩

/-- Definition declaration record weakens along `EnvExt`, adding the exact same constant. -/
theorem DeclDefnRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {cv : ConstantVal md} {value : Expr md} {hint : ReducibilityHint}
    (hx : EnvExt env X) (hf : X.find? cv.name = none)
    (h : DeclDefnRunJ J env cv value hint env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclDefnRunJ J X cv value hint ⟨added ++ X.consts⟩ := by
  obtain ⟨type', value', hcv, hvf, rfl, hnat, hdm⟩ := h
  let ci : ConstantInfo md := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint
  have hx₂ : EnvExt ⟨ci :: env.consts⟩ ⟨ci :: X.consts⟩ :=
    hx.cons_same_nonind fun _ _ heq => nomatch heq
  refine ⟨[ci], rfl, type', value', hcv.weaken hJ hx (Option.isNone_iff_eq_none.mpr hf),
    hvf.weaken hJ hx, rfl, ?_, ?_⟩
  · intro hc
    obtain ⟨hg, hdeps, heqs⟩ := hnat hc
    refine ⟨natOpGuard_ext hx₂ hg, ?_, heqs.weaken hJ hx⟩
    rw [List.all_eq_true] at hdeps ⊢
    intro n hn
    exact natOpStoredOk_ext hx₂ (hdeps n hn)
  · intro hc
    exact (hdm hc).weaken hJ hx hx₂

/-- Axiom declaration record weakens along `EnvExt`: either the step installs nothing
(`env₂ = env`), or it installs the exact same constant over `X`. -/
theorem DeclAxiomRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {cv : ConstantVal md}
    (hx : EnvExt env X)
    (hf : cv.name = propextName ∨ cv.name = choiceName → X.find? cv.name = none)
    (h : DeclAxiomRunJ J env cv env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ DeclAxiomRunJ J X cv ⟨added ++ X.consts⟩ := by
  rcases h with ⟨-, rfl⟩ | ⟨type', hcv, ⟨hok, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
  · exact Or.inl rfl
  · have hname := stdAxiomOk_name_eq hok
    have hfresh : X.find? cv.name = none := hf hname
    exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
      Or.inr ⟨type', hcv.weaken hJ hx (Option.isNone_iff_eq_none.mpr hfresh),
        Or.inl ⟨stdAxiomOk_ext hx hok, rfl⟩⟩⟩
  · exact Or.inl rfl

/-- When the axiom's name is fresh in `X` (for recognized standard or `sorryAx` axioms),
`DeclAxiomRunJ` weakens directly with an explicit `added` list (empty in the no-install arms). -/
theorem DeclAxiomRunJ.weaken_same {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {cv : ConstantVal md}
    (hx : EnvExt env X)
    (hf : cv.name = propextName ∨ cv.name = choiceName ∨ cv.name = sorryAxName →
      X.find? cv.name = none)
    (h : DeclAxiomRunJ J env cv env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ DeclAxiomRunJ J X cv ⟨added ++ X.consts⟩ := by
  rcases h with ⟨hqs, rfl⟩ | ⟨type', hcv, ⟨hok, rfl⟩ | ⟨-, hnp, hnc, hsr, rfl⟩⟩
  · exact ⟨[], rfl, Or.inl ⟨hqs, rfl⟩⟩
  · have hfresh : X.find? cv.name = none := by
      rcases stdAxiomOk_name_eq hok with h1 | h2
      · exact hf (Or.inl h1)
      · exact hf (Or.inr (Or.inl h2))
    exact ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
      Or.inr ⟨type', hcv.weaken hJ hx (Option.isNone_iff_eq_none.mpr hfresh),
        Or.inl ⟨stdAxiomOk_ext hx hok, rfl⟩⟩⟩
  · have hfresh : X.find? cv.name = none := hf (Or.inr (Or.inr hsr))
    exact ⟨[], rfl, Or.inr ⟨type', hcv.weaken hJ hx (Option.isNone_iff_eq_none.mpr hfresh),
      Or.inr ⟨stdAxiomOk_false_of_ne X hnp hnc, hnp, hnc, hsr, rfl⟩⟩⟩

private theorem BasisInstallRun.ne_of_find?_some {k : Key md} {c₀ : ConstantInfo md} :
    ∀ {cis : List (ConstantInfo md)} {env env₂ : Env md},
      BasisInstallRun env cis env₂ → env.find? k = some c₀ →
      ∀ c ∈ cis, c.name ≠ k
  | [], _, _, _, _, _, hc => nomatch hc
  | c' :: rest, env, _, ⟨hfr, hrest⟩, hfk, c, hc => by
    have hne : c'.name ≠ k := fun e => by
      rw [e, hfk] at hfr
      exact nomatch hfr
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hne
    · exact BasisInstallRun.ne_of_find?_some hrest
        (by rw [Ix.Kernel.Env.find?_cons, if_neg hne]; exact hfk) c hc'

theorem BasisInstallRun.weaken :
    ∀ {cis : List (ConstantInfo md)} {env env₂ X : Env md},
      BasisInstallRun env cis env₂ →
      (∀ c ∈ cis, X.find? c.name = none) →
      env₂ = ⟨cis.reverse ++ env.consts⟩ ∧
      BasisInstallRun X cis ⟨cis.reverse ++ X.consts⟩
  | [], _, _, _, h, _ => by subst h; exact ⟨rfl, rfl⟩
  | ci :: rest, env, _, X, ⟨_, hrest⟩, hX => by
    have hne : ∀ c ∈ rest, c.name ≠ ci.name :=
      BasisInstallRun.ne_of_find?_some hrest (Ix.Kernel.Env.find?_cons_self ci env)
    have hXrest : ∀ c ∈ rest, (⟨ci :: X.consts⟩ : Env md).find? c.name = none := by
      intro c hc
      rw [Ix.Kernel.Env.find?_cons, if_neg (Ne.symm (hne c hc))]
      exact hX c (List.mem_cons_of_mem ci hc)
    obtain ⟨henv₂, hrestX⟩ := BasisInstallRun.weaken hrest hXrest
    refine ⟨?_, Option.isNone_iff_eq_none.mpr (hX ci List.mem_cons_self), ?_⟩
    · simpa [List.reverse_cons, List.append_assoc] using henv₂
    · simpa [List.reverse_cons, List.append_assoc] using hrestX

/-- Basis declaration record weakens along `EnvExt`, adding the exact same constants. -/
theorem DeclBasisRun.weaken {env env₂ X : Env md} {kind : BasisKind}
    (hx : EnvExt env X)
    (hfresh : ∀ c ∈ kind.declsA, X.find? c.name = none)
    (h : DeclBasisRun env kind env₂) :
    env₂ = ⟨kind.declsA.reverse ++ env.consts⟩ ∧
    DeclBasisRun X kind ⟨kind.declsA.reverse ++ X.consts⟩ := by
  obtain ⟨hquot, hinst⟩ := h
  obtain ⟨henv₂, hinstX⟩ := BasisInstallRun.weaken hinst hfresh
  exact ⟨henv₂, ⟨fun hk => hx.find (hquot hk), hinstX⟩⟩

/-! ## Modeled inductive weakening (`DeclIndRunJ`) -/

theorem DefEqListJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {d : Nat} (hx : EnvExt env X) :
    ∀ {as bs : List (Expr md)}, DefEqListJ J env d as bs → DefEqListJ J X d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨hJ.defeq hx h1, DefEqListJ.weaken hJ hx h2⟩

theorem TypedListJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {d : Nat} (hx : EnvExt env X) :
    ∀ {as bs : List (Expr md)}, TypedListJ J env d as bs → TypedListJ J X d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨ty, hinf, hdeq⟩, hrest⟩ =>
    ⟨⟨ty, hJ.infer hx hinf, hJ.defeq hx hdeq⟩, TypedListJ.weaken hJ hx hrest⟩

theorem IotaRunsJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {envSelf XSelf : Env md} {depth : Nat}
    {idxL idxR domL domR preL preR lamL lamR : List (Expr md)}
    {rhsS rhsApplied alphaS lhsS : Expr md}
    (hx : EnvExt envSelf XSelf)
    (h : IotaRunsJ J envSelf depth idxL idxR domL domR preL preR lamL lamR
      rhsS rhsApplied alphaS lhsS) :
    IotaRunsJ J XSelf depth idxL idxR domL domR preL preR lamL lamR
      rhsS rhsApplied alphaS lhsS := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨tl, htl1, htl2⟩, ⟨tr, htr1, htr2⟩⟩ := h
  exact ⟨h1.weaken hJ hx, h2.weaken hJ hx, h3.weaken hJ hx, h4.weaken hJ hx,
    hJ.defeq hx h5, ⟨tl, hJ.infer hx htl1, hJ.defeq hx htl2⟩,
    ⟨tr, hJ.infer hx htr1, hJ.defeq hx htr2⟩⟩

theorem MemberValRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env' X' : Env md} {blockNames : List (Key md)} {cv cvA : ConstantVal md}
    (hx : EnvExt env' X') (hf : X'.find? cv.name = none)
    (h : MemberValRunJ J env' blockNames cv cvA) :
    MemberValRunJ J X' blockNames cv cvA := by
  obtain ⟨type', hcv, hcvA, hms, cvm, mval, hint, hfm, hlps, hren⟩ := h
  exact ⟨type', hcv.weaken hJ hx (Option.isNone_iff_eq_none.mpr hf), hcvA, hms,
    cvm, mval, hint, hx.find hfm, hlps, hren⟩

private theorem IndMembersRunJ.ne_of_find?_some {J : Judgements md} {blockNames : List (Key md)}
    {caps : IndCaps md} {k : Key md} {c₀ : ConstantInfo md} :
    ∀ {env' : Env md} {members : List (ConstantInfo md)} {env₂ : Env md},
      IndMembersRunJ J blockNames caps env' members env₂ →
      env'.find? k = some c₀ →
      ∀ c ∈ members, c.name ≠ k
  | _, [], _, _, _, _, hc => nomatch hc
  | env', ci :: _, _, h, hfk, c, hc => by
    obtain ⟨cvA, hmv, hm⟩ := h
    obtain ⟨_, hcv, hcvA, -⟩ := hmv
    have hfr : env'.find? ci.toConstantVal.name = none := Option.isNone_iff_eq_none.mp hcv.1
    cases ci with
    | indInfo cv _ =>
      dsimp only [ConstantInfo.toConstantVal] at hfr hcvA
      have hne : cv.name ≠ k := fun e => by rw [e, hfk] at hfr; exact nomatch hfr
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hne
      · have hcvAn : cvA.name = cv.name := by rw [hcvA]
        exact IndMembersRunJ.ne_of_find?_some hm
          (by rw [Ix.Kernel.Env.find?_cons]
              dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal]
              rw [if_neg (by rw [hcvAn]; exact hne)]
              exact hfk) c hc'
    | ctorInfo cv _ _ =>
      dsimp only [ConstantInfo.toConstantVal] at hfr hcvA
      have hne : cv.name ≠ k := fun e => by rw [e, hfk] at hfr; exact nomatch hfr
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hne
      · have hcvAn : cvA.name = cv.name := by rw [hcvA]
        exact IndMembersRunJ.ne_of_find?_some hm
          (by rw [Ix.Kernel.Env.find?_cons]
              dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal]
              rw [if_neg (by rw [hcvAn]; exact hne)]
              exact hfk) c hc'
    | axiomInfo _ => exact nomatch hm
    | defnInfo _ _ _ => exact nomatch hm
    | thmInfo _ _ => exact nomatch hm
    | recInfo _ _ _ _ => exact nomatch hm
    | projInfo _ => exact nomatch hm

theorem IndMembersRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {blockNames : List (Key md)} {caps : IndCaps md} :
    ∀ {env' env₂ X' : Env md} {members : List (ConstantInfo md)},
      EnvExt env' X' →
      CtorTypesResolve env' →
      (∀ ci ∈ members, X'.find? ci.name = none) →
      (∀ ci ∈ members, (∃ cv caps', ci = .indInfo cv caps') →
        X'.find? (projTableName ci.name) = none) →
      IndMembersRunJ J blockNames caps env' members env₂ →
      ∃ addedM,
        env₂ = ⟨addedM ++ env'.consts⟩ ∧
        IndMembersRunJ J blockNames caps X' members ⟨addedM ++ X'.consts⟩ ∧
        EnvExt env₂ ⟨addedM ++ X'.consts⟩ ∧
        CtorTypesResolve env₂
  | _, _, _, [], hx, hct, _, _, h => by
    subst h
    exact ⟨[], rfl, rfl, hx, hct⟩
  | env', _, X', ci :: rest, hx, hct, hfr, hpt, h => by
    obtain ⟨cvA, hmv, hm⟩ := h
    have ⟨_, hcv, hcvA, -⟩ := hmv
    have hsh : cvA.name.isProjFnShape = false := by rw [hcvA]; exact hcv.2.2.1
    cases ci with
    | indInfo cv caps' =>
      dsimp only [ConstantInfo.toConstantVal] at hmv hcv hcvA
      have hname : cvA.name = cv.name := by rw [hcvA]
      have hXci : X'.find? cv.name = none := hfr _ List.mem_cons_self
      have hmvX : MemberValRunJ J X' blockNames cv cvA := hmv.weaken hJ hx hXci
      have hptCi : X'.find? (projTableName cvA.name) = none := by
        rw [hname]
        exact hpt _ List.mem_cons_self ⟨cv, caps', rfl⟩
      have hx1 : EnvExt ⟨.indInfo cvA caps :: env'.consts⟩ ⟨.indInfo cvA caps :: X'.consts⟩ :=
        hx.cons_same fun _ _ heq => by
          obtain ⟨rfl, -⟩ := ConstantInfo.indInfo.inj heq
          exact hptCi
      have hstep : EnvExt env' ⟨.indInfo cvA caps :: env'.consts⟩ :=
        envExt_of_memberValRunJ hmv rfl
      have hct1 : CtorTypesResolve ⟨.indInfo cvA caps :: env'.consts⟩ := by
        intro _ _ _ _ hfc
        rw [Ix.Kernel.Env.find?_cons] at hfc
        split at hfc
        · exact nomatch hfc
        · exact constsResolve_ext hstep (hct hfc)
      have hneRest : ∀ c ∈ rest, c.name ≠ cvA.name :=
        IndMembersRunJ.ne_of_find?_some hm (Ix.Kernel.Env.find?_cons_self _ env')
      have hfr1 : ∀ c ∈ rest, (⟨.indInfo cvA caps :: X'.consts⟩ : Env md).find? c.name = none := by
        intro c hc
        rw [Ix.Kernel.Env.find?_cons]
        dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal]
        rw [if_neg (Ne.symm (hneRest c hc))]
        exact hfr c (List.mem_cons_of_mem _ hc)
      have hpt1 : ∀ c ∈ rest, (∃ cv₀ caps₀, c = .indInfo cv₀ caps₀) →
          (⟨.indInfo cvA caps :: X'.consts⟩ : Env md).find? (projTableName c.name) = none := by
        intro c hc hi
        rw [Ix.Kernel.Env.find?_cons]
        dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal]
        rw [if_neg (ne_projTableName_of_shape hsh c.name)]
        exact hpt c (List.mem_cons_of_mem _ hc) hi
      obtain ⟨addedR, henv₂, hmX, hx₂, hct₂⟩ := IndMembersRunJ.weaken hJ hx1 hct1 hfr1 hpt1 hm
      refine ⟨addedR ++ [.indInfo cvA caps], ?_, ?_, ?_, hct₂⟩
      · simpa [List.append_assoc] using henv₂
      · refine ⟨cvA, hmvX, ?_⟩
        simpa [List.append_assoc] using hmX
      · simpa [List.append_assoc] using hx₂
    | ctorInfo cv nP nF =>
      dsimp only [ConstantInfo.toConstantVal] at hmv hcv hcvA
      have hXci : X'.find? cv.name = none := hfr _ List.mem_cons_self
      have hmvX : MemberValRunJ J X' blockNames cv cvA := hmv.weaken hJ hx hXci
      have hx1 : EnvExt ⟨.ctorInfo cvA nP nF :: env'.consts⟩
          ⟨.ctorInfo cvA nP nF :: X'.consts⟩ :=
        hx.cons_same_nonind fun _ _ heq => nomatch heq
      have hstep : EnvExt env' ⟨.ctorInfo cvA nP nF :: env'.consts⟩ :=
        envExt_of_memberValRunJ hmv rfl
      have hct1 : CtorTypesResolve ⟨.ctorInfo cvA nP nF :: env'.consts⟩ := by
        intro _ _ _ _ hfc
        rw [Ix.Kernel.Env.find?_cons] at hfc
        split at hfc
        · obtain ⟨rfl, -, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hfc)
          obtain ⟨-, -, -, -, -, -, -, -, hcr, -⟩ := hcv
          rw [hcvA]
          exact constsResolve_ext hstep hcr
        · exact constsResolve_ext hstep (hct hfc)
      have hneRest : ∀ c ∈ rest, c.name ≠ cvA.name :=
        IndMembersRunJ.ne_of_find?_some hm (Ix.Kernel.Env.find?_cons_self _ env')
      have hfr1 : ∀ c ∈ rest,
          (⟨.ctorInfo cvA nP nF :: X'.consts⟩ : Env md).find? c.name = none := by
        intro c hc
        rw [Ix.Kernel.Env.find?_cons]
        dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal]
        rw [if_neg (Ne.symm (hneRest c hc))]
        exact hfr c (List.mem_cons_of_mem _ hc)
      have hpt1 : ∀ c ∈ rest, (∃ cv₀ caps₀, c = .indInfo cv₀ caps₀) →
          (⟨.ctorInfo cvA nP nF :: X'.consts⟩ : Env md).find? (projTableName c.name) = none := by
        intro c hc hi
        rw [Ix.Kernel.Env.find?_cons]
        dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal]
        rw [if_neg (ne_projTableName_of_shape hsh c.name)]
        exact hpt c (List.mem_cons_of_mem _ hc) hi
      obtain ⟨addedR, henv₂, hmX, hx₂, hct₂⟩ := IndMembersRunJ.weaken hJ hx1 hct1 hfr1 hpt1 hm
      refine ⟨addedR ++ [.ctorInfo cvA nP nF], ?_, ?_, ?_, hct₂⟩
      · simpa [List.append_assoc] using henv₂
      · refine ⟨cvA, hmvX, ?_⟩
        simpa [List.append_assoc] using hmX
      · simpa [List.append_assoc] using hx₂
    | axiomInfo _ => exact nomatch hm
    | defnInfo _ _ _ => exact nomatch hm
    | thmInfo _ _ => exact nomatch hm
    | recInfo _ _ _ _ => exact nomatch hm
    | projInfo _ => exact nomatch hm

private theorem ProvisionRecsRunJ.ne_of_find?_some {J : Judgements md}
    {blockNames : List (Key md)} {k : Key md} {c₀ : ConstantInfo md} :
    ∀ {envAcc : Env md} {recs : List (ConstantInfo md)} {envSelf : Env md}
      {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      ProvisionRecsRunJ J blockNames envAcc recs envSelf checked →
      envAcc.find? k = some c₀ →
      ∀ c ∈ recs, c.name ≠ k
  | _, [], _, _, _, _, _, hc => nomatch hc
  | envAcc, ci :: _, _, _, h, hfk, c, hc => by
    obtain ⟨cvA, _, _, _, _, hci, hmv, hrec, -⟩ := h
    obtain ⟨_, hcv, hcvA, -⟩ := hmv
    have hfr : envAcc.find? ci.toConstantVal.name = none := Option.isNone_iff_eq_none.mp hcv.1
    have hcin : ci.name = ci.toConstantVal.name := by rw [hci]; rfl
    have hne : ci.name ≠ k := fun e => by rw [← hcin, e, hfk] at hfr; exact nomatch hfr
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hne
    · have hcvAn : cvA.name = ci.name := by rw [hcvA, hcin]
      exact ProvisionRecsRunJ.ne_of_find?_some hrec
        (by rw [Ix.Kernel.Env.find?_cons]
            dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal]
            rw [if_neg (by rw [hcvAn]; exact hne)]
            exact hfk) c hc'

theorem ProvisionRecsRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {blockNames : List (Key md)} :
    ∀ {envAcc envSelf XAcc : Env md} {recs : List (ConstantInfo md)}
      {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      EnvExt envAcc XAcc →
      (∀ ci ∈ recs, XAcc.find? ci.name = none) →
      ProvisionRecsRunJ J blockNames envAcc recs envSelf checked →
      ∃ addedP,
        envSelf = ⟨addedP ++ envAcc.consts⟩ ∧
        ProvisionRecsRunJ J blockNames XAcc recs ⟨addedP ++ XAcc.consts⟩ checked ∧
        EnvExt envSelf ⟨addedP ++ XAcc.consts⟩
  | _, _, _, [], _, hx, _, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, ⟨rfl, rfl⟩, hx⟩
  | envAcc, _, XAcc, ci :: rest, _, hx, hfr, h => by
    obtain ⟨cvA, mI, rP, rules, rest', hci, hmv, hrec, rfl⟩ := h
    have hcin : ci.name = ci.toConstantVal.name := by rw [hci]; rfl
    have hXci : XAcc.find? ci.toConstantVal.name = none := by
      rw [← hcin]; exact hfr ci List.mem_cons_self
    have hmvX : MemberValRunJ J XAcc blockNames ci.toConstantVal cvA := hmv.weaken hJ hx hXci
    have hx1 : EnvExt ⟨.recInfo cvA mI rP [] :: envAcc.consts⟩
        ⟨.recInfo cvA mI rP [] :: XAcc.consts⟩ :=
      hx.cons_same_nonind fun _ _ heq => nomatch heq
    have hneRest : ∀ c ∈ rest, c.name ≠ cvA.name :=
      ProvisionRecsRunJ.ne_of_find?_some hrec (Ix.Kernel.Env.find?_cons_self _ envAcc)
    have hfr1 : ∀ c ∈ rest,
        (⟨.recInfo cvA mI rP [] :: XAcc.consts⟩ : Env md).find? c.name = none := by
      intro c hc
      rw [Ix.Kernel.Env.find?_cons]
      dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal]
      rw [if_neg (Ne.symm (hneRest c hc))]
      exact hfr c (List.mem_cons_of_mem ci hc)
    obtain ⟨addedR, henvS, hrecX, hx₂⟩ := ProvisionRecsRunJ.weaken hJ hx1 hfr1 hrec
    refine ⟨addedR ++ [.recInfo cvA mI rP []], ?_, ?_, ?_⟩
    · simpa [List.append_assoc] using henvS
    · refine ⟨cvA, mI, rP, rules, rest', hci, hmvX, ?_, rfl⟩
      simpa [List.append_assoc] using hrecX
    · simpa [List.append_assoc] using hx₂

theorem IotaThmRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env' X' envSelf XSelf : Env md} {f : Key md → Key md} {cvName : Key md}
    {lps : List LevelParam} {tyA : Expr md} {mI rP j : Nat} {r : RecRule md}
    {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    (hx' : EnvExt env' X') (hxSelf : EnvExt envSelf XSelf)
    (h : IotaThmRunJ J env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA) :
    IotaThmRunJ J X' XSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA := by
  obtain ⟨cvt, fvs, tbody, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨cvt, fvs, tbody, hx'.findCV? h1, h2, h3, h4, h5, ?_⟩
  dsimp only at h6 ⊢
  obtain ⟨g1, g2, g3, g4, g5, cdoms, cres, rdoms, fvsP, cdomsP, crestP, xFvsP,
    crest2, ldoms, lrest, k1, k2, k3, k4, k5, k6, ldomsL, lrest2, k7, k8, k9⟩ := h6
  exact ⟨g1, g2, g3, g4, g5, cdoms, cres, rdoms, fvsP, cdomsP, crestP, xFvsP,
    crest2, ldoms, lrest, k1, k2, k3, k4, k5, k6, ldomsL, lrest2, k7,
    k8.weaken hJ hxSelf, k9.weaken hJ hxSelf⟩

theorem IotaThmNRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env' X' envSelf XSelf : Env md} {f : Key md → Key md} {cvName : Key md}
    {lps : List LevelParam} {tyA : Expr md} {mI rP j : Nat} {r : RecRule md}
    {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    {lvls : List Level} {pins : List (Expr md)}
    (hx' : EnvExt env' X') (hxSelf : EnvExt envSelf XSelf)
    (h : IotaThmNRunJ J env' envSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins) :
    IotaThmNRunJ J X' XSelf f cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins := by
  obtain ⟨hshape, cvt, fvs, tbody, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨nestedRuleShape_ext hx' hxSelf hshape, cvt, fvs, tbody, hx'.findCV? h1, h2, h3, h4,
    h5, ?_⟩
  dsimp only at h6 ⊢
  obtain ⟨g1, g2, g3, g4, g5, cdoms, cres, rdoms, lrest, fvsP, crest2, cdomsP,
    crestP, xFvsP, ldoms, k1, k2, k3, k4, ⟨k5a, k5b, k5c⟩, ldomsL, lrest2, k7, k8, k9⟩ := h6
  exact ⟨g1, g2, g3, g4, g5, cdoms, cres, rdoms, lrest, fvsP, crest2, cdomsP,
    crestP, xFvsP, ldoms, k1, k2, k3, k4, ⟨k5a, k5b, k5c⟩, ldomsL, lrest2, k7,
    k8.weaken hJ hxSelf, k9.weaken hJ hxSelf⟩

theorem IotaRuleRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env' X' envSelf XSelf : Env md} {f : Key md → Key md} {cvName : Key md}
    {lps : List LevelParam} {tyA : Expr md} {mI rP j : Nat} {r r' : RecRule md}
    (hx' : EnvExt env' X') (hxSelf : EnvExt envSelf XSelf)
    (hct : CtorTypesResolve env')
    (h : IotaRuleRunJ J env' envSelf f cvName lps tyA mI rP j r r') :
    IotaRuleRunJ J X' XSelf f cvName lps tyA mI rP j r r' := by
  obtain ⟨cvj, cnP, cnF, rhsA, hfc, hnf, hbv, hfv, hann, hlp, hcr, hsl, ⟨t', hinf⟩,
    fire, hbits, hbr⟩ := h
  have hbitsEq := recRuleBits_eq_of_ext hx' (recName := cvName)
    (rl := { r with rhs := rhsA, ctorParams := cnP, fire := fire, paramsBlind := false })
    hfc (hct hfc)
  refine ⟨cvj, cnP, cnF, rhsA, hx'.find hfc, hnf, hbv, hfv, hJ.annot hxSelf hann, hlp,
    constsResolve_ext hxSelf hcr, hsl, ⟨t', hJ.infer hxSelf hinf⟩,
    fire, by rw [hbits, ← hbitsEq], ?_⟩
  rcases hbr with ⟨hp, hf, ht⟩ | ⟨hp, lvls, pins, hf, ht⟩
  · exact Or.inl ⟨hp, hf, ht.weaken hJ hx' hxSelf⟩
  · exact Or.inr ⟨hp, lvls, pins, hf, ht.weaken hJ hx' hxSelf⟩

theorem IotaRulesRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env' X' envSelf XSelf : Env md} {f : Key md → Key md} {cvName : Key md}
    {lps : List LevelParam} {tyA : Expr md} {mI rP : Nat}
    (hx' : EnvExt env' X') (hxSelf : EnvExt envSelf XSelf)
    (hct : CtorTypesResolve env') :
    ∀ {j : Nat} {rules rules' : List (RecRule md)},
      IotaRulesRunJ J env' envSelf f cvName lps tyA mI rP j rules rules' →
      IotaRulesRunJ J X' XSelf f cvName lps tyA mI rP j rules rules'
  | _, [], _, h => h
  | _, _ :: _, _, h => by
    obtain ⟨r', rest', hr, hrest, hout⟩ := h
    exact ⟨r', rest', hr.weaken hJ hx' hxSelf hct,
      IotaRulesRunJ.weaken hJ hx' hxSelf hct hrest, hout⟩

theorem IndRecsFoldRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {blockNames : List (Key md)} {envBase XBase envSelf XSelf : Env md}
    (hxBase : EnvExt envBase XBase) (hxSelf : EnvExt envSelf XSelf)
    (hct : CtorTypesResolve envBase) :
    ∀ {acc out XAcc : Env md} {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      IndRecsFoldRunJ J blockNames envBase envSelf acc checked out →
      ∃ addedR,
        out = ⟨addedR ++ acc.consts⟩ ∧
        IndRecsFoldRunJ J blockNames XBase XSelf XAcc checked ⟨addedR ++ XAcc.consts⟩
  | _, _, _, [], h => by subst h; exact ⟨[], rfl, rfl⟩
  | _, _, XAcc, c :: _, h => by
    obtain ⟨rules', hrules, hrest⟩ := h
    obtain ⟨addedR, hout, hrestX⟩ := IndRecsFoldRunJ.weaken hJ hxBase hxSelf hct
      (XAcc := ⟨.recInfo c.1 c.2.1 c.2.2.1 rules' :: XAcc.consts⟩) hrest
    refine ⟨addedR ++ [.recInfo c.1 c.2.1 c.2.2.1 rules'], ?_, ?_⟩
    · simpa [List.append_assoc] using hout
    · refine ⟨rules', hrules.weaken hJ hxBase hxSelf hct, ?_⟩
      simpa [List.append_assoc] using hrestX

theorem IndRecsRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {blockNames : List (Key md)} {env₂ env₃ X₂ : Env md} {recs : List (ConstantInfo md)}
    (hx₂ : EnvExt env₂ X₂) (hct₂ : CtorTypesResolve env₂)
    (hfr : ∀ ci ∈ recs, X₂.find? ci.name = none)
    (h : IndRecsRunJ J blockNames env₂ recs env₃) :
    ∃ addedR,
      env₃ = ⟨addedR ++ env₂.consts⟩ ∧
      IndRecsRunJ J blockNames X₂ recs ⟨addedR ++ X₂.consts⟩ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, heq, envSelf, checked, hprov, hfold⟩
  · exact ⟨[], rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨addedP, rfl, hprovX, hxSelf⟩ := ProvisionRecsRunJ.weaken hJ hx₂ hfr hprov
    obtain ⟨addedR, rfl, hfoldX⟩ := IndRecsFoldRunJ.weaken hJ hx₂ hxSelf hct₂ (XAcc := X₂) hfold
    exact ⟨addedR, rfl, Or.inr ⟨hne, hx₂.find heq, ⟨addedP ++ X₂.consts⟩, checked, hprovX, hfoldX⟩⟩

/-- Modeled inductive route weakens along `EnvExt`, adding the exact same constants. -/
theorem DeclIndRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {block : List (ConstantInfo md)}
    (hx : EnvExt env X) (hct : CtorTypesResolve env)
    (hfresh : ∀ ci ∈ block, X.find? ci.name = none)
    (hpt : ∀ ci ∈ block, (∃ cv caps, ci = .indInfo cv caps) →
      X.find? (projTableName ci.name) = none)
    (h : DeclIndRunJ J env block env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ DeclIndRunJ J X block ⟨added ++ X.consts⟩ := by
  unfold DeclIndRunJ at h ⊢
  dsimp only at h ⊢
  obtain ⟨hsplit, envM, hmem, hrecs⟩ := h
  obtain ⟨addedM, henvM, hmemX, hxM, hctM⟩ := IndMembersRunJ.weaken hJ hx hct
    (fun ci hci => hfresh ci (List.mem_filter.mp hci).1)
    (fun ci hci hi => hpt ci (List.mem_filter.mp hci).1 hi)
    hmem
  subst henvM
  obtain ⟨addedR, henv₂, hrecsX⟩ := IndRecsRunJ.weaken hJ hxM hctM
    (fun ci hci => by
      rcases hrecs with ⟨hnil, -⟩ | ⟨-, -, _, _, hprov, -⟩
      · rw [hnil] at hci; exact nomatch hci
      · have hbaseNone : (⟨addedM ++ env.consts⟩ : Env md).find? ci.name = none := by
          cases hfk : (⟨addedM ++ env.consts⟩ : Env md).find? ci.name with
          | none => rfl
          | some _ =>
            exact absurd rfl (ProvisionRecsRunJ.ne_of_find?_some hprov hfk ci hci)
        exact find?_append_none_of_base hbaseNone (hfresh ci (List.mem_filter.mp hci).1))
    hrecs
  refine ⟨addedR ++ addedM, ?_, hsplit, ⟨addedM ++ X.consts⟩, hmemX, ?_⟩
  · simpa [List.append_assoc] using henv₂
  · rw [List.append_assoc]
    exact hrecsX

/-! ## Native inductive weakening (`DeclNativeRunJ`, `DeclNativeNoRecRunJ`, `DeclRecTwinRunJ`) -/

theorem FormerStoredJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {nIdx : Nat} {cvTa₀ cvTa cvS : ConstantVal md}
    (hx : EnvExt env X) (h : FormerStoredJ J env nIdx cvTa₀ cvTa cvS) :
    FormerStoredJ J X nIdx cvTa₀ cvTa cvS := by
  rcases h with rfl | ⟨rfl, hdeq, hne⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, hJ.defeq hx hdeq, hne⟩

theorem SumIndRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env envI X : Env md} {p p' : InductiveShape md}
    {capsOf : InductiveShape md → IndCaps md} {cvTa : ConstantVal md}
    (hx : EnvExt env X) (hf : X.find? p.cvT.name = none)
    (h : SumIndRunJ J env p capsOf envI cvTa p') :
    ∃ cvS,
      cvS.name = p.cvT.name ∧
      envI = ⟨.indInfo cvS (capsOf p') :: env.consts⟩ ∧
      SumIndRunJ J X p capsOf ⟨.indInfo cvS (capsOf p') :: X.consts⟩ cvTa p' := by
  have hTn : cvTa.name = p.cvT.name := h.former.1
  obtain ⟨cvTa₀, s, bs, cvS, h₀, hbr, hstrip, hSt, hp', henv⟩ := h
  have hSname : cvS.name = p.cvT.name := by
    rcases hSt with rfl | ⟨rfl, -, -⟩
    · exact hTn
    · exact h₀.name_eq
  refine ⟨cvS, hSname, henv, cvTa₀, s, bs, cvS, h₀.weaken hJ hx hf, ?_, hstrip,
    hSt.weaken hJ hx, hp', rfl⟩
  rcases hbr with rfl | ⟨ty, h₁⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨ty, h₁.weaken hJ hx hf⟩

theorem FieldSortsJ.weakenJ {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {isProp large : Bool} {s : Level} {nP : Nat}
    {fvs idxArgs : List (Expr md)} {n : Nat} {sorts : List Level}
    (hx : EnvExt env X) (h : FieldSortsJ J env isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ J X isProp large s nP fvs idxArgs n sorts :=
  FieldSortsJ.weaken (fun hx' => hJ.infer hx') (fun hx' => hJ.sort hx') hx h

theorem StructDomsJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {off : Nat} {fvs doms : List (Expr md)} {n : Nat}
    (hx : EnvExt env X) (h : StructDomsJ J env off fvs doms n) :
    StructDomsJ J X off fvs doms n := by
  intro i hi
  obtain ⟨a, b, ha, hb, hdeq⟩ := h i hi
  exact ⟨a, b, ha, hb, hJ.defeq hx hdeq⟩

theorem SharedStructDomsJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {fvs tfvs : List (Expr md)} {n : Nat}
    (hx : EnvExt env X) (h : SharedStructDomsJ J env fvs tfvs n) :
    SharedStructDomsJ J X fvs tfvs n := by
  intro i hi
  obtain ⟨a, b, a', ha, hb, her, hdeq, hlv⟩ := h i hi
  exact ⟨a, b, a', ha, hb, her, hJ.defeq hx hdeq, hlv⟩

theorem SumCtorRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env₀ X₀ env X : Env md} {T : Key md} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool} {cvC : ConstantVal md} {nF : Nat}
    {cvTa cvCa : ConstantVal md} {sorts : List Level}
    (hx₀ : EnvExt env₀ X₀) (hx : EnvExt env X) (hf : X.find? cvC.name = none)
    (h : SumCtorRunJ J env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    SumCtorRunJ J X₀ X T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  obtain ⟨⟨cvCa₀, h₀, hbr⟩, hstrip, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    ho1, ho2, hdoms, ho3, hidx, hfx, hfe, hfs⟩ := h
  refine ⟨⟨cvCa₀, h₀.weaken hJ hx hf, ?_⟩, hstrip, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    ho1, ho2, ?_, ho3, hidx,
    fun x hx' => constsResolve_ext hx₀ (hfx x hx'),
    fun e he' => constsResolve_ext hx₀ (hfe e he'),
    hfs.weakenJ hJ hx⟩
  · rcases hbr with rfl | ⟨ty', h₁⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ty', h₁.weaken hJ hx hf⟩
  · rcases hdoms with hd | hd
    · exact Or.inl (hd.weaken hJ hx)
    · exact Or.inr (hd.weaken hJ hx)

theorem SumCtorsRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env₀ X₀ env X : Env md} {T : Key md} {lps : List LevelParam} {nP nIdx : Nat}
    {resSort : Level} {isProp large : Bool} {cvTa : ConstantVal md}
    {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)}
    (hx₀ : EnvExt env₀ X₀) (hx : EnvExt env X)
    (hfr : ∀ c ∈ cs, X.find? c.1.name = none)
    (h : SumCtorsRunJ J env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    SumCtorsRunJ J X₀ X T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss := by
  obtain ⟨hlen1, hlen2, hall⟩ := h
  refine ⟨hlen1, hlen2, fun j c cA hc hcA => ?_⟩
  obtain ⟨h2, sorts, hs, hrun⟩ := hall j c cA hc hcA
  exact ⟨h2, sorts, hs, hrun.weaken hJ hx₀ hx (hfr c (List.mem_of_getElem? hc))⟩

theorem FormerReadJ.weaken {env₁ X₁ : Env md} {p : NativeParts md} {cvTa : ConstantVal md}
    {ctorsA : List (ConstantVal md × Nat)} (hx₁ : EnvExt env₁ X₁)
    (h : FormerReadJ env₁ p cvTa ctorsA) : FormerReadJ X₁ p cvTa ctorsA := by
  rcases h with ⟨caps, hf⟩ | hzero
  · exact Or.inl ⟨caps, hx₁.find hf⟩
  · exact Or.inr hzero

theorem NativeRecRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {p : NativeParts md} {cvTa cvRa : ConstantVal md}
    {ctorsA : List (ConstantVal md × Nat)} {rhss : List (Expr md)}
    (hx : EnvExt env X) (hf : X.find? p.cvR.name = none)
    (h : NativeRecRunJ J env p cvTa ctorsA cvRa rhss) :
    NativeRecRunJ J X p cvTa ctorsA cvRa rhss := by
  obtain ⟨hlps, hpin, cvRi, recTy, hcv, hty, hrlp, hres, hbv, hfv, hdeq, hrules, hstR⟩ := h
  have hxR : EnvExt ⟨.recInfo ⟨p.cvR.name, p.cvR.levelParams, recTy⟩ p.majorIdx p.rulePrefix []
      :: env.consts⟩
      ⟨.recInfo ⟨p.cvR.name, p.cvR.levelParams, recTy⟩ p.majorIdx p.rulePrefix []
        :: X.consts⟩ :=
    hx.cons_same_nonind fun _ _ heq => nomatch heq
  exact ⟨hlps, hpin, cvRi, recTy, hcv.weaken hJ hx hf, hty, hrlp, constsResolve_ext hx hres,
    hbv, hfv, hJ.defeq hx hdeq, checkNativeRules_ext hxR hrules, hstR⟩

theorem RecStoredJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {p : NativeParts md} {cvRg : ConstantVal md} {rhsG : List (Expr md)}
    {cvRa : ConstantVal md} {rhss : List (Expr md)}
    (hx : EnvExt env X) (hf : X.find? p.cvR.name = none)
    (h : RecStoredJ J env p cvRg rhsG cvRa rhss) :
    RecStoredJ J X p cvRg rhsG cvRa rhss := by
  rcases h with ⟨rfl, rfl⟩ | ⟨cvRi, hcv, hcvRa, hWt, hWr, hlfR, hann, hlfT, hlp, hmaj⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have hxR : EnvExt ⟨.recInfo cvRa p.majorIdx p.rulePrefix [] :: env.consts⟩
        ⟨.recInfo cvRa p.majorIdx p.rulePrefix [] :: X.consts⟩ :=
      hx.cons_same_nonind fun _ _ heq => nomatch heq
    exact Or.inr ⟨cvRi, hcv.weaken hJ hx hf, hcvRa, hWt.ext hx,
      Forall₂.imp (fun _ _ hw => hw.ext hx) hWr, hlfR,
      Forall₂.imp (fun _ _ ha => hJ.annot hxR ha) hann, hlfT, hlp, hmaj⟩

theorem NativeRecJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X : Env md} {p : NativeParts md} {cvTa cvRa : ConstantVal md}
    {ctorsA : List (ConstantVal md × Nat)} {rhss : List (Expr md)}
    (hx : EnvExt env X) (hf : X.find? p.cvR.name = none)
    (h : NativeRecJ J env p cvTa ctorsA cvRa rhss) :
    NativeRecJ J X p cvTa ctorsA cvRa rhss := by
  obtain ⟨cvRg, rhsG, hR, hst⟩ := h
  exact ⟨cvRg, rhsG, hR.weaken hJ hx hf, hst.weaken hJ hx hf⟩

private theorem sumCtorsRunJ_names {J : Judgements md} {env₀ env : Env md} {T : Key md}
    {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} {cs ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)}
    (h : SumCtorsRunJ J env₀ env T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    ctorsA.map (·.1.name) = cs.map (·.1.name) := by
  obtain ⟨hlen, -, hall⟩ := h
  apply List.ext_getElem
  · simp [hlen]
  · intro j _ h2
    simp only [List.getElem_map]
    have hj : j < cs.length := by simpa using h2
    obtain ⟨-, _, -, hrun⟩ := hall j cs[j] ctorsA[j]
      (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem (by omega))
    exact hrun.names.1

/-- Native inductive route weakens along `EnvExt`, adding the exact same constants. -/
theorem DeclNativeRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {p₀ : NativeParts md}
    (hx : EnvExt env X)
    (hfT : X.find? p₀.cvT.name = none)
    (hfC : ∀ c ∈ p₀.ctors, X.find? c.1.name = none)
    (hfR : X.find? p₀.cvR.name = none)
    (hfTbl : X.find? (projTableName p₀.cvT.name) = none)
    (hfProj : p₀.nIdx = 0 → ∀ c, p₀.ctors = [c] → ∀ j < c.2,
      X.find? (projFnName p₀.cvT.name j) = none)
    (h : DeclNativeRunJ J env p₀ env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ DeclNativeRunJ J X p₀ ⟨added ++ X.consts⟩ := by
  obtain ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    hInd, rfl, hCtors, hcls, hcaps, helim, hop, hfs, hfields, hRec, hTbl, hread⟩ := h
  obtain ⟨cvS, hSname, henv₁, hIndX⟩ := hInd.weaken hJ hx hfT
  have hp₁s : ∃ s, p₁ = p₀.toInductiveShape.withSort s := by
    obtain ⟨_, s, -, -, -, hp', -⟩ := hInd.shape
    exact ⟨s, hp'⟩
  obtain ⟨s, rfl⟩ := hp₁s
  let p' : NativeParts md := (p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds
  have hpT : p'.cvT = p₀.cvT := rfl
  have hpC : p'.ctors = p₀.ctors := rfl
  have hpR : p'.cvR = p₀.cvR := rfl
  have hpI : p'.nIdx = p₀.nIdx := rfl
  let indCI : ConstantInfo md := .indInfo cvS (nativeCapsAt (p₀.toInductiveShape.withSort s) isRec)
  let X₁ : Env md := ⟨indCI :: X.consts⟩
  have hx₁ : EnvExt env₁ X₁ := by
    rw [henv₁]
    exact hx.cons_same fun _ _ heq => by
      obtain ⟨rfl, -⟩ := ConstantInfo.indInfo.inj heq
      rw [hSname]; exact hfTbl
  have hfC₁ : ∀ c ∈ p'.ctors, X₁.find? c.1.name = none := by
    intro c hc
    obtain ⟨hlen, -, hall⟩ := hCtors
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hj' : j < ctorsA.length :=
      Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hj).1 hlen.symm
    obtain ⟨-, _, -, hrun⟩ := hall j c ctorsA[j] hj (List.getElem?_eq_getElem hj')
    have hbase : (⟨[indCI] ++ env.consts⟩ : Env md).find? c.1.name = none := by
      change (⟨indCI :: env.consts⟩ : Env md).find? c.1.name = none
      rw [← henv₁]
      exact hrun.names.2.2.1
    exact find?_append_none_of_base hbase (hfC c (by rw [← hpC]; exact hc))
  have hCtorsX : SumCtorsRunJ J X₁ X₁ p'.cvT.name p'.cvT.levelParams p'.nP p'.nIdx p'.resSort
      p'.isProp p'.large cvTa p'.ctors ctorsA sortss :=
    hCtors.weaken hJ hx₁ hx₁ hfC₁
  let envC : Env md := consSumCtors p'.nP ctorsA env₁
  let XC : Env md := consSumCtors p'.nP ctorsA X₁
  have hxC : EnvExt envC XC := hx₁.consSumCtors_same
  have henvC_app : envC = ⟨(sumCtorInfos p'.nP ctorsA ++ [indCI]) ++ env.consts⟩ := by
    change consSumCtors p'.nP ctorsA env₁ = _
    rw [consSumCtors_eq_append, henv₁, List.append_assoc]; rfl
  have hXC_app : XC = ⟨(sumCtorInfos p'.nP ctorsA ++ [indCI]) ++ X.consts⟩ := by
    change consSumCtors p'.nP ctorsA X₁ = _
    rw [consSumCtors_eq_append, List.append_assoc]; rfl
  have hfRC : XC.find? p'.cvR.name = none := by
    have hbase : envC.find? p'.cvR.name = none := hRec.recursor.2.2.1
    rw [henvC_app] at hbase
    rw [hXC_app]
    exact find?_append_none_of_base hbase (by rw [hpR]; exact hfR)
  have hRecX : NativeRecJ J XC p' cvTa ctorsA cvRa rhss := hRec.weaken hJ hxC hfRC
  have hnamesA : ctorsA.map (·.1.name) = p'.ctors.map (·.1.name) := sumCtorsRunJ_names hCtors
  have hndA : (ctorsA.map (·.1.name)).Nodup := by rw [hnamesA, hpC]; exact hnd
  have hTnot : p'.cvT.name ∉ ctorsA.map (·.1.name) := by
    intro hmem
    obtain ⟨cA, hcA, hcn⟩ := List.mem_map.mp hmem
    obtain ⟨hlen, -, hall⟩ := hCtors
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
    have hj' : j < p'.ctors.length :=
      Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hj).1 hlen
    obtain ⟨-, _, -, hrun⟩ := hall j p'.ctors[j] cA (List.getElem?_eq_getElem hj') hj
    have hfn : env₁.find? cA.1.name = none := by rw [hrun.names.1]; exact hrun.names.2.2.1
    rw [hcn, henv₁] at hfn
    have hself := Ix.Kernel.Env.find?_cons_self indCI env
    have hindN : indCI.name = p'.cvT.name := by rw [hpT]; exact hSname
    rw [hindN] at hself
    exact nomatch hfn.symm.trans hself
  have hsumEq : sumRules XC.find? cvRa.name p'.nP p'.majorIdx p'.rulePrefix cvRa.type ctorsA rhss =
      sumRules envC.find? cvRa.name p'.nP p'.majorIdx p'.rulePrefix cvRa.type ctorsA rhss := by
    refine sumRules_eq_of_ext hxC fun cA hcA => ?_
    refine ⟨consSumCtors_find?_ctorOf hndA cA hcA, p'.cvT.name, p'.cvT.levelParams.map .param,
      ?_, ?_⟩
    · obtain ⟨hlen, -, hall⟩ := hCtors
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
      have hj' : j < p'.ctors.length :=
        Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hj).1 hlen
      obtain ⟨-, _, -, hrun⟩ := hall j p'.ctors[j] cA (List.getElem?_eq_getElem hj') hj
      obtain ⟨-, ⟨_, _, hstrip, -⟩, -⟩ := hrun
      rw [piResult_of_stripPis hstrip, piResult_mkAppN _ _ rfl, Ix.Kernel.Expr.getAppFn_mkAppN]
      rfl
    · have hfindT : envC.find? p'.cvT.name = some indCI := by
        change (consSumCtors p'.nP ctorsA env₁).find? p'.cvT.name = some indCI
        rw [consSumCtors_find?_of_not_mem hTnot, henv₁]
        have hindN : indCI.name = p'.cvT.name := by rw [hpT]; exact hSname
        rw [← hindN]
        exact Ix.Kernel.Env.find?_cons_self indCI env
      simp [hfindT]
  let recCI : ConstantInfo md := .recInfo cvRa p'.majorIdx p'.rulePrefix
    (sumRules envC.find? cvRa.name p'.nP p'.majorIdx p'.rulePrefix cvRa.type ctorsA rhss)
  let addedPre : List (ConstantInfo md) := recCI :: (sumCtorInfos p'.nP ctorsA ++ [indCI])
  let envRec : Env md := ⟨recCI :: envC.consts⟩
  let XRec : Env md := ⟨recCI :: XC.consts⟩
  have henvRec_app : envRec = ⟨addedPre ++ env.consts⟩ := by
    change (⟨recCI :: envC.consts⟩ : Env md) = _
    rw [henvC_app]; rfl
  have hXRec_app : XRec = ⟨addedPre ++ X.consts⟩ := by
    change (⟨recCI :: XC.consts⟩ : Env md) = _
    rw [hXC_app]; rfl
  have hxRec : EnvExt envRec XRec := hxC.cons_same_nonind fun _ _ heq => nomatch heq
  by_cases hst : ctorsA.length = 1 ∧ p'.nIdx = 0
  · obtain ⟨hlenA, hI0⟩ := hst
    obtain ⟨cA, rfl⟩ := eq_singleton_of_length_eq_one hlenA
    obtain ⟨sorts, rfl⟩ := eq_singleton_of_length_eq_one
      (hCtors.2.1.trans hCtors.1.symm)
    rw [checkNativeTable_one hI0] at hTbl
    change checkStructProjTable (m := Ix.Kernel.CheckM md) p'.cvT.name cA.1.name
      p'.cvT.levelParams p'.nP cA.2 p'.resSort
      (Ix.Kernel.structProjGuards cA.1.type p'.nP cA.2 sorts) 1 cA.1 envRec = .ok env₂ at hTbl
    obtain ⟨-, -, -, hfnBase, htnBase, -⟩ := Ix.Kernel.checkStructProjTable_inv hTbl
    have hctors1 : ∃ c, p₀.ctors = [c] ∧ cA.2 = c.2 := by
      obtain ⟨c, hc⟩ := eq_singleton_of_length_eq_one
        (by have := hCtors.1; rw [hpC] at this; exact this.symm : p₀.ctors.length = 1)
      have h0 : p'.ctors[0]? = some c := by rw [hpC, hc]; rfl
      exact ⟨c, hc, (hCtors.2.2 0 c cA h0 rfl).1⟩
    obtain ⟨c, hcEq, hc2Eq⟩ := hctors1
    have hfnX : (List.range cA.2).all (fun j => (XRec.find? (projFnName p'.cvT.name j)).isNone)
        = true := by
      rw [List.all_eq_true] at hfnBase ⊢
      intro j hj
      have hjlt : j < cA.2 := List.mem_range.mp hj
      have hb : envRec.find? (projFnName p'.cvT.name j) = none :=
        Option.isNone_iff_eq_none.mp (hfnBase j hj)
      rw [henvRec_app] at hb
      rw [hXRec_app]
      refine Option.isNone_iff_eq_none.mpr (find?_append_none_of_base hb ?_)
      rw [hpT]
      exact hfProj (by rw [← hpI]; exact hI0) c hcEq j (by rw [← hc2Eq]; exact hjlt)
    have htnX : XRec.find? (projTableName p'.cvT.name) = none := by
      rw [henvRec_app] at htnBase
      rw [hXRec_app]
      exact find?_append_none_of_base htnBase (by rw [hpT]; exact hfTbl)
    obtain ⟨tbl, henv₂, hTblX⟩ := checkStructProjTable_ext hxRec hfnX htnX hTbl
    refine ⟨.projInfo tbl :: addedPre, ?_, hnd, isRec, X₁, cvTa,
      p₀.toInductiveShape.withSort s, p', [cA], [sorts], kinds, cvRa, rhss, tfvs, trest, isorts,
      hIndX, rfl, hCtorsX, hcls, hcaps, helim, hop, hfs.weakenJ hJ hx₁,
      nativeFieldsOk_ext hx hfields, hRecX, ?_, hread.weaken hx₁⟩
    · rw [henv₂, henvRec_app]; rfl
    · rw [checkNativeTable_one hI0]
      change checkStructProjTable _ _ _ _ _ _ _ _ _
        ⟨.recInfo cvRa p'.majorIdx p'.rulePrefix
          (sumRules XC.find? cvRa.name p'.nP p'.majorIdx p'.rulePrefix cvRa.type [cA] rhss)
          :: XC.consts⟩ = _
      rw [hsumEq]
      exact hTblX.trans (by rw [hXRec_app]; rfl)
  · change checkNativeTable (m := Ix.Kernel.CheckM md) p' ctorsA sortss envRec = .ok env₂ at hTbl
    rw [checkNativeTable_pure (p := p') (ctorsA := ctorsA) (sortss := sortss) hst envRec] at hTbl
    obtain rfl := Except.ok.inj hTbl
    refine ⟨addedPre, henvRec_app, hnd, isRec, X₁, cvTa,
      p₀.toInductiveShape.withSort s, p', ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
      hIndX, rfl, hCtorsX, hcls, hcaps, helim, hop, hfs.weakenJ hJ hx₁,
      nativeFieldsOk_ext hx hfields, hRecX, ?_, hread.weaken hx₁⟩
    change checkNativeTable _ _ _
      ⟨.recInfo cvRa p'.majorIdx p'.rulePrefix
        (sumRules XC.find? cvRa.name p'.nP p'.majorIdx p'.rulePrefix cvRa.type ctorsA rhss)
        :: XC.consts⟩ = _
    rw [hsumEq]
    exact (checkNativeTable_pure (p := p') (ctorsA := ctorsA) (sortss := sortss) hst XRec).trans
      (by rw [hXRec_app])

/-- Native inductive route without a recursor record weakens along `EnvExt`, adding the
exact same constants. -/
theorem DeclNativeNoRecRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {p₀ : NativeParts md}
    (hx : EnvExt env X)
    (hfT : X.find? p₀.cvT.name = none)
    (hfC : ∀ c ∈ p₀.ctors, X.find? c.1.name = none)
    (hfTbl : X.find? (projTableName p₀.cvT.name) = none)
    (hfProj : p₀.nIdx = 0 → ∀ c, p₀.ctors = [c] → ∀ j < c.2,
      X.find? (projFnName p₀.cvT.name j) = none)
    (h : DeclNativeNoRecRunJ J env p₀ env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclNativeNoRecRunJ J X p₀ ⟨added ++ X.consts⟩ := by
  obtain ⟨hnd, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hInd, rfl, hCtors, hcls, hcaps, hop, hfs, hfields, hTbl, hread⟩ := h
  obtain ⟨cvS, hSname, henv₁, hIndX⟩ := hInd.weaken hJ hx hfT
  have hp₁s : ∃ s, p₁ = p₀.toInductiveShape.withSort s := by
    obtain ⟨_, s, -, -, -, hp', -⟩ := hInd.shape
    exact ⟨s, hp'⟩
  obtain ⟨s, rfl⟩ := hp₁s
  let p' : NativeParts md := (p₀.complete (p₀.toInductiveShape.withSort s)).withKinds kinds
  have hpT : p'.cvT = p₀.cvT := rfl
  have hpC : p'.ctors = p₀.ctors := rfl
  have hpI : p'.nIdx = p₀.nIdx := rfl
  let indCI : ConstantInfo md := .indInfo cvS (nativeCapsAt (p₀.toInductiveShape.withSort s) isRec)
  let X₁ : Env md := ⟨indCI :: X.consts⟩
  have hx₁ : EnvExt env₁ X₁ := by
    rw [henv₁]
    exact hx.cons_same fun _ _ heq => by
      obtain ⟨rfl, -⟩ := ConstantInfo.indInfo.inj heq
      rw [hSname]; exact hfTbl
  have hfC₁ : ∀ c ∈ p'.ctors, X₁.find? c.1.name = none := by
    intro c hc
    obtain ⟨hlen, -, hall⟩ := hCtors
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
    have hj' : j < ctorsA.length :=
      Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hj).1 hlen.symm
    obtain ⟨-, _, -, hrun⟩ := hall j c ctorsA[j] hj (List.getElem?_eq_getElem hj')
    have hbase : (⟨[indCI] ++ env.consts⟩ : Env md).find? c.1.name = none := by
      change (⟨indCI :: env.consts⟩ : Env md).find? c.1.name = none
      rw [← henv₁]
      exact hrun.names.2.2.1
    exact find?_append_none_of_base hbase (hfC c (by rw [← hpC]; exact hc))
  have hCtorsX : SumCtorsRunJ J X₁ X₁ p'.cvT.name p'.cvT.levelParams p'.nP p'.nIdx p'.resSort
      p'.isProp p'.large cvTa p'.ctors ctorsA sortss :=
    hCtors.weaken hJ hx₁ hx₁ hfC₁
  let envC : Env md := consSumCtors p'.nP ctorsA env₁
  let XC : Env md := consSumCtors p'.nP ctorsA X₁
  have hxC : EnvExt envC XC := hx₁.consSumCtors_same
  let addedPre : List (ConstantInfo md) := sumCtorInfos p'.nP ctorsA ++ [indCI]
  have henvC_app : envC = ⟨addedPre ++ env.consts⟩ := by
    change consSumCtors p'.nP ctorsA env₁ = _
    rw [consSumCtors_eq_append, henv₁, List.append_assoc]; rfl
  have hXC_app : XC = ⟨addedPre ++ X.consts⟩ := by
    change consSumCtors p'.nP ctorsA X₁ = _
    rw [consSumCtors_eq_append, List.append_assoc]; rfl
  by_cases hst : ctorsA.length = 1 ∧ p'.nIdx = 0
  · obtain ⟨hlenA, hI0⟩ := hst
    obtain ⟨cA, rfl⟩ := eq_singleton_of_length_eq_one hlenA
    obtain ⟨sorts, rfl⟩ := eq_singleton_of_length_eq_one
      (hCtors.2.1.trans hCtors.1.symm)
    rw [checkNativeTable_one hI0] at hTbl
    change checkStructProjTable (m := Ix.Kernel.CheckM md) p'.cvT.name cA.1.name
      p'.cvT.levelParams p'.nP cA.2 p'.resSort
      (Ix.Kernel.structProjGuards cA.1.type p'.nP cA.2 sorts) 1 cA.1 envC = .ok env₂ at hTbl
    obtain ⟨-, -, -, hfnBase, htnBase, -⟩ := Ix.Kernel.checkStructProjTable_inv hTbl
    have hctors1 : ∃ c, p₀.ctors = [c] ∧ cA.2 = c.2 := by
      obtain ⟨c, hc⟩ := eq_singleton_of_length_eq_one
        (by have := hCtors.1; rw [hpC] at this; exact this.symm : p₀.ctors.length = 1)
      have h0 : p'.ctors[0]? = some c := by rw [hpC, hc]; rfl
      exact ⟨c, hc, (hCtors.2.2 0 c cA h0 rfl).1⟩
    obtain ⟨c, hcEq, hc2Eq⟩ := hctors1
    have hfnX : (List.range cA.2).all (fun j => (XC.find? (projFnName p'.cvT.name j)).isNone)
        = true := by
      rw [List.all_eq_true] at hfnBase ⊢
      intro j hj
      have hjlt : j < cA.2 := List.mem_range.mp hj
      have hb : envC.find? (projFnName p'.cvT.name j) = none :=
        Option.isNone_iff_eq_none.mp (hfnBase j hj)
      rw [henvC_app] at hb
      rw [hXC_app]
      refine Option.isNone_iff_eq_none.mpr (find?_append_none_of_base hb ?_)
      rw [hpT]
      exact hfProj (by rw [← hpI]; exact hI0) c hcEq j (by rw [← hc2Eq]; exact hjlt)
    have htnX : XC.find? (projTableName p'.cvT.name) = none := by
      rw [henvC_app] at htnBase
      rw [hXC_app]
      exact find?_append_none_of_base htnBase (by rw [hpT]; exact hfTbl)
    obtain ⟨tbl, henv₂, hTblX⟩ := checkStructProjTable_ext hxC hfnX htnX hTbl
    refine ⟨.projInfo tbl :: addedPre, ?_, hnd, isRec, X₁, cvTa,
      p₀.toInductiveShape.withSort s, p', [cA], [sorts], kinds, tfvs, trest, isorts,
      hIndX, rfl, hCtorsX, hcls, hcaps, hop, hfs.weakenJ hJ hx₁,
      nativeFieldsOk_ext hx hfields, ?_, hread.weaken hx₁⟩
    · rw [henv₂, henvC_app]; rfl
    · rw [checkNativeTable_one hI0]
      exact hTblX.trans (by rw [hXC_app]; rfl)
  · change checkNativeTable (m := Ix.Kernel.CheckM md) p' ctorsA sortss envC = .ok env₂ at hTbl
    rw [checkNativeTable_pure (p := p') (ctorsA := ctorsA) (sortss := sortss) hst envC] at hTbl
    obtain rfl := Except.ok.inj hTbl
    refine ⟨addedPre, henvC_app, hnd, isRec, X₁, cvTa,
      p₀.toInductiveShape.withSort s, p', ctorsA, sortss, kinds, tfvs, trest, isorts,
      hIndX, rfl, hCtorsX, hcls, hcaps, hop, hfs.weakenJ hJ hx₁,
      nativeFieldsOk_ext hx hfields, ?_, hread.weaken hx₁⟩
    exact (checkNativeTable_pure (p := p') (ctorsA := ctorsA) (sortss := sortss) hst XC).trans
      (by rw [hXC_app])

/-! ## Twin recursor weakening (`DeclRecTwinRunJ`) -/

/-- Compatibility conditions between `env` and an extension `X` needed to weaken the twin
recursor route: stored constructor types resolve in `env`, every stored recursor's rule
constructors are already stored in `env`, and `X` does not retroactively attach a `.model`
companion to a non-modeled recursor already stored in `env`. -/
structure TwinEnvCompat (env X : Env md) : Prop where
  ctorTypesResolve : CtorTypesResolve env
  recCtorsResolve : ∀ {k : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)},
    env.find? k = some (.recInfo cv mI rP rules) → ∀ r ∈ rules, (env.find? r.ctor).isSome = true
  noLateModel : ∀ {k : Key md} {cv : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)},
    env.find? k = some (.recInfo cv mI rP rules) →
    (∀ cvm mval hint, env.find? (auxKey k .model) ≠ some (.defnInfo cvm mval hint)) →
    ∀ cvm mval hint, X.find? (auxKey k .model) ≠ some (.defnInfo cvm mval hint)

theorem TwinRuleJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env X envSelf XSelf : Env md} {f : Key md → Key md} {recName : Key md}
    {lps : List LevelParam} {cvW' : ConstantVal md} {mI rP : Nat} {rW rW' rC : RecRule md}
    (hx : EnvExt env X) (hxSelf : EnvExt envSelf XSelf)
    (hct : CtorTypesResolve env)
    (hrc : (env.find? rC.ctor).isSome = true)
    (h : TwinRuleJ J env envSelf f recName lps cvW' mI rP rW rW' rC) :
    TwinRuleJ J X XSelf f recName lps cvW' mI rP rW rW' rC := by
  obtain ⟨hc1, hnf1, hbv, hfv, hann, hlp, hcr, hlf, hc2, hnf2, hcp, hfire, hk, hpb,
    heta, hplain, hnest, rhsG, hWgC, hWgW, hbr⟩ := h
  obtain ⟨ciC, hciC⟩ := Option.isSome_iff_exists.mp hrc
  have hetaEq : recRuleEtaOf X.find? recName rC.ctor = recRuleEtaOf env.find? recName rC.ctor := by
    cases ciC with
    | ctorInfo _ _ _ =>
      exact recRuleEtaOf_eq_of_ext hx hciC (hct hciC)
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      unfold recRuleEtaOf
      rw [hciC, hx.find hciC]
  refine ⟨hc1, hnf1, hbv, hfv, hJ.annot hxSelf hann, hlp, constsResolve_ext hxSelf hcr, hlf,
    hc2, hnf2, hcp, hfire, hk, hpb, by rw [heta, ← hetaEq], ?_, hnest,
    rhsG, hWgC.ext hx, hWgW.ext hx, ?_⟩
  · intro hp cvj cnP cnF hXfc
    rw [hc2] at hXfc
    have hXci := hx.find hciC
    rw [hXci] at hXfc
    obtain rfl := Option.some.inj hXfc
    exact hplain hp cvj cnP cnF (by rw [hc2]; exact hciC)
  · rcases hbr with rfl | ⟨h1, h2, h3, h4, rty, hinf⟩ | hm
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, h2, constsResolve_ext hx h3, h4, rty, hJ.infer hx hinf⟩)
    · exact Or.inr (Or.inr (hm.ext hx))

/-- Twin recursor route weakens along `EnvExt`, adding the exact same constants. -/
theorem DeclRecTwinRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {block : List (ConstantInfo md)}
    (hx : EnvExt env X) (hcompat : TwinEnvCompat env X)
    (hfreshRec : ∀ ci ∈ block, X.find? ci.name = none)
    (hfreshModel : ∀ ci ∈ block, X.find? (auxKey ci.name .model) = none)
    (h : DeclRecTwinRunJ J env block env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      DeclRecTwinRunJ J X block ⟨added ++ X.consts⟩ := by
  obtain ⟨ws, f, hne, hblk, henv₂, hnd, _, hf, hall⟩ := h
  have hmodNonInd : ∀ c ∈ twinModels ws, ∀ cv caps, c ≠ .indInfo cv caps := by
    intro c hc _ _ heq
    obtain ⟨_, -, hw⟩ := List.mem_filterMap.mp hc
    unfold TwinRecPart.modelInfo? at hw
    obtain ⟨⟨_, _, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hw
    exact nomatch heq
  have hprovNonInd : ∀ c ∈ twinProv ws, ∀ cv caps, c ≠ .indInfo cv caps := by
    intro c hc _ _ heq
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc
    exact nomatch heq
  have hxM : EnvExt ⟨twinModels ws ++ env.consts⟩ ⟨twinModels ws ++ X.consts⟩ :=
    hx.append_same_nonind hmodNonInd
  have hxSelf : EnvExt ⟨twinProv ws ++ (twinModels ws ++ env.consts)⟩
      ⟨twinProv ws ++ (twinModels ws ++ X.consts)⟩ :=
    hxM.append_same_nonind hprovNonInd
  have hwInBlock : ∀ w ∈ ws, ConstantInfo.recInfo w.cvW w.mI w.rP w.rulesW ∈ block := by
    intro w hw
    rw [hblk]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  have hfrX : ∀ ci ∈ twinRecs ws ++ twinModels ws, X.find? ci.name = none := by
    intro ci hci
    rcases List.mem_append.mp hci with hrec | hmod
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hrec
      have hcv := (hall w hw).1
      show X.find? w.cvW'.name = none
      rw [hcv.name_eq]
      exact hfreshRec _ (hwInBlock w hw)
    · obtain ⟨w, hw, hwM⟩ := List.mem_filterMap.mp hmod
      unfold TwinRecPart.modelInfo? at hwM
      obtain ⟨⟨_, _, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hwM
      exact hfreshModel _ (hwInBlock w hw)
  refine ⟨twinRecs ws ++ twinModels ws, by simpa [List.append_assoc] using henv₂,
    ws, f, hne, hblk, by simp [List.append_assoc], hnd, hfrX, hf, fun w hw => ?_⟩
  obtain ⟨hcv, hlf, hfkC, hlps, hmodSpec, ⟨tyG, hW1, hW2, htyBr⟩, hlenW, hrules⟩ := hall w hw
  have hfreshW : X.find? w.cvW.name = none := hfreshRec _ (hwInBlock w hw)
  refine ⟨hcv.weaken hJ hx hfreshW, hlf, hx.find hfkC, hlps, ?_,
    ⟨tyG, hW1.ext hx, hW2.ext hx, ?_⟩, hlenW, ?_⟩
  · cases hm : w.model? with
    | some m =>
      rcases m with ⟨_, _, _⟩
      rw [hm] at hmodSpec
      dsimp only at hmodSpec ⊢
      exact hx.find hmodSpec
    | none =>
      rw [hm] at hmodSpec
      dsimp only at hmodSpec ⊢
      exact ⟨hcompat.noLateModel hfkC hmodSpec.1, hmodSpec.2⟩
  · rcases htyBr with rfl | ⟨h1, h2, h3, h4, sty, hinf⟩ | hsym
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, h2, constsResolve_ext hx h3, h4, sty, hJ.infer hx hinf⟩)
    · exact Or.inr (Or.inr (hsym.ext hx))
  · exact Forall₂.imp_mem hrules fun _ _ rC hrC hrule =>
      hrule.weaken hJ hx hxSelf hcompat.ctorTypesResolve (hcompat.recCtorsResolve hfkC rC hrC)

/-! ## Block freshness and `IndRoutesJ.weaken` -/

private theorem sumSplit_mem_ctor :
    ∀ {rest : List (ConstantInfo md)} {cs : List (ConstantVal md × Nat × Nat)}
      {cvR : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)},
      Ix.Kernel.sumSplit rest = some (cs, cvR, mI, rP, rules) →
      ∀ c ∈ cs, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 ∈ rest := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ h; exact nomatch h
  | cons ci tail ih =>
    intro cs cvR mI rP rules h c hc
    cases ci with
    | recInfo _ _ _ _ =>
      cases tail with
      | nil =>
        simp only [Ix.Kernel.sumSplit, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact nomatch hc
      | cons _ _ => exact nomatch h
    | ctorInfo _ _ _ =>
      simp only [Ix.Kernel.sumSplit, Option.map_eq_some_iff] at h
      obtain ⟨⟨cs', q⟩, hq, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hq c hc')
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | projInfo _ => exact nomatch h

private theorem sumSplit_mem_rec :
    ∀ {rest : List (ConstantInfo md)} {cs : List (ConstantVal md × Nat × Nat)}
      {cvR : ConstantVal md} {mI rP : Nat} {rules : List (RecRule md)},
      Ix.Kernel.sumSplit rest = some (cs, cvR, mI, rP, rules) →
      ConstantInfo.recInfo cvR mI rP rules ∈ rest := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ h; exact nomatch h
  | cons ci tail ih =>
    intro cs cvR mI rP rules h
    cases ci with
    | recInfo _ _ _ _ =>
      cases tail with
      | nil =>
        simp only [Ix.Kernel.sumSplit, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h
        exact List.mem_cons_self
      | cons _ _ => exact nomatch h
    | ctorInfo _ _ _ =>
      simp only [Ix.Kernel.sumSplit, Option.map_eq_some_iff] at h
      obtain ⟨⟨_, q⟩, hq, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      exact List.mem_cons_of_mem _ (ih hq)
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | projInfo _ => exact nomatch h

private theorem nativeParts?_members {nPd : Nat} {block : List (ConstantInfo md)}
    {p₀ : NativeParts md} (h : Ix.Kernel.nativeParts? nPd block = some p₀) :
    (∃ caps, ConstantInfo.indInfo p₀.cvT caps ∈ block) ∧
    (∀ c ∈ p₀.ctors, ∃ nPc, ConstantInfo.ctorInfo c.1 nPc c.2 ∈ block) ∧
    (∃ mI rP rules, ConstantInfo.recInfo p₀.cvR mI rP rules ∈ block) := by
  simp only [Ix.Kernel.nativeParts?, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  unfold Ix.Kernel.nativeShape? at hs
  split at hs
  · rename_i cvT caps rest
    split at hs
    · rename_i cs cvR mI rP rules hsplit
      have key : s.cvT = cvT ∧ s.cvR = cvR ∧ s.ctors = cs.map fun c => (c.1, c.2.2) := by
        repeat' split at hs
        all_goals first
          | (simp only at hs; subst hs; exact ⟨rfl, rfl, rfl⟩)
          | (simp at hs; obtain ⟨-, rfl⟩ := hs; exact ⟨rfl, rfl, rfl⟩)
          | (simp at hs; obtain ⟨-, hs⟩ := hs
             split at hs <;> (simp only [Option.some.injEq] at hs; subst hs; exact ⟨rfl, rfl, rfl⟩))
          | (simp at hs)
      refine ⟨⟨caps, by show ConstantInfo.indInfo s.cvT caps ∈ _; rw [key.1]; exact List.mem_cons_self⟩,
        fun c hc => ?_,
        ⟨mI, rP, rules, ?_⟩⟩
      · have hc' : c ∈ cs.map fun c => (c.1, c.2.2) := by rw [← key.2.2]; exact hc
        obtain ⟨⟨cvC, nPc, nFc⟩, hmem, rfl⟩ := List.mem_map.mp hc'
        exact ⟨nPc, List.mem_cons_of_mem _ (sumSplit_mem_ctor hsplit _ hmem)⟩
      · show ConstantInfo.recInfo s.cvR mI rP rules ∈ _
        rw [key.2.1]
        exact List.mem_cons_of_mem _ (sumSplit_mem_rec hsplit)
    · exact nomatch hs
  · exact nomatch hs

private theorem nativePartsNoRec?_members {nPd : Nat} {block : List (ConstantInfo md)}
    {p₀ : NativeParts md} (h : nativePartsNoRec? nPd block = some p₀) :
    (∃ caps, ConstantInfo.indInfo p₀.cvT caps ∈ block) ∧
    (∀ c ∈ p₀.ctors, ∃ nPc, ConstantInfo.ctorInfo c.1 nPc c.2 ∈ block) := by
  unfold nativePartsNoRec? at h
  cases block with
  | nil => exact nomatch h
  | cons ci rest =>
    cases ci with
    | indInfo cvT caps =>
      dsimp only at h
      split at h
      · next hall =>
        obtain ⟨⟨_, hT⟩, hC, -⟩ := nativeParts?_members h
        refine ⟨⟨caps, ?_⟩, fun c hc => ?_⟩
        · rcases List.mem_cons.mp hT with heq | hmem
          · have hcvT : p₀.cvT = cvT := (ConstantInfo.indInfo.inj heq).1
            rw [hcvT]
            exact List.mem_cons_self
          · exfalso
            rcases List.mem_append.mp hmem with hrest | hstub
            · have := List.all_eq_true.mp hall _ hrest
              exact nomatch this
            · rw [List.mem_singleton] at hstub
              unfold nativeRecStub at hstub
              exact nomatch hstub
        · obtain ⟨nPc, hmem⟩ := hC c hc
          rcases List.mem_cons.mp hmem with heq | hmem'
          · exact nomatch heq
          · rcases List.mem_append.mp hmem' with hrest | hstub
            · exact ⟨nPc, List.mem_cons_of_mem _ hrest⟩
            · rw [List.mem_singleton] at hstub
              unfold nativeRecStub at hstub
              exact nomatch hstub
      · exact nomatch h
    | _ => exact nomatch h

/-- Freshness conditions in `X` for all constants an inductive block may install or guard
across any route of `IndRoutesJ`. -/
structure IndBlockFresh (X : Env md) (block : List (ConstantInfo md)) (nP : Nat) : Prop where
  members : ∀ ci ∈ block, X.find? ci.name = none
  projTables : ∀ ci ∈ block, (∃ cv caps, ci = .indInfo cv caps) →
    X.find? (projTableName ci.name) = none
  projFns : ∀ p₀, (Ix.Kernel.nativeParts? nP block = some p₀ ∨
      nativePartsNoRec? nP block = some p₀) →
    p₀.nIdx = 0 → ∀ c, p₀.ctors = [c] → ∀ j < c.2,
    X.find? (projFnName p₀.cvT.name j) = none
  twinModels : ∀ ci ∈ block, (∃ cv mI rP rules, ci = .recInfo cv mI rP rules) →
    X.find? (auxKey ci.name .model) = none

/-- All four routes of `IndRoutesJ` weaken along `EnvExt`, adding the exact same constants. -/
theorem IndRoutesJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hx : EnvExt env X) (hcompat : TwinEnvCompat env X)
    (hfresh : IndBlockFresh X block nP)
    (h : IndRoutesJ J env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ IndRoutesJ J X block nP ⟨added ++ X.consts⟩ := by
  rcases h with ⟨p₀, hp₀, hnat⟩ | hmod | ⟨p₀, hp₀, hnr⟩ | htwin
  · obtain ⟨⟨caps, hTmem⟩, hCmem, ⟨_, _, _, hRmem⟩⟩ := nativeParts?_members hp₀
    obtain ⟨added, henv₂, hnatX⟩ := hnat.weaken hJ hx
      (hfresh.members _ hTmem)
      (fun c hc => by obtain ⟨_, hmem⟩ := hCmem c hc; exact hfresh.members _ hmem)
      (hfresh.members _ hRmem)
      (hfresh.projTables _ hTmem ⟨p₀.cvT, caps, rfl⟩)
      (hfresh.projFns p₀ (Or.inl hp₀))
    exact ⟨added, henv₂, Or.inl ⟨p₀, hp₀, hnatX⟩⟩
  · obtain ⟨added, henv₂, hmodX⟩ := hmod.weaken hJ hx hcompat.ctorTypesResolve
      hfresh.members hfresh.projTables
    exact ⟨added, henv₂, Or.inr (Or.inl hmodX)⟩
  · obtain ⟨⟨caps, hTmem⟩, hCmem⟩ := nativePartsNoRec?_members hp₀
    obtain ⟨added, henv₂, hnrX⟩ := hnr.weaken hJ hx
      (hfresh.members _ hTmem)
      (fun c hc => by obtain ⟨_, hmem⟩ := hCmem c hc; exact hfresh.members _ hmem)
      (hfresh.projTables _ hTmem ⟨p₀.cvT, caps, rfl⟩)
      (hfresh.projFns p₀ (Or.inr hp₀))
    exact ⟨added, henv₂, Or.inr (Or.inr (Or.inl ⟨p₀, hp₀, hnrX⟩))⟩
  · obtain ⟨added, henv₂, htwinX⟩ := htwin.weaken hJ hx hcompat hfresh.members
      (fun ci hci => by
        obtain ⟨ws, -, -, hblk, -⟩ := htwin
        rw [hblk] at hci
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hci
        exact hfresh.twinModels _ (by rw [hblk]; exact List.mem_map.mpr ⟨w, hw, rfl⟩)
          ⟨w.cvW, w.mI, w.rP, w.rulesW, rfl⟩)
    exact ⟨added, henv₂, Or.inr (Or.inr (Or.inr htwinX))⟩

/-! ## Declaration dispatch weakening (`DeclRunJ.weaken`) -/

/-- Freshness in `X` of the non-inductive constants a declaration installs. -/
def DeclFresh (X : Env md) : Declaration md → Prop
  | .defnDecl cv _ _ => X.find? cv.name = none
  | .thmDecl cv _ => X.find? cv.name = none
  | .opaqueDecl cv _ => X.find? cv.name = none
  | .axiomDecl cv => cv.name = propextName ∨ cv.name = choiceName → X.find? cv.name = none
  | .basisDecl kind => ∀ c ∈ kind.declsA, X.find? c.name = none
  | .indDecl block _ =>
    match basisPinHit block with
    | some kind => ∀ c ∈ kind.declsA, X.find? c.name = none
    | none => True
  | .quotDecl k _ =>
    match k with
    | .type => ∀ c ∈ BasisKind.quotK.declsA, X.find? c.name = none
    | _ => True

/-- **Declaration-step weakening dispatch**, parametric in the inductive route. -/
theorem DeclRunJ.weaken {J : Judgements md} (hJ : JudgementsWeaken J)
    {Ind Ind' : List (ConstantInfo md) → Nat → Env md → Prop}
    {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExt env X)
    (hfresh : DeclFresh X d)
    (hind : ∀ {block : List (ConstantInfo md)} {nP : Nat},
      d = .indDecl block nP → basisPinHit block = none →
      Ind block nP env₂ →
      env₂ = env ∨ ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ Ind' block nP ⟨added ++ X.consts⟩)
    (h : DeclRunJ J Ind env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧ DeclRunJ J Ind' X d ⟨added ++ X.consts⟩ := by
  cases d with
  | defnDecl _ _ _ =>
    obtain ⟨added, henv₂, hX⟩ := DeclDefnRunJ.weaken hJ hx hfresh h
    exact Or.inr ⟨added, henv₂, hX⟩
  | thmDecl _ _ =>
    obtain ⟨added, henv₂, hX⟩ := DeclThmRunJ.weaken hJ hx hfresh h
    exact Or.inr ⟨added, henv₂, hX⟩
  | opaqueDecl _ _ =>
    obtain ⟨added, henv₂, hX⟩ := DeclOpaqueRunJ.weaken hJ hx hfresh h
    exact Or.inr ⟨added, henv₂, hX⟩
  | axiomDecl _ =>
    exact DeclAxiomRunJ.weaken hJ hx hfresh h
  | basisDecl kind =>
    obtain ⟨henv₂, hX⟩ := DeclBasisRun.weaken hx hfresh h
    exact Or.inr ⟨kind.declsA.reverse, henv₂, hX⟩
  | indDecl block _ =>
    simp only [DeclRunJ, DeclFresh] at h hfresh ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h hfresh
      obtain ⟨henv₂, hX⟩ := DeclBasisRun.weaken hx hfresh h
      exact Or.inr ⟨kind.declsA.reverse, henv₂, hX⟩
    | none =>
      rw [hpin] at h
      exact hind rfl hpin h
  | quotDecl k _ =>
    simp only [DeclRunJ, DeclFresh] at h hfresh ⊢
    cases k with
    | type =>
      obtain ⟨henv₂, hX⟩ := DeclBasisRun.weaken hx hfresh h
      exact Or.inr ⟨BasisKind.quotK.declsA.reverse, henv₂, hX⟩
    | ctor | lift | ind | sound =>
      exact Or.inl h

/-- Declaration-step weakening specialized to the modeled inductive route (`DeclIndRunJ`). -/
theorem DeclRunJ.weaken_modeled {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExt env X) (hct : CtorTypesResolve env)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      (∀ ci ∈ block, X.find? ci.name = none) ∧
      (∀ ci ∈ block, (∃ cv caps, ci = .indInfo cv caps) →
        X.find? (projTableName ci.name) = none))
    (h : DeclRunJ J (fun block _ => DeclIndRunJ J env block) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ J (fun block _ => DeclIndRunJ J X block) X d ⟨added ++ X.consts⟩ :=
  DeclRunJ.weaken hJ hx hfresh (fun hd hpin hind => by
    obtain ⟨hm, hpt⟩ := hfreshInd _ _ hd hpin
    exact Or.inr (DeclIndRunJ.weaken hJ hx hct hm hpt hind)) h

/-- Declaration-step weakening specialized to all inductive routes (`IndRoutesJ`). -/
theorem DeclRunJ.weaken_indRoutes {J : Judgements md} (hJ : JudgementsWeaken J)
    {env env₂ X : Env md} {d : Declaration md}
    (hx : EnvExt env X) (hcompat : TwinEnvCompat env X)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFresh X block nP)
    (h : DeclRunJ J (IndRoutesJ J env) env d env₂) :
    env₂ = env ∨
      ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
        DeclRunJ J (IndRoutesJ J X) X d ⟨added ++ X.consts⟩ :=
  DeclRunJ.weaken hJ hx hfresh (fun hd hpin hind =>
    Or.inr (IndRoutesJ.weaken hJ hx hcompat (hfreshInd _ _ hd hpin) hind)) h

end Ix.Kernel.Semantics
