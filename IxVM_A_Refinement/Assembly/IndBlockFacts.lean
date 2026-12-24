import IxVM_A_Refinement.Decl.ConstsAtLevels
import IxVM_A_Refinement.Assembly.NativeBlockFinalRetHead
import IxVM_A_Refinement.Assembly.NativeAtFacts
import IxVM_A_Refinement.Binding.FamilyFlat
import IxVM_A_Refinement.Binding.FamilyRecon
import IxVM_A_Refinement.Binding.FamilyReconLocal
import IxCK.Kernel.Model.Inductives.Uniform.BlockChecked

/-! # Stored Inductive Block Invariant (`IndBlockFacts`)

Carries the env-and-store facts about previously installed inductive blocks needed to construct
`Decl.InstalledContFacts` whenever a later modeled inductive block nests an earlier block:

* `ind_pos_lps` / `ctor_pos_lps`: every stored inductive and constructor uses positional level
  parameters `List.range n`.
* `nonBasisBlocks`: every stored non-basis inductive at an `iPrj` record belongs to a `.muts ms`
  block stored in `E` whose `.indc` entries occupy a prefix `0 ..< ak`, with every member and
  constructor stored in `env` and uniform own-level occurrences (`Decl.ConstsAtLevels`) on every
  constructor body after stripping `nPc` leading parameter binders (`Expr.stripPis nPc`).

Provided constructors:
* `indBlockFacts_basis`: holds at `TableInhabit.basisEnv` (decided on the 6 basis blocks;
  `nonBasisBlocks` is vacuous by `basisEnv_find_ind_reserved`).
* `IndBlockFacts.step_noIndCtor`: preserved across any extension adding no `.indInfo` or `.ctorInfo`.
* `IndBlockFacts.install_native`: preserved across a one-member native inductive install
  (both telescope and alias formers), deriving `Decl.ConstsAtLevels` from `nativeFieldsOk` and
  `SumCtorsRunJ`.
* `IndBlockFacts.install_modeled`: preserved across a modeled inductive block install whose
  constructors satisfy `Decl.ConstsAtLevels` after stripping `nP` parameter binders (Gate G2).
-/

set_option linter.unusedVariables false

namespace IxVM.Refinement.Typing

open IxVM.Consistency
open Ix.Kernel (Mode ConstantInfo ConstantVal IndCaps Key Level LevelParam Expr Env EnvExt
  openPisAtFvars)
open Ix.Kernel.Semantics (NativeFam SumCtorsRunJ SumCtorRunJ)
open IxVM.Refinement.Decl (ConstsAtLevels constsAtLevels_of_openPisAtFvars
  constsAtLevels_of_getApp stripPis_of_openPisAtFvars)

/-! ## `ConstsAtLevels` from `constsResolveShallow` and `nativeOpenedOk` -/

private theorem constsAtLevels_of_constsResolve {md : Mode} [BEq (Key md)] [LawfulBEq (Key md)]
    {env : Env md} {T : Key md} {us : List Level} (hnone : env.find? T = none) :
    ∀ {e : Expr md}, e.constsResolve env = true → ConstsAtLevels [T] us e
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => trivial
  | .const c vs, h => by
    intro hc
    have hce : c = T := List.mem_singleton.mp hc
    subst hce
    simp [Expr.constsResolve, hnone] at h
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_constsResolve hnone h.1, constsAtLevels_of_constsResolve hnone h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_constsResolve hnone h.1, constsAtLevels_of_constsResolve hnone h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_constsResolve hnone h.1.1,
      constsAtLevels_of_constsResolve hnone h.1.2,
      constsAtLevels_of_constsResolve hnone h.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact constsAtLevels_of_constsResolve (e := e) hnone h.2

private theorem constsAtLevels_of_eraseFvarTypes {md : Mode} {names : List (Key md)}
    {us : List Level} :
    ∀ {e : Expr md}, ConstsAtLevels names us (Expr.eraseFvarTypes e) → ConstsAtLevels names us e
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => trivial
  | .const _ _, h => h
  | .app f a, h =>
    ⟨constsAtLevels_of_eraseFvarTypes (e := f) h.1, constsAtLevels_of_eraseFvarTypes (e := a) h.2⟩
  | .lam t b _, h | .forallE t b _, h =>
    ⟨constsAtLevels_of_eraseFvarTypes (e := t) h.1, constsAtLevels_of_eraseFvarTypes (e := b) h.2⟩
  | .letE t v b _, h =>
    ⟨constsAtLevels_of_eraseFvarTypes (e := t) h.1, constsAtLevels_of_eraseFvarTypes (e := v) h.2.1,
      constsAtLevels_of_eraseFvarTypes (e := b) h.2.2⟩
  | .proj _ _ e, h => constsAtLevels_of_eraseFvarTypes (e := e) h

private theorem constsAtLevels_of_constsResolveShallow {md : Mode} [BEq (Key md)]
    [LawfulBEq (Key md)] {env : Env md} {T : Key md} {us : List Level}
    (hnone : env.find? T = none) {e : Expr md} (h : e.constsResolveShallow env = true) :
    ConstsAtLevels [T] us e :=
  constsAtLevels_of_eraseFvarTypes (constsAtLevels_of_constsResolve hnone h)

private theorem openPisAtFvars_isFvar {md : Mode} :
    ∀ {n : Nat} {e : Expr md} {d : Nat} {fvs : List (Expr md)} {crest : Expr md},
      openPisAtFvars n e d = some (fvs, crest) →
      ∀ x ∈ fvs, ∃ i ty, x = .fvar i ty
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    intro _ hm; cases hm
  | n + 1, .forallE dom body _, d, fvs, crest, h => by
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => simp [hop] at h
    | some p =>
      rw [hop] at h
      injection h with heq
      injection heq with hfvs _
      subst hfvs
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨d, dom, rfl⟩
      · exact openPisAtFvars_isFvar hop x hx'
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .app _ _, _, _, _, h
  | _ + 1, .lam _ _ _, _, _, _, h | _ + 1, .letE _ _ _ _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

private theorem openPisAtFvars_length {md : Mode} :
    ∀ {n : Nat} {e : Expr md} {d : Nat} {fvs : List (Expr md)} {crest : Expr md},
      openPisAtFvars n e d = some (fvs, crest) → fvs.length = n
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, .forallE dom body _, d, fvs, crest, h => by
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => simp [hop] at h
    | some p =>
      rw [hop] at h
      injection h with heq
      injection heq with hfvs _
      subst hfvs
      simp [openPisAtFvars_length hop]
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .app _ _, _, _, _, h
  | _ + 1, .lam _ _ _, _, _, _, h | _ + 1, .letE _ _ _ _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

private theorem constsAtLevels_of_appHead_fvs {env : Env .anon} {T : Key .anon}
    {lps : List LevelParam} {nP : Nat} {fvsP : List (Expr .anon)} {e : Expr .anon}
    (hnone : env.find? T = none)
    (hfvs : ∀ a ∈ fvsP, ∃ i ty, a = .fvar i ty)
    (hfn : e.getAppFn = .const T (lps.map .param))
    (htake : e.getAppArgs.take nP = fvsP)
    (hdrop : (e.getAppArgs.drop nP).all (fun a => a.constsResolveShallow env) = true) :
    ConstsAtLevels [T] (lps.map .param) e := by
  refine constsAtLevels_of_getApp ?_ ?_
  · rw [hfn]
    intro _; rfl
  · intro a ha
    have hsplit : a ∈ e.getAppArgs.take nP ++ e.getAppArgs.drop nP := by
      rw [List.take_append_drop]; exact ha
    rcases List.mem_append.mp hsplit with h1 | h2
    · rw [htake] at h1
      obtain ⟨i, ty, rfl⟩ := hfvs a h1
      trivial
    · exact constsAtLevels_of_constsResolveShallow hnone (List.all_eq_true.mp hdrop a h2)

/-- For any native constructor validated by `SumCtorRunJ` and `nativeOpenedOk` against a pre-block
environment `env` where `T` is fresh, stripping `nP` leading parameter binders yields a body with
uniform own-level occurrences `ConstsAtLevels [T] (lps.map .param)`. -/
theorem constsAtLevels_of_nativeOpenedOk {env : Env .anon} {T : Key .anon}
    {lps : List LevelParam} {nP nIdx nF : Nat} {cty : Expr .anon}
    {ks : List Ix.Kernel.RecFieldKind} {fvsP : List (Expr .anon)} {crest : Expr .anon}
    {xFvs idxArgs : List (Expr .anon)}
    (hnone : env.find? T = none)
    (hopP : openPisAtFvars nP cty 0 = some (fvsP, crest))
    (hopF : openPisAtFvars nF crest nP = some (xFvs, Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs)))
    (hok : Ix.Kernel.nativeOpenedOk env T lps nP nIdx cty nF ks = true) :
    ∀ pbs body, cty.stripPis nP = some (pbs, body) →
      ConstsAtLevels [T] (lps.map .param) body := by
  unfold Ix.Kernel.nativeOpenedOk at hok
  rw [hopP] at hok
  dsimp only at hok
  rw [hopF] at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hresDrop, hfields⟩ := hok
  have hfvs_is : ∀ a ∈ fvsP, ∃ i ty, a = .fvar i ty := openPisAtFvars_isFvar hopP
  have hfvs_len : fvsP.length = nP := openPisAtFvars_length hopP
  have hxFvs_len : xFvs.length = nF := openPisAtFvars_length hopF
  have hcrest : ConstsAtLevels [T] (lps.map .param) crest := by
    refine constsAtLevels_of_openPisAtFvars hopF ?_ ?_
    · intro x hx
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
      have hiF : i < nF := hxFvs_len ▸ hi
      have hfi := List.all_eq_true.mp hfields i (List.mem_range.mpr hiF)
      have hget? : xFvs[i]? = some x := by rw [List.getElem?_eq_getElem hi, hget]
      rw [hget?] at hfi
      cases hk : ks.getD i .ordinary with
      | ordinary =>
        rw [hk] at hfi
        exact constsAtLevels_of_constsResolveShallow hnone hfi
      | recursive =>
        rw [hk] at hfi
        simp only [Bool.and_eq_true, beq_iff_eq] at hfi
        exact constsAtLevels_of_appHead_fvs hnone hfvs_is hfi.1.1.1.1.1 hfi.1.1.1.1.2 hfi.1.1.2
      | reflexive =>
        rw [hk] at hfi
        dsimp only at hfi
        cases hopA : openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
        | none => rw [hopA] at hfi; cases hfi
        | some pA =>
          rw [hopA] at hfi
          dsimp only at hfi
          simp only [Bool.and_eq_true, beq_iff_eq] at hfi
          refine constsAtLevels_of_openPisAtFvars hopA ?_ ?_
          · intro a ha
            exact constsAtLevels_of_constsResolveShallow hnone
              (List.all_eq_true.mp hfi.1.1.1.1.1.1.2 a ha)
          · exact constsAtLevels_of_appHead_fvs hnone hfvs_is
              hfi.1.1.1.1.1.2 hfi.1.1.1.1.2 hfi.1.1.2
      | negative => rw [hk] at hfi; cases hfi
      | unsupported => rw [hk] at hfi; cases hfi
    · refine constsAtLevels_of_appHead_fvs hnone hfvs_is ?_ ?_ hresDrop
      · rw [Ix.Kernel.Expr.getAppFn_mkAppN]; rfl
      · rw [Ix.Kernel.Expr.getAppArgs_mkAppN]
        change (List.take nP ([] ++ (fvsP ++ idxArgs))) = fvsP
        rw [List.nil_append, List.take_append_of_le_length (le_of_eq hfvs_len.symm),
          List.take_of_length_le (le_of_eq hfvs_len)]
  intro pbs body hst
  obtain ⟨pbs₀, body₀, hst₀, hiff⟩ := stripPis_of_openPisAtFvars hopP
  rw [hst₀] at hst
  injection hst with heq
  injection heq with _ hbody
  subst hbody
  exact (hiff [T] (lps.map .param)).mp hcrest

/-! ## Syntactic flatness of native constructors (`NativeCtorFlat`) -/

/-- A field domain has no nested occurrence of `T`: either `T`-free, or a `∀`-telescope of
`T`-free domains ending in a `T`-headed application with `T`-free arguments. -/
def NativeDomFlat (T : Key .anon) : Expr .anon → Prop
  | .forallE d b _ =>
      Ix.Kernel.Model.Uniform.exprMemberFree [T] d = true ∧ NativeDomFlat T b
  | e =>
      Ix.Kernel.Model.Uniform.exprMemberFree [T] e = true ∨
      (∃ us, e.getAppFn = .const T us ∧
        ∀ a ∈ e.getAppArgs, Ix.Kernel.Model.Uniform.exprMemberFree [T] a = true)

/-- A constructor body (after stripping parameter binders) has no nested occurrence of `T`:
a `∀`-telescope of `NativeDomFlat T` fields ending in a `T`-headed application with `T`-free
arguments. -/
def NativeCtorFlat (T : Key .anon) : Expr .anon → Prop
  | .forallE d b _ => NativeDomFlat T d ∧ NativeCtorFlat T b
  | e => ∃ us, e.getAppFn = .const T us ∧
      ∀ a ∈ e.getAppArgs, Ix.Kernel.Model.Uniform.exprMemberFree [T] a = true

private theorem exprMemberFree_of_constsResolve {md : Mode} [BEq (Key md)] [LawfulBEq (Key md)]
    {env : Env md} {T : Key md} (hnone : env.find? T = none) :
    ∀ {e : Expr md}, e.constsResolve env = true →
      Ix.Kernel.Model.Uniform.exprMemberFree [T] e = true
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => rfl
  | .const c _, h => by
    simp only [Ix.Kernel.Model.Uniform.exprMemberFree, List.contains_cons, List.contains_nil,
      Bool.or_false, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro hc
    subst hc
    simp [Expr.constsResolve, hnone] at h
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_of_constsResolve hnone h.1, exprMemberFree_of_constsResolve hnone h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true]
    exact ⟨exprMemberFree_of_constsResolve hnone h.1, exprMemberFree_of_constsResolve hnone h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true]
    exact ⟨⟨exprMemberFree_of_constsResolve hnone h.1.1,
      exprMemberFree_of_constsResolve hnone h.1.2⟩,
      exprMemberFree_of_constsResolve hnone h.2⟩
  | .proj s _ e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true, List.contains_cons,
      List.contains_nil, Bool.or_false, Bool.not_eq_true', beq_eq_false_iff_ne]
    refine ⟨?_, exprMemberFree_of_constsResolve (e := e) hnone h.2⟩
    intro hs
    subst hs
    simp [hnone] at h

private theorem exprMemberFree_of_eraseFvarTypes {md : Mode} {names : List (Key md)} :
    ∀ {e : Expr md},
      Ix.Kernel.Model.Uniform.exprMemberFree names (Expr.eraseFvarTypes e) = true →
      Ix.Kernel.Model.Uniform.exprMemberFree names e = true
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => rfl
  | .const _ _, h => h
  | .app f a, h => by
    simp only [Expr.eraseFvarTypes, Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_of_eraseFvarTypes (e := f) h.1,
      exprMemberFree_of_eraseFvarTypes (e := a) h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.eraseFvarTypes, Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_of_eraseFvarTypes (e := t) h.1,
      exprMemberFree_of_eraseFvarTypes (e := b) h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.eraseFvarTypes, Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprMemberFree_of_eraseFvarTypes (e := t) h.1.1,
      exprMemberFree_of_eraseFvarTypes (e := v) h.1.2⟩,
      exprMemberFree_of_eraseFvarTypes (e := b) h.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.eraseFvarTypes, Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprMemberFree_of_eraseFvarTypes (e := e) h.2⟩

private theorem exprMemberFree_of_constsResolveShallow {md : Mode} [BEq (Key md)]
    [LawfulBEq (Key md)] {env : Env md} {T : Key md}
    (hnone : env.find? T = none) {e : Expr md} (h : e.constsResolveShallow env = true) :
    Ix.Kernel.Model.Uniform.exprMemberFree [T] e = true :=
  exprMemberFree_of_eraseFvarTypes (exprMemberFree_of_constsResolve hnone h)

private theorem exprMemberFree_of_instantiate1_fvar {md : Mode} {names : List (Key md)}
    {i : Nat} {ty : Expr md} :
    ∀ {e : Expr md} {k : Nat},
      Ix.Kernel.Model.Uniform.exprMemberFree names (e.instantiate1 (.fvar i ty) k) = true →
      Ix.Kernel.Model.Uniform.exprMemberFree names e = true
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => rfl
  | .const _ _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.instantiate1, Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_of_instantiate1_fvar h.1, exprMemberFree_of_instantiate1_fvar h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [Expr.instantiate1, Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_of_instantiate1_fvar h.1, exprMemberFree_of_instantiate1_fvar h.2⟩
  | .letE t v b _, k, h => by
    simp only [Expr.instantiate1, Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprMemberFree_of_instantiate1_fvar h.1.1, exprMemberFree_of_instantiate1_fvar h.1.2⟩,
      exprMemberFree_of_instantiate1_fvar h.2⟩
  | .proj _ _ e, k, h => by
    simp only [Expr.instantiate1, Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprMemberFree_of_instantiate1_fvar (e := e) h.2⟩

private theorem getAppFn_of_instantiate1_fvar_const {md : Mode} {i : Nat} {ty : Expr md}
    {T : Key md} {us : List Level} :
    ∀ {e : Expr md} {k : Nat},
      (e.instantiate1 (.fvar i ty) k).getAppFn = .const T us →
      (∀ a ∈ (e.instantiate1 (.fvar i ty) k).getAppArgs,
        Ix.Kernel.Model.Uniform.exprMemberFree [T] a = true) →
      e.getAppFn = .const T us ∧
      ∀ a ∈ e.getAppArgs, Ix.Kernel.Model.Uniform.exprMemberFree [T] a = true
  | .app f a, k, hfn, hargs => by
    simp only [Expr.instantiate1, Expr.getAppFn, Expr.getAppArgs] at hfn hargs ⊢
    have hargs_f : ∀ x ∈ (f.instantiate1 (.fvar i ty) k).getAppArgs,
        Ix.Kernel.Model.Uniform.exprMemberFree [T] x = true :=
      fun x hx => hargs x (List.mem_append_left _ hx)
    have ha : Ix.Kernel.Model.Uniform.exprMemberFree [T] a = true :=
      exprMemberFree_of_instantiate1_fvar (hargs _ (List.mem_append_right _ List.mem_cons_self))
    have ⟨hffn, hfargs⟩ := getAppFn_of_instantiate1_fvar_const (e := f) (k := k) hfn hargs_f
    refine ⟨hffn, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact hfargs x h1
    · rw [List.mem_singleton.mp h2]; exact ha
  | .const c vs, _, hfn, _ => by
    simp only [Expr.instantiate1, Expr.getAppFn] at hfn
    exact ⟨hfn, fun _ hm => nomatch hm⟩
  | .bvar j, k, hfn, _ => by
    simp only [Expr.instantiate1] at hfn
    split at hfn
    · cases hfn
    · split at hfn <;> cases hfn
  | .fvar _ _, _, hfn, _ | .sort _, _, hfn, _ | .lam _ _ _, _, hfn, _
  | .forallE _ _ _, _, hfn, _ | .letE _ _ _ _, _, hfn, _ | .lit _, _, hfn, _
  | .proj _ _ _, _, hfn, _ => by
    simp [Expr.instantiate1, Expr.getAppFn] at hfn

private theorem nativeDomFlat_of_instantiate1_fvar {T : Key .anon} {i : Nat} {ty : Expr .anon} :
    ∀ {e : Expr .anon} {k : Nat},
      NativeDomFlat T (e.instantiate1 (.fvar i ty) k) → NativeDomFlat T e
  | .forallE d b _, k, h =>
    ⟨exprMemberFree_of_instantiate1_fvar h.1, nativeDomFlat_of_instantiate1_fvar h.2⟩
  | .bvar j, k, _ => Or.inl rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => Or.inl rfl
  | .const c vs, _, h => by
    rcases h with hmf | ⟨us, hfn, _⟩
    · exact Or.inl hmf
    · exact Or.inr ⟨us, hfn, fun _ hm => nomatch hm⟩
  | .app f a, k, h => by
    rcases h with hmf | ⟨us, hfn, hargs⟩
    · exact Or.inl (exprMemberFree_of_instantiate1_fvar hmf)
    · have ⟨hfn', hargs'⟩ := getAppFn_of_instantiate1_fvar_const (e := .app f a) (k := k) hfn hargs
      exact Or.inr ⟨us, hfn', hargs'⟩
  | .lam t b _, k, h => by
    rcases h with hmf | ⟨us, hfn, _⟩
    · exact Or.inl (exprMemberFree_of_instantiate1_fvar hmf)
    · simp [Expr.instantiate1, Expr.getAppFn] at hfn
  | .letE t v b _, k, h => by
    rcases h with hmf | ⟨us, hfn, _⟩
    · exact Or.inl (exprMemberFree_of_instantiate1_fvar hmf)
    · simp [Expr.instantiate1, Expr.getAppFn] at hfn
  | .proj s idx e, k, h => by
    rcases h with hmf | ⟨us, hfn, _⟩
    · exact Or.inl (exprMemberFree_of_instantiate1_fvar hmf)
    · simp [Expr.instantiate1, Expr.getAppFn] at hfn

private theorem nativeCtorFlat_of_instantiate1_fvar {T : Key .anon} {i : Nat} {ty : Expr .anon} :
    ∀ {e : Expr .anon} {k : Nat},
      NativeCtorFlat T (e.instantiate1 (.fvar i ty) k) → NativeCtorFlat T e
  | .forallE d b _, k, h =>
    ⟨nativeDomFlat_of_instantiate1_fvar h.1, nativeCtorFlat_of_instantiate1_fvar h.2⟩
  | .app f a, k, ⟨us, hfn, hargs⟩ => by
    have ⟨hfn', hargs'⟩ := getAppFn_of_instantiate1_fvar_const (e := .app f a) (k := k) hfn hargs
    exact ⟨us, hfn', hargs'⟩
  | .const c vs, _, ⟨us, hfn, _⟩ => ⟨us, hfn, fun _ hm => nomatch hm⟩
  | .bvar j, k, h => by
    simp only [Expr.instantiate1] at h
    split at h
    · obtain ⟨_, hfn, _⟩ := h; cases hfn
    · split at h <;> (obtain ⟨_, hfn, _⟩ := h; cases hfn)
  | .fvar _ _, _, ⟨_, hfn, _⟩ | .sort _, _, ⟨_, hfn, _⟩ | .lam _ _ _, _, ⟨_, hfn, _⟩
  | .letE _ _ _ _, _, ⟨_, hfn, _⟩ | .lit _, _, ⟨_, hfn, _⟩ | .proj _ _ _, _, ⟨_, hfn, _⟩ => by
    simp [Expr.instantiate1, Expr.getAppFn] at hfn

private theorem nativeDomFlat_of_exprMemberFree {T : Key .anon} :
    ∀ {e : Expr .anon},
      Ix.Kernel.Model.Uniform.exprMemberFree [T] e = true → NativeDomFlat T e
  | .forallE d b _, h => by
    simp only [Ix.Kernel.Model.Uniform.exprMemberFree, Bool.and_eq_true] at h
    exact ⟨h.1, nativeDomFlat_of_exprMemberFree h.2⟩
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h
  | .lam _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => Or.inl h

private theorem nativeDomFlat_of_openPisAtFvars {T : Key .anon} :
    ∀ {n : Nat} {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {rest : Expr .anon},
      openPisAtFvars n e d = some (fvs, rest) →
      (∀ x ∈ fvs, Ix.Kernel.Model.Uniform.exprMemberFree [T] x.fvarTypeD = true) →
      NativeDomFlat T rest →
      NativeDomFlat T e
  | 0, _, _, _, _, h, _, hrest => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; exact hrest
  | n + 1, .forallE dom body _, d, fvs, rest, h, hfvs, hrest => by
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => simp [hop] at h
    | some p =>
      rw [hop] at h
      injection h with heq; injection heq with hfvs_eq hrest_eq
      subst hfvs_eq hrest_eq
      refine ⟨hfvs (.fvar d dom) List.mem_cons_self,
        nativeDomFlat_of_instantiate1_fvar (i := d) (ty := dom) (k := 0) ?_⟩
      exact nativeDomFlat_of_openPisAtFvars hop
        (fun x hx => hfvs x (List.mem_cons_of_mem _ hx)) hrest
  | _ + 1, .bvar _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, h, _, _
  | _ + 1, .lit _, _, _, _, h, _, _ | _ + 1, .app _ _, _, _, _, h, _, _
  | _ + 1, .lam _ _ _, _, _, _, h, _, _ | _ + 1, .letE _ _ _ _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, h, _, _ => by
    simp [openPisAtFvars] at h

private theorem nativeCtorFlat_of_openPisAtFvars {T : Key .anon} :
    ∀ {n : Nat} {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {rest : Expr .anon},
      openPisAtFvars n e d = some (fvs, rest) →
      (∀ x ∈ fvs, NativeDomFlat T x.fvarTypeD) →
      NativeCtorFlat T rest →
      NativeCtorFlat T e
  | 0, _, _, _, _, h, _, hrest => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; exact hrest
  | n + 1, .forallE dom body _, d, fvs, rest, h, hfvs, hrest => by
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => simp [hop] at h
    | some p =>
      rw [hop] at h
      injection h with heq; injection heq with hfvs_eq hrest_eq
      subst hfvs_eq hrest_eq
      refine ⟨hfvs (.fvar d dom) List.mem_cons_self,
        nativeCtorFlat_of_instantiate1_fvar (i := d) (ty := dom) (k := 0) ?_⟩
      exact nativeCtorFlat_of_openPisAtFvars hop
        (fun x hx => hfvs x (List.mem_cons_of_mem _ hx)) hrest
  | _ + 1, .bvar _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, h, _, _
  | _ + 1, .lit _, _, _, _, h, _, _ | _ + 1, .app _ _, _, _, _, h, _, _
  | _ + 1, .lam _ _ _, _, _, _, h, _, _ | _ + 1, .letE _ _ _ _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, h, _, _ => by
    simp [openPisAtFvars] at h

private theorem nativeCtorFlat_of_stripPis_openPisAtFvars {T : Key .anon} :
    ∀ {n : Nat} {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {crest : Expr .anon}
      {pbs : List (Expr .anon × Ix.Kernel.BinderMeta)} {body : Expr .anon},
      openPisAtFvars n e d = some (fvs, crest) →
      e.stripPis n = some (pbs, body) →
      NativeCtorFlat T crest →
      NativeCtorFlat T body
  | 0, _, _, _, _, _, _, hop, hst, hcr => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    rw [← hst.2, hop.2]; exact hcr
  | n + 1, .forallE dom body₀ _, d, fvs, crest, pbs, body, hop, hst, hcr => by
    simp only [openPisAtFvars] at hop
    cases hop' : openPisAtFvars n (body₀.instantiate1 (.fvar d dom)) (d + 1) with
    | none => simp [hop'] at hop
    | some p =>
      rw [hop'] at hop
      injection hop with heq; injection heq with _ hcr_eq
      subst hcr_eq
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨pbs', body'⟩, hst', hp⟩ := hst
      injection hp with _ hb_eq
      subst hb_eq
      have hst_inst : ∃ pbs'', (body₀.instantiate1 (.fvar d dom)).stripPis n =
          some (pbs'', body'.instantiate1 (.fvar d dom) n) := by
        have go : ∀ (m : Nat) (e₀ : Expr .anon) (k : Nat) (bs₀ : List (Expr .anon × Ix.Kernel.BinderMeta))
            (r₀ : Expr .anon), e₀.stripPis m = some (bs₀, r₀) →
            ∃ bs₁, (e₀.instantiate1 (.fvar d dom) k).stripPis m =
              some (bs₁, r₀.instantiate1 (.fvar d dom) (k + m)) := by
          intro m
          induction m with
          | zero =>
            intro e₀ k bs₀ r₀ h
            simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
            rw [h.2]; exact ⟨[], by simp [Expr.stripPis]⟩
          | succ m ih =>
            intro e₀ k bs₀ r₀ h
            cases e₀ <;> simp only [Expr.stripPis, Option.map_eq_some_iff, reduceCtorEq] at h
            rename_i t₀ b₀ m₀
            obtain ⟨⟨bs', r'⟩, hr', hp'⟩ := h
            injection hp' with _ hr_eq; subst hr_eq
            obtain ⟨bs₁, h1⟩ := ih b₀ (k + 1) bs' r' hr'
            refine ⟨(t₀.instantiate1 (.fvar d dom) k, m₀) :: bs₁, ?_⟩
            simp only [Expr.instantiate1, Expr.stripPis, Option.map_eq_some_iff]
            exact ⟨(bs₁, r'.instantiate1 (.fvar d dom) (k + 1 + m)), h1,
              by simp [Nat.add_assoc, Nat.add_comm 1 m]⟩
        simpa using go n body₀ 0 pbs' body' hst'
      obtain ⟨pbs'', hst''⟩ := hst_inst
      exact nativeCtorFlat_of_instantiate1_fvar
        (nativeCtorFlat_of_stripPis_openPisAtFvars hop' hst'' hcr)
  | _ + 1, .bvar _, _, _, _, _, _, hop, _, _ | _ + 1, .fvar _ _, _, _, _, _, _, hop, _, _
  | _ + 1, .sort _, _, _, _, _, _, hop, _, _ | _ + 1, .const _ _, _, _, _, _, _, hop, _, _
  | _ + 1, .lit _, _, _, _, _, _, hop, _, _ | _ + 1, .app _ _, _, _, _, _, _, hop, _, _
  | _ + 1, .lam _ _ _, _, _, _, _, _, hop, _, _ | _ + 1, .letE _ _ _ _, _, _, _, _, _, hop, _, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, hop, _, _ => by
    simp [openPisAtFvars] at hop

private theorem nativeHead_args_free {env : Env .anon} {T : Key .anon}
    {lps : List LevelParam} {nP : Nat} {fvsP : List (Expr .anon)} {e : Expr .anon}
    (hnone : env.find? T = none)
    (hfvs : ∀ a ∈ fvsP, ∃ i ty, a = .fvar i ty)
    (hfn : e.getAppFn = .const T (lps.map .param))
    (htake : e.getAppArgs.take nP = fvsP)
    (hdrop : (e.getAppArgs.drop nP).all (fun a => a.constsResolveShallow env) = true) :
    ∃ us, e.getAppFn = .const T us ∧
      ∀ a ∈ e.getAppArgs, Ix.Kernel.Model.Uniform.exprMemberFree [T] a = true := by
  refine ⟨lps.map .param, hfn, fun a ha => ?_⟩
  have hsplit : a ∈ e.getAppArgs.take nP ++ e.getAppArgs.drop nP := by
    rw [List.take_append_drop]; exact ha
  rcases List.mem_append.mp hsplit with h1 | h2
  · rw [htake] at h1
    obtain ⟨i, ty, rfl⟩ := hfvs a h1
    rfl
  · exact exprMemberFree_of_constsResolveShallow hnone (List.all_eq_true.mp hdrop a h2)

/-- For any native constructor validated by `nativeOpenedOk` against a pre-block environment `env`
where `T` is fresh, stripping `nP` leading parameter binders yields a `NativeCtorFlat T` body
(no nested occurrences of `T`). -/
theorem nativeCtorFlat_of_nativeOpenedOk {env : Env .anon} {T : Key .anon}
    {lps : List LevelParam} {nP nIdx nF : Nat} {cty : Expr .anon}
    {ks : List Ix.Kernel.RecFieldKind} {fvsP : List (Expr .anon)} {crest : Expr .anon}
    {xFvs idxArgs : List (Expr .anon)}
    (hnone : env.find? T = none)
    (hopP : openPisAtFvars nP cty 0 = some (fvsP, crest))
    (hopF : openPisAtFvars nF crest nP =
      some (xFvs, Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs)))
    (hok : Ix.Kernel.nativeOpenedOk env T lps nP nIdx cty nF ks = true) :
    ∀ pbs body, cty.stripPis nP = some (pbs, body) → NativeCtorFlat T body := by
  unfold Ix.Kernel.nativeOpenedOk at hok
  rw [hopP] at hok; dsimp only at hok
  rw [hopF] at hok; dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hresDrop, hfields⟩ := hok
  have hfvs_is : ∀ a ∈ fvsP, ∃ i ty, a = .fvar i ty := openPisAtFvars_isFvar hopP
  have hfvs_len : fvsP.length = nP := openPisAtFvars_length hopP
  have hxFvs_len : xFvs.length = nF := openPisAtFvars_length hopF
  have hcrest : NativeCtorFlat T crest := by
    refine nativeCtorFlat_of_openPisAtFvars hopF ?_ ?_
    · intro x hx
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
      have hiF : i < nF := hxFvs_len ▸ hi
      have hfi := List.all_eq_true.mp hfields i (List.mem_range.mpr hiF)
      have hget? : xFvs[i]? = some x := by rw [List.getElem?_eq_getElem hi, hget]
      rw [hget?] at hfi
      cases hk : ks.getD i .ordinary with
      | ordinary =>
        rw [hk] at hfi
        exact nativeDomFlat_of_exprMemberFree (exprMemberFree_of_constsResolveShallow hnone hfi)
      | recursive =>
        rw [hk] at hfi
        simp only [Bool.and_eq_true, beq_iff_eq] at hfi
        have hhd := nativeHead_args_free hnone hfvs_is hfi.1.1.1.1.1 hfi.1.1.1.1.2 hfi.1.1.2
        cases hty : x.fvarTypeD with
        | forallE _ _ _ =>
          rw [hty] at hhd; obtain ⟨_, hfn, _⟩ := hhd; simp [Expr.getAppFn] at hfn
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ =>
          rw [hty] at hhd; exact Or.inr hhd
      | reflexive =>
        rw [hk] at hfi; dsimp only at hfi
        cases hopA : openPisAtFvars (x.fvarTypeD.piBinders).1.length x.fvarTypeD (nP + i) with
        | none => rw [hopA] at hfi; cases hfi
        | some pA =>
          rw [hopA] at hfi; dsimp only at hfi
          simp only [Bool.and_eq_true, beq_iff_eq] at hfi
          refine nativeDomFlat_of_openPisAtFvars hopA ?_ ?_
          · intro a ha
            exact exprMemberFree_of_constsResolveShallow hnone
              (List.all_eq_true.mp hfi.1.1.1.1.1.1.2 a ha)
          · have hhd := nativeHead_args_free hnone hfvs_is
              hfi.1.1.1.1.1.2 hfi.1.1.1.1.2 hfi.1.1.2
            cases hres : pA.2 with
            | forallE _ _ _ =>
              rw [hres] at hhd; obtain ⟨_, hfn, _⟩ := hhd; simp [Expr.getAppFn] at hfn
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ =>
              rw [hres] at hhd; exact Or.inr hhd
      | negative => rw [hk] at hfi; cases hfi
      | unsupported => rw [hk] at hfi; cases hfi
    · have hres_free := nativeHead_args_free hnone hfvs_is
        (e := Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs))
        (by rw [Ix.Kernel.Expr.getAppFn_mkAppN]; rfl)
        (by
          rw [Ix.Kernel.Expr.getAppArgs_mkAppN]
          change (List.take nP ([] ++ (fvsP ++ idxArgs))) = fvsP
          rw [List.nil_append, List.take_append_of_le_length (le_of_eq hfvs_len.symm),
            List.take_of_length_le (le_of_eq hfvs_len)])
        hresDrop
      cases hmk : Expr.mkAppN (.const T (lps.map .param)) (fvsP ++ idxArgs) with
      | forallE _ _ _ =>
        rw [hmk] at hres_free; obtain ⟨_, hfn, _⟩ := hres_free; simp [Expr.getAppFn] at hfn
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hmk] at hres_free; exact hres_free
  intro pbs body hst
  exact nativeCtorFlat_of_stripPis_openPisAtFvars hopP hst hcrest

/-! ## Stored Modeled-Block Certificate (`ModeledBlockCert`) -/

/-- Replace the `nP` loose parameter bvars `[c, c + nP)` in `e` with placeholder free variables
`.fvar 0 (.sort .zero) .. .fvar (nP - 1) (.sort .zero)`, matching `NestedWalkBridge.substBVarsNb`. -/
def substBVarsPh (nP : Nat) : Nat → Expr .anon → Expr .anon
  | c, .bvar j =>
    if c ≤ j ∧ j < c + nP then .fvar (c + nP - 1 - j) (.sort .zero) else .bvar j
  | _, .fvar i ty => .fvar i ty
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | c, .app f a => .app (substBVarsPh nP c f) (substBVarsPh nP c a)
  | c, .lam ty b m => .lam (substBVarsPh nP c ty) (substBVarsPh nP (c + 1) b) m
  | c, .forallE ty b m => .forallE (substBVarsPh nP c ty) (substBVarsPh nP (c + 1) b) m
  | c, .letE ty v b l =>
    .letE (substBVarsPh nP c ty) (substBVarsPh nP c v) (substBVarsPh nP (c + 1) b) l
  | _, .lit l => .lit l
  | c, .proj s i e => .proj s i (substBVarsPh nP c e)

/-- Descending bound-variable list `[.bvar (top - 1), …, .bvar (top - n)]`, matching
`Decl.bvarsDesc`. -/
def certBvarsDesc {md : Mode} : Nat → Nat → List (Expr md)
  | _, 0 => []
  | top, n + 1 => .bvar (top - 1) :: certBvarsDesc (top - 1) n

/-- Concrete hole-substitution counterpart of `Decl.substHolesConcrete` for carried positivity
certificates. -/
def certSubstHoles {md : Mode} (nP hi : Nat) (targets : List (Expr md)) (loc : Nat) :
    Nat → Expr md → Expr md
  | _, .bvar i => .bvar i
  | k, .fvar idx ty =>
    if idx < nP then .bvar (k + loc + (nP - 1 - idx))
    else if idx < hi then (targets.getD (idx - nP) (.sort .zero)).liftLooseBVars (k + loc) 0
    else if idx < hi + loc then .bvar (k + (hi + loc - 1 - idx))
    else .fvar idx ty
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | _, .lit l => .lit l
  | k, .app f a =>
    .app (certSubstHoles nP hi targets loc k f) (certSubstHoles nP hi targets loc k a)
  | k, .lam t b m =>
    .lam (certSubstHoles nP hi targets loc k t) (certSubstHoles nP hi targets loc (k + 1) b) m
  | k, .forallE t b m =>
    .forallE (certSubstHoles nP hi targets loc k t) (certSubstHoles nP hi targets loc (k + 1) b) m
  | k, .letE t v b l =>
    .letE (certSubstHoles nP hi targets loc k t) (certSubstHoles nP hi targets loc k v)
      (certSubstHoles nP hi targets loc (k + 1) b) l
  | k, .proj s i e => .proj s i (certSubstHoles nP hi targets loc k e)

/-- Concrete targets for root block holes `m < memberNames.length`, matching `Decl.rootHoleTargets`. -/
def certRootHoleTargets {md : Mode} (memberNames : List (Key md)) (us : List Level) (nP : Nat) :
    List (Expr md) :=
  (List.range memberNames.length).map fun m =>
    Expr.mkAppN (.const (memberNames.getD m default) us) (certBvarsDesc nP nP)

/-- Concrete targets pushed when entering a nested container group `grpNames` at `(us, pArgs)` from
a base hole context `(nP, baseHi, baseTargets)`, matching `Decl.contHoleTargets`. -/
def certContHoleTargets {md : Mode} (nP baseHi : Nat) (baseTargets : List (Expr md))
    (grpNames : List (Key md)) (us : List Level) (pArgs : List (Expr md)) :
    List (Expr md) :=
  let concArgs := pArgs.map (certSubstHoles nP baseHi baseTargets 0 0)
  (List.range grpNames.length).map fun c =>
    Expr.mkAppN (.const (grpNames.getD c default) us) concArgs

/-- Store-level `whnfTele` goal carried on each field of a certified modeled block's positivity
derivation, linking Pass-3/4 concrete-target `whnf_tele` normal forms to `FamilyRecon.whnfTele`. -/
def CertWsGoal (t : Ix.Kernel.RoleTable) (E : Ixon.Env) (dom_conc ws : Expr .anon) : Prop :=
  ∃ a, ∀ f n, a ≤ f → a ≤ n →
    Binding.FamilyRecon.whnfTele (Binding.FamilyRecon.ReconView.ofStore t E) f n dom_conc = some ws

section CertPosDefs
variable {md : Mode}

mutual

/-- Positivity field derivation carrying `WsGoal` concrete-target agreement on every nested
container constructor field, over `Ix.Kernel.Model.Uniform.PosCtx`. -/
inductive CertPosFieldD (J : Ix.Kernel.Model.Uniform.JudgementsW md)
    (WsGoal : Expr md → Expr md → Prop) (env : Env md) (rootTargets : List (Expr md)) :
    Ix.Kernel.Model.Uniform.PosCtx md → List (Expr md) → Nat → Expr md → Expr md → Prop where
  | constSelf {ctx : Ix.Kernel.Model.Uniform.PosCtx md} {targets : List (Expr md)}
      {dep : Nat} {e : Expr md} :
      Ix.Kernel.Model.Uniform.exprMemberFree ctx.names e = true →
      Ix.Kernel.Model.Uniform.exprNoFvarIn ctx.nP ctx.hi e = true →
      CertPosFieldD J WsGoal env rootTargets ctx targets dep e e
  | const {ctx : Ix.Kernel.Model.Uniform.PosCtx md} {targets : List (Expr md)}
      {dep : Nat} {e w : Expr md} :
      J.whnf env dep e w →
      Ix.Kernel.Model.Uniform.exprMemberFree ctx.names w = true →
      Ix.Kernel.Model.Uniform.exprNoFvarIn ctx.nP ctx.hi w = true →
      CertPosFieldD J WsGoal env rootTargets ctx targets dep e w
  | pi {ctx : Ix.Kernel.Model.Uniform.PosCtx md} {targets : List (Expr md)}
      {dep : Nat} {e d b bNf : Expr md} {bm : Ix.Kernel.BinderMeta} :
      J.whnf env dep e (.forallE d b bm) →
      Ix.Kernel.Model.Uniform.exprMemberFree ctx.names d = true →
      Ix.Kernel.Model.Uniform.exprNoFvarIn ctx.nP ctx.hi d = true →
      CertPosFieldD J WsGoal env rootTargets ctx targets (dep + 1)
        (b.instantiate1 (.fvar dep d)) bNf →
      CertPosFieldD J WsGoal env rootTargets ctx targets dep e
        (.forallE d (bNf.abstract1 dep) bm)
  | hole {ctx : Ix.Kernel.Model.Uniform.PosCtx md} {targets : List (Expr md)}
      {dep m : Nat} {e hty : Expr md} {args : List (Expr md)} :
      J.whnf env dep e (Expr.mkAppN (.fvar (ctx.nP + m) hty) args) →
      m < ctx.totalHoles →
      args.length = ctx.holeAr m →
      (∀ a ∈ args, Ix.Kernel.Model.Uniform.exprMemberFree ctx.names a = true ∧
        Ix.Kernel.Model.Uniform.exprNoFvarIn ctx.nP ctx.hi a = true) →
      CertPosFieldD J WsGoal env rootTargets ctx targets dep e
        (Expr.mkAppN (.fvar (ctx.nP + m) hty) args)
  | cont {ctx ctxBase : Ix.Kernel.Model.Uniform.PosCtx md} {targets baseTargets : List (Expr md)}
      {dep : Nat} {e : Expr md} {C : Key md}
      {cvC : ConstantVal md} {capsC : IndCaps md}
      {us : List Level} {pArgs iArgs : List (Expr md)}
      {bs : Level} {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)} :
      ((ctxBase = ctx ∧ baseTargets = targets) ∨
        (ctxBase = ctx.resetCont ∧ baseTargets = rootTargets)) →
      J.whnf env dep e (Expr.mkAppN (.const C us) (pArgs ++ iArgs)) →
      env.find? C = some (.indInfo cvC capsC) →
      C ≠ Ix.Kernel.quotName →
      ctx.names.contains C = false →
      capsC.all ≠ [] →
      us.length = cvC.levelParams.length →
      pArgs.length = capsC.nparams →
      (∀ d ∈ pArgs, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow ctxBase.hi ∧
        Ix.Kernel.Model.Uniform.exprMemberFree ctx.names d = true) →
      (∀ a ∈ iArgs, Ix.Kernel.Model.Uniform.exprMemberFree ctx.names a = true ∧
        Ix.Kernel.Model.Uniform.exprNoFvarIn ctx.nP ctx.hi a = true) →
      ctx.sort = some bs →
      grpNames.Nodup →
      (∀ x, x ∈ grpNames ↔ x ∈ capsC.all) →
      cIdxs.length = grpNames.length →
      instTys.length = grpNames.length →
      (∃ cC, cC < grpNames.length ∧ grpNames.getD cC default = C ∧ iArgs.length = cIdxs.getD cC 0) →
      (∃ tyF, J.infer env ctxBase.hi (Expr.mkAppN (.const (grpNames.getD 0 default) us) pArgs) tyF) →
      (∀ c, c < grpNames.length →
        CertPosContMem J WsGoal env rootTargets ctx ctxBase baseTargets
          cvC.levelParams capsC.nparams us pArgs bs grpNames cIdxs instTys c) →
      CertPosFieldD J WsGoal env rootTargets ctx targets dep e
        (Expr.mkAppN (.const C us) (pArgs ++ iArgs))

/-- Per-member container witness inside `CertPosFieldD.cont` and `ModeledBlockCertData.aux_pos`. -/
inductive CertPosContMem (J : Ix.Kernel.Model.Uniform.JudgementsW md)
    (WsGoal : Expr md → Expr md → Prop) (env : Env md) (rootTargets : List (Expr md)) :
    Ix.Kernel.Model.Uniform.PosCtx md → Ix.Kernel.Model.Uniform.PosCtx md → List (Expr md) →
    List LevelParam → Nat → List Level → List (Expr md) →
    Level → List (Key md) → List Nat → List (Expr md) → Nat → Prop where
  | mk {ctx ctxBase : Ix.Kernel.Model.Uniform.PosCtx md} {baseTargets : List (Expr md)}
      {lpsC : List LevelParam} {nPc : Nat}
      {us : List Level} {pArgs : List (Expr md)} {bs sM : Level}
      {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
      {c : Nat} {cvCm : ConstantVal md} {capsCm : IndCaps md}
      {ibs : List (Expr md × Ix.Kernel.BinderMeta)}
      {ctors : List (ConstantVal md × Nat)} :
      env.find? (grpNames.getD c default) = some (.indInfo cvCm capsCm) →
      cvCm.levelParams = lpsC →
      Ix.Kernel.Model.Uniform.uInstPisWith pArgs (cvCm.type.instantiateLevelParams lpsC us) =
        some (instTys.getD c default) →
      (instTys.getD c default).stripPis (cIdxs.getD c 0) = some (ibs, .sort sM) →
      (∀ φ : LevelParam → Nat, Level.eval φ sM = Level.eval φ bs) →
      (∀ b ∈ ibs, Ix.Kernel.Model.Uniform.exprNoFvarIn ctx.nP ctxBase.hi b.1 = true) →
      ctors.length = capsCm.ctors.length →
      (∀ j (hj : j < ctors.length),
        CertPosContCtor J WsGoal env rootTargets ctxBase baseTargets nPc us pArgs
          grpNames cIdxs instTys c (capsCm.ctors.getD j default) ctors[j].1 ctors[j].2) →
      CertPosContMem J WsGoal env rootTargets ctx ctxBase baseTargets
        lpsC nPc us pArgs bs grpNames cIdxs instTys c

/-- Per-constructor container witness inside `CertPosContMem`. -/
inductive CertPosContCtor (J : Ix.Kernel.Model.Uniform.JudgementsW md)
    (WsGoal : Expr md → Expr md → Prop) (env : Env md) (rootTargets : List (Expr md)) :
    Ix.Kernel.Model.Uniform.PosCtx md → List (Expr md) → Nat → List Level → List (Expr md) →
    List (Key md) → List Nat → List (Expr md) →
    Nat → Key md → ConstantVal md → Nat → Prop where
  | mk {ctxBase : Ix.Kernel.Model.Uniform.PosCtx md} {baseTargets : List (Expr md)}
      {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
      {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
      {c : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
      {instCur ty_cj : Expr md} {s_cj : Level}
      {ords : List Bool} {nfs resArgs : List (Expr md)} :
      env.find? ctorKey = some (.ctorInfo cvCj nPc nFj) →
      Ix.Kernel.Model.Uniform.uNestCrest grpNames us pArgs
        ((List.range grpNames.length).map fun c' =>
          .fvar (ctxBase.hi + c') (instTys.getD c' default))
        (cvCj.type.instantiateLevelParams cvCj.levelParams us) = some instCur →
      J.infer env (ctxBase.hi + grpNames.length) instCur ty_cj →
      J.sort env (ctxBase.hi + grpNames.length) ty_cj s_cj →
      CertPosTeleD J WsGoal env rootTargets (ctxBase.pushCont cIdxs)
        (baseTargets ++ certContHoleTargets ctxBase.nP ctxBase.hi baseTargets grpNames us pArgs)
        (ctxBase.hi + grpNames.length) nFj 0 instCur ords nfs (ctxBase.totalHoles + c) resArgs →
      CertPosContCtor J WsGoal env rootTargets ctxBase baseTargets nPc us pArgs
        grpNames cIdxs instTys c ctorKey cvCj nFj

/-- Positivity telescope derivation carrying `WsGoal` concrete-target agreement on every field. -/
inductive CertPosTeleD (J : Ix.Kernel.Model.Uniform.JudgementsW md)
    (WsGoal : Expr md → Expr md → Prop) (env : Env md) (rootTargets : List (Expr md)) :
    Ix.Kernel.Model.Uniform.PosCtx md → List (Expr md) → Nat → Nat → Nat → Expr md →
    List Bool → List (Expr md) → Nat → List (Expr md) → Prop where
  | nil {ctx : Ix.Kernel.Model.Uniform.PosCtx md} {targets : List (Expr md)} {base j m : Nat}
      {hty : Expr md} {resArgs : List (Expr md)} :
      m < ctx.totalHoles →
      resArgs.length = ctx.holeAr m →
      (∀ a ∈ resArgs, Ix.Kernel.Model.Uniform.exprMemberFree ctx.names a = true ∧
        Ix.Kernel.Model.Uniform.exprNoFvarIn ctx.nP ctx.hi a = true) →
      CertPosTeleD J WsGoal env rootTargets ctx targets base 0 j
        (Expr.mkAppN (.fvar (ctx.nP + m) hty) resArgs) [] [] m resArgs
  | cons {ctx : Ix.Kernel.Model.Uniform.PosCtx md} {targets : List (Expr md)} {base nF j m : Nat}
      {dom body domNf : Expr md} {mb : Ix.Kernel.BinderMeta}
      {ord : Bool} {ords : List Bool} {restNfs resArgs : List (Expr md)} :
      CertPosFieldD J WsGoal env rootTargets ctx targets (base + j) dom domNf →
      (ord = true → Ix.Kernel.Model.Uniform.exprNoFvarIn ctx.nP ctx.hi domNf = true) →
      (ord = false → body.looseBVarsBounded 0 = true ∧
        ∀ nf ∈ restNfs, Ix.Kernel.Model.Uniform.exprNoFvarIn (base + j) (base + j + 1) nf = true) →
      ((ord = true ∧ Ix.Kernel.Model.Uniform.exprMemberFree ctx.names dom = true ∧
        Ix.Kernel.Model.Uniform.exprNoFvarIn ctx.nP ctx.hi dom = true) ∨
        ∃ dom_conc ws : Expr md,
          Ix.Kernel.Model.Uniform.ExprEqPW
            (certSubstHoles ctx.nP ctx.hi targets (base + j - ctx.hi) 0 dom) dom_conc ∧
          WsGoal dom_conc ws ∧
          Ix.Kernel.Model.Uniform.ExprEqPW
            (certSubstHoles ctx.nP ctx.hi targets (base + j - ctx.hi) 0 domNf) ws) →
      CertPosTeleD J WsGoal env rootTargets ctx targets base nF (j + 1)
        (body.instantiate1 (.fvar (base + j) dom)) ords restNfs m resArgs →
      CertPosTeleD J WsGoal env rootTargets ctx targets base (nF + 1) j
        (.forallE dom body mb) (ord :: ords) (domNf :: restNfs) m resArgs

end

mutual

/-- Environment weakening for `CertPosFieldD`. -/
theorem CertPosFieldD.weaken {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    (hW : Ix.Kernel.Model.Uniform.JudgementsWWeaken J)
    {WsGoal : Expr md → Expr md → Prop} {env env₂ : Env md} (hext : EnvExt env env₂)
    {rootTargets targets : List (Expr md)} {ctx : Ix.Kernel.Model.Uniform.PosCtx md}
    {dep : Nat} {e nf : Expr md}
    (h : CertPosFieldD J WsGoal env rootTargets ctx targets dep e nf) :
    CertPosFieldD J WsGoal env₂ rootTargets ctx targets dep e nf :=
  match h with
  | .constSelf hmf hnf => .constSelf hmf hnf
  | .const hw hmf hnf => .const (hW.whnf hext hw) hmf hnf
  | .pi hw hmf hnf hb => .pi (hW.whnf hext hw) hmf hnf (hb.weaken hW hext)
  | .hole hw hm hlen hargs => .hole (hW.whnf hext hw) hm hlen hargs
  | .cont hbase hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF hrec =>
    .cont hbase (hW.whnf hext hw) (hext.find hf) hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr
      (let ⟨tyF, h'⟩ := hinfF; ⟨tyF, hW.infer hext h'⟩)
      fun c hc => (hrec c hc).weaken hW hext

/-- Environment weakening for `CertPosContMem`. -/
theorem CertPosContMem.weaken {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    (hW : Ix.Kernel.Model.Uniform.JudgementsWWeaken J)
    {WsGoal : Expr md → Expr md → Prop} {env env₂ : Env md} (hext : EnvExt env env₂)
    {rootTargets baseTargets : List (Expr md)} {ctx ctxBase : Ix.Kernel.Model.Uniform.PosCtx md}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)} {bs : Level}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)} {c : Nat}
    (h : CertPosContMem J WsGoal env rootTargets ctx ctxBase baseTargets
      lpsC nPc us pArgs bs grpNames cIdxs instTys c) :
    CertPosContMem J WsGoal env₂ rootTargets ctx ctxBase baseTargets
      lpsC nPc us pArgs bs grpNames cIdxs instTys c :=
  match h with
  | .mk hf hlps hinst hst hev hno hclen hctors =>
    .mk (hext.find hf) hlps hinst hst hev hno hclen fun j hj => (hctors j hj).weaken hW hext

/-- Environment weakening for `CertPosContCtor`. -/
theorem CertPosContCtor.weaken {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    (hW : Ix.Kernel.Model.Uniform.JudgementsWWeaken J)
    {WsGoal : Expr md → Expr md → Prop} {env env₂ : Env md} (hext : EnvExt env env₂)
    {rootTargets baseTargets : List (Expr md)} {ctxBase : Ix.Kernel.Model.Uniform.PosCtx md}
    {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {c : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
    (h : CertPosContCtor J WsGoal env rootTargets ctxBase baseTargets
      nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj) :
    CertPosContCtor J WsGoal env₂ rootTargets ctxBase baseTargets
      nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj :=
  match h with
  | .mk hf hcr hinf hsort htele =>
    .mk (hext.find hf) hcr (hW.infer hext hinf) (hW.sort hext hsort) (htele.weaken hW hext)

/-- Environment weakening for `CertPosTeleD`. -/
theorem CertPosTeleD.weaken {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    (hW : Ix.Kernel.Model.Uniform.JudgementsWWeaken J)
    {WsGoal : Expr md → Expr md → Prop} {env env₂ : Env md} (hext : EnvExt env env₂)
    {rootTargets targets : List (Expr md)} {ctx : Ix.Kernel.Model.Uniform.PosCtx md}
    {base nF j m : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    (h : CertPosTeleD J WsGoal env rootTargets ctx targets base nF j cur ords nfs m resArgs) :
    CertPosTeleD J WsGoal env₂ rootTargets ctx targets base nF j cur ords nfs m resArgs :=
  match h with
  | .nil hm hlen hargs => .nil hm hlen hargs
  | .cons hfd hord hnu hws hrest =>
    .cons (hfd.weaken hW hext) hord hnu hws (hrest.weaken hW hext)

end

mutual

/-- Covariant transport of `CertPosFieldD` along a weakening `Ws₁ → Ws₂` of the `WsGoal` predicate. -/
theorem CertPosFieldD.mapWs {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    {Ws₁ Ws₂ : Expr md → Expr md → Prop} (hWs : ∀ d w, Ws₁ d w → Ws₂ d w)
    {env : Env md} {rootTargets targets : List (Expr md)} {ctx : Ix.Kernel.Model.Uniform.PosCtx md}
    {dep : Nat} {e nf : Expr md}
    (h : CertPosFieldD J Ws₁ env rootTargets ctx targets dep e nf) :
    CertPosFieldD J Ws₂ env rootTargets ctx targets dep e nf :=
  match h with
  | .constSelf hmf hnf => .constSelf hmf hnf
  | .const hw hmf hnf => .const hw hmf hnf
  | .pi hw hmf hnf hb => .pi hw hmf hnf (hb.mapWs hWs)
  | .hole hw hm hlen hargs => .hole hw hm hlen hargs
  | .cont hbase hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF hrec =>
    .cont hbase hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF
      fun c hc => (hrec c hc).mapWs hWs

/-- Covariant transport of `CertPosContMem` along `Ws₁ → Ws₂`. -/
theorem CertPosContMem.mapWs {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    {Ws₁ Ws₂ : Expr md → Expr md → Prop} (hWs : ∀ d w, Ws₁ d w → Ws₂ d w)
    {env : Env md} {rootTargets baseTargets : List (Expr md)}
    {ctx ctxBase : Ix.Kernel.Model.Uniform.PosCtx md}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)} {bs : Level}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)} {c : Nat}
    (h : CertPosContMem J Ws₁ env rootTargets ctx ctxBase baseTargets
      lpsC nPc us pArgs bs grpNames cIdxs instTys c) :
    CertPosContMem J Ws₂ env rootTargets ctx ctxBase baseTargets
      lpsC nPc us pArgs bs grpNames cIdxs instTys c :=
  match h with
  | .mk hf hlps hinst hst hev hno hclen hctors =>
    .mk hf hlps hinst hst hev hno hclen fun j hj => (hctors j hj).mapWs hWs

/-- Covariant transport of `CertPosContCtor` along `Ws₁ → Ws₂`. -/
theorem CertPosContCtor.mapWs {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    {Ws₁ Ws₂ : Expr md → Expr md → Prop} (hWs : ∀ d w, Ws₁ d w → Ws₂ d w)
    {env : Env md} {rootTargets baseTargets : List (Expr md)}
    {ctxBase : Ix.Kernel.Model.Uniform.PosCtx md}
    {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {c : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
    (h : CertPosContCtor J Ws₁ env rootTargets ctxBase baseTargets
      nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj) :
    CertPosContCtor J Ws₂ env rootTargets ctxBase baseTargets
      nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj :=
  match h with
  | .mk hf hcr hinf hsort htele => .mk hf hcr hinf hsort (htele.mapWs hWs)

/-- Covariant transport of `CertPosTeleD` along `Ws₁ → Ws₂`. -/
theorem CertPosTeleD.mapWs {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    {Ws₁ Ws₂ : Expr md → Expr md → Prop} (hWs : ∀ d w, Ws₁ d w → Ws₂ d w)
    {env : Env md} {rootTargets targets : List (Expr md)} {ctx : Ix.Kernel.Model.Uniform.PosCtx md}
    {base nF j m : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    (h : CertPosTeleD J Ws₁ env rootTargets ctx targets base nF j cur ords nfs m resArgs) :
    CertPosTeleD J Ws₂ env rootTargets ctx targets base nF j cur ords nfs m resArgs :=
  match h with
  | .nil hm hlen hargs => .nil hm hlen hargs
  | .cons hfd hord hnu hws hrest =>
    .cons (hfd.mapWs hWs) hord hnu
      (hws.imp id fun ⟨dc, ws, h1, h2, h3⟩ => ⟨dc, ws, h1, hWs dc ws h2, h3⟩)
      (hrest.mapWs hWs)

end

mutual

/-- Forget `WsGoal` annotations to recover `PosFieldD`. -/
theorem CertPosFieldD.toPosFieldD {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md}
    {rootTargets targets : List (Expr md)} {ctx : Ix.Kernel.Model.Uniform.PosCtx md}
    {dep : Nat} {e nf : Expr md}
    (h : CertPosFieldD J WsGoal env rootTargets ctx targets dep e nf) :
    Ix.Kernel.Model.Uniform.PosFieldD J env ctx dep e nf :=
  match h with
  | .constSelf hmf hnf => .constSelf hmf hnf
  | .const hw hmf hnf => .const hw hmf hnf
  | .pi hw hmf hnf hb => .pi hw hmf hnf hb.toPosFieldD
  | .hole hw hm hlen hargs => .hole hw hm hlen hargs
  | .cont hbase hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF hrec =>
    .cont (hbase.imp (·.1) (·.1)) hw hf hnq hnm hne hlu hlp hp hi hsort hnd hiff hcl hil hiAr hinfF
      fun c hc => (hrec c hc).toPosContMem

/-- Forget `WsGoal` annotations to recover `PosContMem`. -/
theorem CertPosContMem.toPosContMem {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md}
    {rootTargets baseTargets : List (Expr md)} {ctx ctxBase : Ix.Kernel.Model.Uniform.PosCtx md}
    {lpsC : List LevelParam} {nPc : Nat} {us : List Level} {pArgs : List (Expr md)} {bs : Level}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)} {c : Nat}
    (h : CertPosContMem J WsGoal env rootTargets ctx ctxBase baseTargets
      lpsC nPc us pArgs bs grpNames cIdxs instTys c) :
    Ix.Kernel.Model.Uniform.PosContMem J env ctx ctxBase lpsC nPc us pArgs bs grpNames cIdxs instTys c :=
  match h with
  | .mk hf hlps hinst hst hev hno hclen hctors =>
    .mk hf hlps hinst hst hev hno hclen fun j hj => (hctors j hj).toPosContCtor

/-- Forget `WsGoal` annotations to recover `PosContCtor`. -/
theorem CertPosContCtor.toPosContCtor {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md}
    {rootTargets baseTargets : List (Expr md)} {ctxBase : Ix.Kernel.Model.Uniform.PosCtx md}
    {nPc : Nat} {us : List Level} {pArgs : List (Expr md)}
    {grpNames : List (Key md)} {cIdxs : List Nat} {instTys : List (Expr md)}
    {c : Nat} {ctorKey : Key md} {cvCj : ConstantVal md} {nFj : Nat}
    (h : CertPosContCtor J WsGoal env rootTargets ctxBase baseTargets
      nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj) :
    Ix.Kernel.Model.Uniform.PosContCtor J env ctxBase nPc us pArgs grpNames cIdxs instTys c ctorKey cvCj nFj :=
  match h with
  | .mk hf hcr hinf hsort htele => .mk hf hcr hinf hsort htele.toPosTeleD

/-- Forget `WsGoal` annotations to recover `PosTeleD`. -/
theorem CertPosTeleD.toPosTeleD {J : Ix.Kernel.Model.Uniform.JudgementsW md}
    {WsGoal : Expr md → Expr md → Prop} {env : Env md}
    {rootTargets targets : List (Expr md)} {ctx : Ix.Kernel.Model.Uniform.PosCtx md}
    {base nF j m : Nat} {cur : Expr md} {ords : List Bool} {nfs resArgs : List (Expr md)}
    (h : CertPosTeleD J WsGoal env rootTargets ctx targets base nF j cur ords nfs m resArgs) :
    Ix.Kernel.Model.Uniform.PosTeleD J env ctx base nF j cur ords nfs m resArgs :=
  match h with
  | .nil hm hlen hargs => .nil hm hlen hargs
  | .cons hfd hord hnu _ hrest =>
    .cons hfd.toPosFieldD hord (fun h => (hnu h).2) hrest.toPosTeleD

end

end CertPosDefs

/-- Data witness captured at modeled inductive block install time and carried along `EnvExt`
so later modeled recursor blocks (`ModeledRecsStep`) can discharge `UniformRecsProof`
(`member_syn_ok`, `RecRootCtorWalkJ`, `aux_seeds`, `elim_ok`) without re-running Pass 3/4 in a
non-fresh `env`. -/
structure ModeledBlockCertData (t : Ix.Kernel.RoleTable) (E : Ixon.Env) (env : Env .anon)
    (B : _root_.Address) (ms : Array Ixon.MutConst) : Type where
  nP : Nat
  bnl : Nat
  resSort : Level
  nIdxs : List Nat
  fvsP : List (Expr .anon)
  holes0 : List (Expr .anon)
  derivedF : List Binding.FamilyFlat.FlatEntry
  ms_pos : 0 < ms.size
  nIdxs_len : nIdxs.length = ms.size
  ms_indc : ∀ i < ms.size, ∃ ind,
    ms[i]? = some (.indc ind) ∧
    ind.params.toNat = nP ∧ ind.lvls.toNat = bnl ∧
    nIdxs[i]? = some ind.indices.toNat
  fvsP_len : fvsP.length = nP
  fvsP_open : ∀ cv0 caps0,
    env.find? (Core.keyOf t (Core.iprjAddr B 0)) = some (.indInfo cv0 caps0) →
    ∃ rest0, openPisAtFvars nP cv0.type 0 = some (fvsP, rest0)
  holes0_len : holes0.length = ms.size
  member_syn : ∀ m < ms.size, ∃ cvM capsM bs s instM,
    env.find? (Core.keyOf t (Core.iprjAddr B m)) = some (.indInfo cvM capsM) ∧
    Core.keyOf t (Core.iprjAddr B m) ≠ Ix.Kernel.quotName ∧
    cvM.type.stripPis (nP + nIdxs.getD m 0) = some (bs, .sort s) ∧
    (∀ φ : LevelParam → Nat, Level.eval φ s = Level.eval φ resSort) ∧
    Ix.Kernel.Model.Uniform.uInstPisWith fvsP cvM.type = some instM ∧
    holes0[m]? = some (.fvar (nP + m) instM)
  derived_eq : ∃ n,
    Binding.FamilyFlat.derivedFlatAt (Binding.FamilyFlat.FlatView.ofStore t E) B 0 n = some derivedF
  root_pos : ∀ m < ms.size, ∀ ind, ms[m]? = some (.indc ind) → ∀ j < ind.ctors.size,
    let memberNames := (List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)
    let rootCtx : Ix.Kernel.Model.Uniform.PosCtx .anon :=
      ⟨memberNames, nP, nIdxs, [], some resSort⟩
    let rootTargets := certRootHoleTargets memberNames ((List.range bnl).map .param) nP
    ∃ cvC nFj openedCur tyC sC ords domNfs resArgs,
      env.find? (Core.keyOf t (Core.cprjAddr B m j)) = some (.ctorInfo cvC nP nFj) ∧
      Ix.Kernel.Model.Uniform.uNestCrest memberNames ((List.range bnl).map .param)
        fvsP holes0 cvC.type = some openedCur ∧
      Ix.Kernel.Model.Uniform.rulesJW.infer env rootCtx.hi openedCur tyC ∧
      Ix.Kernel.Model.Uniform.rulesJW.sort env rootCtx.hi tyC sC ∧
      CertPosTeleD Decl.rulesJWFramed (CertWsGoal t E) env rootTargets
        rootCtx rootTargets rootCtx.hi nFj 0 openedCur ords domNfs m resArgs
  aux_pos : ∀ eF ∈ derivedF, eF.aux = true →
    ∃ (eSp : List (Expr .anon)) (bCblk : _root_.Address) (aidx : Nat)
      (cvC : ConstantVal .anon) (capsC : IndCaps .anon) (nPc : Nat),
      eSp.length = eF.params.length ∧
      (∀ (p : Nat) (s sF : Expr .anon),
        eSp[p]? = some s → eF.params[p]? = some sF →
        sF.looseBVarsBounded nP = true ∧ sF.hasFvar = false ∧
        s.fvarsBelow nP ∧
        Ix.Kernel.Model.Uniform.ExprEqPW s (substBVarsPh nP 0 sF)) ∧
      env.find? (Core.keyOf t eF.addr) = some (.indInfo cvC capsC) ∧
      Core.keyOf t eF.addr ≠ Ix.Kernel.quotName ∧
      eF.addr = Core.iprjAddr bCblk aidx ∧
      (∃ cmC, recordOf E eF.addr = some cmC ∧
        cmC.info = .iPrj ⟨aidx.toUInt64, bCblk⟩ ∧ aidx < UInt64.size) ∧
      bCblk ≠ B ∧
      eF.levels.length = cvC.levelParams.length ∧
      eSp.length = nPc ∧
      (aidx = 0 →
        let memberNames := (List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)
        let pArgs_abs := eSp.map fun s =>
          Ix.Kernel.Model.Uniform.uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap fvsP holes0)
            (Ix.Kernel.Model.Uniform.uReplaceApps
              (Ix.Kernel.Model.Uniform.uNestCanonSub memberNames ((List.range bnl).map .param) nP)
              0 nP s)
        let rootCtx : Ix.Kernel.Model.Uniform.PosCtx .anon :=
          ⟨memberNames, nP, nIdxs, [], some resSort⟩
        let rootTargets := certRootHoleTargets memberNames ((List.range bnl).map .param) nP
        ∃ (ak : Nat) (cIdxs : List Nat) (instTys : List (Expr .anon)),
          let grpNames := (List.range ak).map fun m => Core.keyOf t (Core.iprjAddr bCblk m)
          0 < ak ∧
          grpNames.Nodup ∧
          capsC.all = grpNames ∧
          capsC.nparams = eSp.length ∧
          cIdxs.length = ak ∧
          instTys.length = ak ∧
          grpNames.getD 0 default = Core.keyOf t eF.addr ∧
          (∀ d ∈ pArgs_abs, d.looseBVarsBounded 0 = true ∧
            d.fvarsBelow (nP + ms.size) ∧
            Ix.Kernel.Model.Uniform.exprMemberFree memberNames d = true) ∧
          (∃ tyF, Ix.Kernel.Model.Uniform.rulesJW.infer env (nP + ms.size)
            (Expr.mkAppN (.const (grpNames.getD 0 default) eF.levels) pArgs_abs) tyF) ∧
          ∀ c < ak, CertPosContMem Decl.rulesJWFramed (CertWsGoal t E) env rootTargets
            rootCtx rootCtx rootTargets (List.range eF.levels.length) pArgs_abs.length eF.levels pArgs_abs
            resSort grpNames cIdxs instTys c)
  before_set : _root_.Address → Prop
  before_disjoint : ∀ m < ms.size, ¬ before_set (Core.iprjAddr B m)
  before_unfold : ∀ (E' : Ixon.Env),
    (∀ y c, recordOf E y = some c → recordOf E' y = some c) →
    (∀ y b, E.blobs.get? y = some b → E'.blobs.get? y = some b) →
    ∀ k us v,
      (∀ a, (Binding.FamilyRecon.ReconView.ofStore t E').addr k = some a → before_set a) →
      (Binding.FamilyRecon.ReconView.ofStore t E').unfold k us = some (some v) →
      Binding.FamilyRecon.RKeysAt (Binding.FamilyRecon.ReconView.ofStore t E') before_set v
  before_root_ctors : ∀ (E' : Ixon.Env),
    (∀ y c, recordOf E y = some c → recordOf E' y = some c) →
    ∀ m < ms.size, ∀ ind, ms[m]? = some (.indc ind) → ∀ j < ind.ctors.size, ∀ cty np,
    (Binding.FamilyRecon.ReconView.ofStore t E').ctor B m j = some (cty, np) →
    ∀ k, Binding.KeyIn k cty →
      k ∉ ((List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)) →
      ∀ a, (Binding.FamilyRecon.ReconView.ofStore t E').addr k = some a → before_set a
  before_aux_params : ∀ eF ∈ derivedF, eF.aux = true → ∀ s ∈ eF.params,
    ∀ k, Binding.KeyIn k s →
      k ∉ ((List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)) →
      ∀ a, Binding.FamilyFlat.keyAddr t k = some a → before_set a
  before_aux_ctors : ∀ (E' : Ixon.Env),
    (∀ y c, recordOf E y = some c → recordOf E' y = some c) →
    (∀ y b, E.blobs.get? y = some b → E'.blobs.get? y = some b) →
    ∀ eF ∈ derivedF, eF.aux = true → ∀ indD,
    (Binding.FamilyRecon.ReconView.ofStore t E').ind eF.addr = some (some indD) →
    ∀ j cty np, j < UInt64.size → (Binding.FamilyRecon.ReconView.ofStore t E').ctor indD.blk indD.idx j = some (cty, np) →
    ∀ k, Binding.KeyIn k cty →
      k ∉ ((List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)) →
      ∀ a, (Binding.FamilyRecon.ReconView.ofStore t E').addr k = some a → before_set a

/-- `ModeledBlockCertData` weakens along any environment extension `EnvExt env env₂`. -/
def ModeledBlockCertData.weaken {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {B : _root_.Address} {ms : Array Ixon.MutConst}
    (h : ModeledBlockCertData t E env B ms) (hext : EnvExt env env₂) :
    ModeledBlockCertData t E env₂ B ms where
  nP := h.nP
  bnl := h.bnl
  resSort := h.resSort
  nIdxs := h.nIdxs
  fvsP := h.fvsP
  holes0 := h.holes0
  derivedF := h.derivedF
  ms_pos := h.ms_pos
  nIdxs_len := h.nIdxs_len
  ms_indc := h.ms_indc
  fvsP_len := h.fvsP_len
  fvsP_open := fun cv0 caps0 hf2 => by
    obtain ⟨cv0', caps0', _, _, _, hf0, -⟩ := h.member_syn 0 h.ms_pos
    have h2 := hext.find hf0
    rw [hf2] at h2
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj h2)
    exact h.fvsP_open cv0 caps0 hf0
  holes0_len := h.holes0_len
  member_syn := fun m hm => by
    obtain ⟨cvM, capsM, bs, s, instM, hfm, hnq, hst, hs, hu, hh⟩ := h.member_syn m hm
    exact ⟨cvM, capsM, bs, s, instM, hext.find hfm, hnq, hst, hs, hu, hh⟩
  derived_eq := h.derived_eq
  root_pos := fun m hm ind hind j hj => by
    obtain ⟨cvC, nFj, openedCur, tyC, sC, ords, domNfs, resArgs, hfc, hcr, hinf, hsort, hpt⟩ :=
      h.root_pos m hm ind hind j hj
    exact ⟨cvC, nFj, openedCur, tyC, sC, ords, domNfs, resArgs, hext.find hfc, hcr,
      Ix.Kernel.Model.Uniform.judgementsWWeaken_rulesJW.infer hext hinf,
      Ix.Kernel.Model.Uniform.judgementsWWeaken_rulesJW.sort hext hsort,
      hpt.weaken Decl.judgementsWWeaken_rulesJWFramed hext⟩
  aux_pos := fun eF heF haux => by
    obtain ⟨eSp, bCblk, aidx, cvC, capsC, nPc, hl, halign, hfc, hnq, haddr, hcmC, hne, hlvl, hspl,
      hhead⟩ := h.aux_pos eF heF haux
    refine ⟨eSp, bCblk, aidx, cvC, capsC, nPc, hl, halign,
      hext.find hfc, hnq, haddr, hcmC, hne, hlvl, hspl, fun ha0 => ?_⟩
    obtain ⟨ak, cIdxs, instTys, hak, hnd, hall, hnp, hcl, htl, hg0, hpa, ⟨tyF, hinf⟩, hcm⟩ := hhead ha0
    exact ⟨ak, cIdxs, instTys, hak, hnd, hall, hnp, hcl, htl, hg0, hpa,
      ⟨tyF, Ix.Kernel.Model.Uniform.judgementsWWeaken_rulesJW.infer hext hinf⟩,
      fun c hc => (hcm c hc).weaken Decl.judgementsWWeaken_rulesJWFramed hext⟩
  before_set := h.before_set
  before_disjoint := h.before_disjoint
  before_unfold := h.before_unfold
  before_root_ctors := h.before_root_ctors
  before_aux_params := h.before_aux_params
  before_aux_ctors := h.before_aux_ctors

/-- Propositional wrapper for `ModeledBlockCertData` carried inside `IndBlockFacts`. -/
def ModeledBlockCert (t : Ix.Kernel.RoleTable) (E : Ixon.Env) (env : Env .anon)
    (B : _root_.Address) (ms : Array Ixon.MutConst) : Prop :=
  Nonempty (ModeledBlockCertData t E env B ms)

/-- `ModeledBlockCert` weakens along any environment extension `EnvExt env env₂`. -/
theorem ModeledBlockCert.weaken {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {B : _root_.Address} {ms : Array Ixon.MutConst}
    (h : ModeledBlockCert t E env B ms) (hext : EnvExt env env₂) :
    ModeledBlockCert t E env₂ B ms :=
  h.elim fun d => ⟨d.weaken hext⟩

/-! ## `IndBlockFacts` -/

/-- Facts about every stored inductive type and constructor in `env`, carried in `FamRegistryWith`
and `FoldClauseWith` so later modeled inductive blocks can discharge `Decl.InstalledContFacts`
and later modeled recursor blocks can discharge `UniformRecsProof`. -/
structure IndBlockFacts (t : Ix.Kernel.RoleTable) (E : Ixon.Env) (env : Env .anon) : Prop where
  /-- Every stored inductive stores positional level parameters `List.range n`. -/
  ind_pos_lps : ∀ {k : Key .anon} {cv : ConstantVal .anon} {caps : IndCaps .anon},
    env.find? k = some (.indInfo cv caps) → cv.levelParams = List.range cv.levelParams.length
  /-- No stored inductive lives at an `.aux` key. -/
  ind_not_aux : ∀ {b : Key .anon} {d : Ix.Kernel.Derived} {cv : ConstantVal .anon}
    {caps : IndCaps .anon}, env.find? (.aux b d) = some (.indInfo cv caps) → False
  /-- Every stored constructor stores positional level parameters `List.range n`. -/
  ctor_pos_lps : ∀ {k : Key .anon} {cv : ConstantVal .anon} {nP nF : Nat},
    env.find? k = some (.ctorInfo cv nP nF) → cv.levelParams = List.range cv.levelParams.length
  /-- Every stored non-basis inductive at an `iPrj` record belongs to a `.muts ms` block stored
  in `E` whose `.indc` entries occupy a prefix `0 ..< ak`, with every member and constructor
  stored in `env`, aligned container metadata (`caps.all`, `caps.nparams`, `caps.ctors`),
  uniform own-level occurrences after stripping `nPc` parameter binders, and either native
  non-nested flatness (`ak = 1`, `NativeCtorFlat`) or a full `ModeledBlockCert`. -/
  nonBasisBlocks : ∀ {a : _root_.Address} {cm : Ixon.Constant} {ip : Ixon.InductiveProj}
    {cv : ConstantVal .anon} {caps : IndCaps .anon},
    env.find? (Core.keyOf t a) = some (.indInfo cv caps) →
    Ix.Kernel.reservedBasisNames.contains (Core.keyOf t a) = false →
    Ix.Cert.recordAt E a = some cm → cm.info = .iPrj ip →
    ∃ (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ak : Nat),
      Ix.Cert.recordAt E ip.block = some cb ∧
      cb.info = .muts ms ∧
      0 < ak ∧ ak ≤ ms.size ∧ ak < 72057594037927936 ∧
      (∀ i < ms.size, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak) ∧
      (∀ i < ak, ∀ ind, ms[i]? = some (.indc ind) →
        (∃ cvM capsM,
          env.find? (Core.keyOf t (Core.iprjAddr ip.block i)) = some (.indInfo cvM capsM) ∧
          capsM.all = ((List.range ak).map fun m => Core.keyOf t (Core.iprjAddr ip.block m)) ∧
          capsM.nparams = ind.params.toNat ∧
          capsM.ctors = ((List.range ind.ctors.size).map fun j => Core.keyOf t (Core.cprjAddr ip.block i j))) ∧
        (∀ j < ind.ctors.size,
          ∃ cvC nPc nFj,
            env.find? (Core.keyOf t (Core.cprjAddr ip.block i j)) = some (.ctorInfo cvC nPc nFj) ∧
            ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
              ConstsAtLevels ((List.range ak).map fun m => Core.keyOf t (Core.iprjAddr ip.block m))
                (cvC.levelParams.map .param) body)) ∧
      ((ak = 1 ∧ ∀ ind0, ms[0]? = some (.indc ind0) → ∀ j < ind0.ctors.size,
          ∀ cvC nPc nFj,
            env.find? (Core.keyOf t (Core.cprjAddr ip.block 0 j)) = some (.ctorInfo cvC nPc nFj) →
            ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
              NativeCtorFlat (Core.keyOf t (Core.iprjAddr ip.block 0)) body) ∨
       (ak = ms.size ∧ ModeledBlockCert t E env ip.block ms))
  /-- For every stored non-basis inductive at an `iPrj` record, whenever its level-and-parameter
  instantiated type strips `k` syntactic `Π`-binders to a sort, the stored former is itself a
  syntactic `(ind.params + ind.indices)`-`Π` telescope ending in a sort and `k = ind.indices`. -/
  ind_former_sort : ∀ {a : _root_.Address} {cm : Ixon.Constant} {ip : Ixon.InductiveProj}
      {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
      {cv : ConstantVal .anon} {caps : IndCaps .anon},
    env.find? (Core.keyOf t a) = some (.indInfo cv caps) →
    Ix.Kernel.reservedBasisNames.contains (Core.keyOf t a) = false →
    Ix.Cert.recordAt E a = some cm → cm.info = .iPrj ip →
    Ix.Cert.recordAt E ip.block = some cb → cb.info = .muts ms →
    ms[ip.idx.toNat]? = some (.indc ind) →
    ∀ us pArgs instTy k ibs sM,
      Ix.Kernel.Model.Uniform.uInstPisWith pArgs (cv.type.instantiateLevelParams cv.levelParams us) =
        some instTy →
      instTy.stripPis k = some (ibs, .sort sM) →
      pArgs.length = ind.params.toNat →
      (∃ bs₀ s₀, cv.type.stripPis (ind.params.toNat + ind.indices.toNat) = some (bs₀, .sort s₀)) ∧
      k = ind.indices.toNat

/-! ## Former sort-arity helpers -/

private theorem stripPis_sort_unique_ibf :
    ∀ {n₁ n₂ : Nat} {e : Expr .anon} {bs₁ bs₂ : List (Expr .anon × Ix.Kernel.BinderMeta)}
      {s₁ s₂ : Level},
      e.stripPis n₁ = some (bs₁, .sort s₁) →
      e.stripPis n₂ = some (bs₂, .sort s₂) →
      n₁ = n₂
  | 0, 0, _, _, _, _, _, _, _ => rfl
  | 0, _ + 1, e, _, _, _, _, h1, h2 => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h1
    cases h1.2; simp [Expr.stripPis] at h2
  | _ + 1, 0, e, _, _, _, _, h1, h2 => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h2
    cases h2.2; simp [Expr.stripPis] at h1
  | n₁ + 1, n₂ + 1, .forallE _ b _, _, _, _, _, h1, h2 => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h1 h2
    obtain ⟨⟨_, _⟩, hb1, heq1⟩ := h1
    obtain ⟨⟨_, _⟩, hb2, heq2⟩ := h2
    cases heq1; cases heq2
    exact congrArg Nat.succ (stripPis_sort_unique_ibf hb1 hb2)
  | _ + 1, _ + 1, .bvar _, _, _, _, _, h1, _ | _ + 1, _ + 1, .fvar _ _, _, _, _, _, h1, _
  | _ + 1, _ + 1, .sort _, _, _, _, _, h1, _ | _ + 1, _ + 1, .const _ _, _, _, _, _, h1, _
  | _ + 1, _ + 1, .app _ _, _, _, _, _, h1, _ | _ + 1, _ + 1, .lam _ _ _, _, _, _, _, h1, _
  | _ + 1, _ + 1, .letE _ _ _ _, _, _, _, _, h1, _ | _ + 1, _ + 1, .lit _, _, _, _, _, h1, _
  | _ + 1, _ + 1, .proj _ _ _, _, _, _, _, h1, _ => by simp [Expr.stripPis] at h1

private theorem stripPis_instantiate1_sort_ibf (a : Expr .anon) :
    ∀ {n : Nat} {e : Expr .anon} (c : Nat) {bs : List (Expr .anon × Ix.Kernel.BinderMeta)} {s : Level},
      e.stripPis n = some (bs, .sort s) →
      ∃ bs', (e.instantiate1 a c).stripPis n = some (bs', .sort s)
  | 0, e, _, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    cases h.2; exact ⟨[], rfl⟩
  | n + 1, .forallE t b m, c, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, r₁⟩, hb, heq⟩ := h
    cases heq
    obtain ⟨bs', hb'⟩ := stripPis_instantiate1_sort_ibf a (c + 1) hb
    exact ⟨(t.instantiate1 a c, m) :: bs', by simp [Expr.instantiate1, Expr.stripPis, hb']⟩
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem stripPis_instLP_sort_ibf (lps : List Ix.Kernel.LevelParam) (us : List Level) :
    ∀ {n : Nat} {e : Expr .anon} {bs : List (Expr .anon × Ix.Kernel.BinderMeta)} {s : Level},
      e.stripPis n = some (bs, .sort s) →
      ∃ bs', (e.instantiateLevelParams lps us).stripPis n = some (bs', .sort (Level.subst lps us s))
  | 0, e, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    cases h.2; exact ⟨[], rfl⟩
  | n + 1, .forallE t b m, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, r₁⟩, hb, heq⟩ := h
    cases heq
    obtain ⟨bs', hb'⟩ := stripPis_instLP_sort_ibf lps us hb
    exact ⟨(t.instantiateLevelParams lps us, { m with pw := Level.substPW lps us m.pw }) :: bs',
      by simp [Expr.instantiateLevelParams, Expr.stripPis, hb']⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem stripPis_uInstPisWith_sort_ibf :
    ∀ {args : List (Expr .anon)} {k : Nat} {e inst : Expr .anon}
      {bs : List (Expr .anon × Ix.Kernel.BinderMeta)} {s : Level},
      e.stripPis (args.length + k) = some (bs, .sort s) →
      Ix.Kernel.Model.Uniform.uInstPisWith args e = some inst →
      ∃ ibs', inst.stripPis k = some (ibs', .sort s)
  | [], _, _, _, bs, _, hst, hu => by
    cases hu; exact ⟨bs, by simpa using hst⟩
  | a :: rest, k, .forallE _ b _, inst, _, _, hst, hu => by
    simp only [List.length_cons, Nat.succ_add, Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs₁, r₁⟩, hb, heq⟩ := hst
    cases heq
    obtain ⟨bs', hb'⟩ := stripPis_instantiate1_sort_ibf a 0 hb
    exact stripPis_uInstPisWith_sort_ibf hb' hu
  | _ :: _, _, .bvar _, _, _, _, _, hu | _ :: _, _, .fvar _ _, _, _, _, _, hu
  | _ :: _, _, .sort _, _, _, _, _, hu | _ :: _, _, .const _ _, _, _, _, _, hu
  | _ :: _, _, .app _ _, _, _, _, _, hu | _ :: _, _, .lam _ _ _, _, _, _, _, hu
  | _ :: _, _, .letE _ _ _ _, _, _, _, _, hu | _ :: _, _, .lit _, _, _, _, _, hu
  | _ :: _, _, .proj _ _ _, _, _, _, _, hu => by simp [Ix.Kernel.Model.Uniform.uInstPisWith] at hu

private theorem formerSort_of_stripPis_ibf {e : Expr .anon} {nP nI : Nat}
    {bs₀ : List (Expr .anon × Ix.Kernel.BinderMeta)} {s₀ : Level}
    (hst : e.stripPis (nP + nI) = some (bs₀, .sort s₀)) :
    ∀ (lps : List Ix.Kernel.LevelParam) (us : List Level) (pArgs : List (Expr .anon))
      (instTy : Expr .anon) (k : Nat) (ibs : List (Expr .anon × Ix.Kernel.BinderMeta)) (sM : Level),
      Ix.Kernel.Model.Uniform.uInstPisWith pArgs (e.instantiateLevelParams lps us) = some instTy →
      instTy.stripPis k = some (ibs, .sort sM) →
      pArgs.length = nP →
      (∃ bs' s', e.stripPis (nP + nI) = some (bs', .sort s')) ∧ k = nI := by
  intro lps us pArgs instTy k ibs sM hu hstK hlen
  obtain ⟨bs1, hst1⟩ := stripPis_instLP_sort_ibf lps us (hlen ▸ hst)
  obtain ⟨ibs', hst2⟩ := stripPis_uInstPisWith_sort_ibf hst1 hu
  exact ⟨⟨bs₀, s₀, hst⟩, stripPis_sort_unique_ibf hstK hst2⟩

private def isHeadNonPiSortVarIBF : Expr .anon → Bool
  | .forallE _ _ _ | .sort _ | .bvar _ | .fvar _ _ => false
  | _ => true

private theorem piBinders_eq_stripPis_ibf :
    ∀ (e : Expr .anon), e.stripPis e.piBinders.1.length = some e.piBinders
  | .forallE t b m => by
    simp only [Expr.piBinders, List.length_cons, Expr.stripPis]
    rw [piBinders_eq_stripPis_ibf b]; rfl
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem piBinders_snd_not_forallE_ibf :
    ∀ (e t b : Expr .anon) (m : Ix.Kernel.BinderMeta), e.piBinders.2 ≠ .forallE t b m
  | .forallE _ body _, t, b, m => by simpa [Expr.piBinders] using piBinders_snd_not_forallE_ibf body t b m
  | .bvar _, _, _, _ | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _
  | .app _ _, _, _, _ | .lam _ _ _, _, _, _ | .letE _ _ _ _, _, _, _ | .lit _, _, _, _
  | .proj _ _ _, _, _, _ => by simp [Expr.piBinders]

private theorem piBinders_snd_not_fvar_ibf :
    ∀ {e : Expr .anon}, e.hasFvar = false → ∀ i ty, e.piBinders.2 ≠ .fvar i ty
  | .forallE _ body _, hfv, i, ty => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simpa [Expr.piBinders] using piBinders_snd_not_fvar_ibf hfv.2 i ty
  | .fvar _ _, hfv, _, _ => by simp [Expr.hasFvar] at hfv
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .app _ _, _, _, _
  | .lam _ _ _, _, _, _ | .letE _ _ _ _, _, _, _ | .lit _, _, _, _ | .proj _ _ _, _, _, _ => by
    simp [Expr.piBinders]

private theorem piBinders_snd_instLP_ibf (lps : List Ix.Kernel.LevelParam) (us : List Level) :
    ∀ (e : Expr .anon), isHeadNonPiSortVarIBF e.piBinders.2 = true →
      isHeadNonPiSortVarIBF (e.instantiateLevelParams lps us).piBinders.2 = true
  | .forallE _ body _, h => by
    simp only [Expr.instantiateLevelParams, Expr.piBinders] at h ⊢
    exact piBinders_snd_instLP_ibf lps us body h
  | .const _ _, _ | .app _ _, _ | .lam _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl
  | .bvar _, h | .fvar _ _, h | .sort _, h => by simp [Expr.piBinders, isHeadNonPiSortVarIBF] at h

private theorem piBinders_snd_inst1_ibf (a : Expr .anon) :
    ∀ (e : Expr .anon) (k : Nat), isHeadNonPiSortVarIBF e.piBinders.2 = true →
      isHeadNonPiSortVarIBF (e.instantiate1 a k).piBinders.2 = true
  | .forallE _ body _, k, h => by
    simp only [Expr.instantiate1, Expr.piBinders] at h ⊢
    exact piBinders_snd_inst1_ibf a body (k + 1) h
  | .const _ _, _, _ | .app _ _, _, _ | .lam _ _ _, _, _ | .letE _ _ _ _, _, _ | .lit _, _, _
  | .proj _ _ _, _, _ => rfl
  | .bvar _, _, h | .fvar _ _, _, h | .sort _, _, h => by
    simp [Expr.piBinders, isHeadNonPiSortVarIBF] at h

private theorem piBinders_snd_uInstPisWith_ibf :
    ∀ {args : List (Expr .anon)} {e inst : Expr .anon},
      Ix.Kernel.Model.Uniform.uInstPisWith args e = some inst →
      isHeadNonPiSortVarIBF e.piBinders.2 = true →
      isHeadNonPiSortVarIBF inst.piBinders.2 = true
  | [], _, _, hi, h => by cases hi; exact h
  | a :: _, .forallE _ body _, _, hi, h =>
    piBinders_snd_uInstPisWith_ibf (e := body.instantiate1 a) hi
      (piBinders_snd_inst1_ibf a body 0 (by simpa [Expr.piBinders] using h))
  | _ :: _, .bvar _, _, hi, _ | _ :: _, .fvar _ _, _, hi, _ | _ :: _, .sort _, _, hi, _
  | _ :: _, .const _ _, _, hi, _ | _ :: _, .app _ _, _, hi, _ | _ :: _, .lam _ _ _, _, hi, _
  | _ :: _, .letE _ _ _ _, _, hi, _ | _ :: _, .lit _, _, hi, _ | _ :: _, .proj _ _ _, _, hi, _ => by
    simp [Ix.Kernel.Model.Uniform.uInstPisWith] at hi

private theorem stripPis_sort_impossible_ibf :
    ∀ {n : Nat} {e : Expr .anon} {bs : List (Expr .anon × Ix.Kernel.BinderMeta)} {s : Level},
      isHeadNonPiSortVarIBF e.piBinders.2 = true →
      e.stripPis n = some (bs, .sort s) → False
  | 0, e, _, _, h, hst => by
    cases e <;> simp [Expr.stripPis, Expr.piBinders, isHeadNonPiSortVarIBF] at h hst
  | n + 1, .forallE _ body _, _, _, h, hst => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨_, _⟩, hb, heq⟩ := hst
    cases heq
    exact stripPis_sort_impossible_ibf (by simpa [Expr.piBinders] using h) hb
  | _ + 1, .bvar _, _, _, _, hst | _ + 1, .fvar _ _, _, _, _, hst
  | _ + 1, .sort _, _, _, _, hst | _ + 1, .const _ _, _, _, _, hst
  | _ + 1, .app _ _, _, _, _, hst | _ + 1, .lam _ _ _, _, _, _, hst
  | _ + 1, .letE _ _ _ _, _, _, _, hst | _ + 1, .lit _, _, _, _, hst
  | _ + 1, .proj _ _ _, _, _, _, hst => by simp [Expr.stripPis] at hst

private theorem formerSort_of_alias_ibf {cvS cvTa : ConstantVal .anon} {nP nI : Nat}
    {bsT : List (Expr .anon × Ix.Kernel.BinderMeta)} {resSort : Level}
    (hfv : cvS.type.hasFvar = false)
    (hstripT : cvTa.type.stripPis (nP + nI) = some (bsT, .sort resSort))
    (halias : cvS = cvTa ∨
      ((∀ j, cvS.type.piBinders.2 ≠ .bvar j) ∧
       (∀ s₀, cvS.type.piBinders.2 = .sort s₀ → cvS.type.piBinders.1.length = nP + nI))) :
    ∀ (lps : List Ix.Kernel.LevelParam) (us : List Level) (pArgs : List (Expr .anon))
      (instTy : Expr .anon) (k : Nat) (ibs : List (Expr .anon × Ix.Kernel.BinderMeta)) (sM : Level),
      Ix.Kernel.Model.Uniform.uInstPisWith pArgs (cvS.type.instantiateLevelParams lps us) = some instTy →
      instTy.stripPis k = some (ibs, .sort sM) →
      pArgs.length = nP →
      (∃ bs' s', cvS.type.stripPis (nP + nI) = some (bs', .sort s')) ∧ k = nI := by
  rcases halias with rfl | ⟨hnotBvar, hsortGuard⟩
  · exact formerSort_of_stripPis_ibf hstripT
  · cases hpb : cvS.type.piBinders.2 with
    | sort s₀ =>
      have hlenEq := hsortGuard s₀ hpb
      have hst0 : cvS.type.stripPis (nP + nI) = some (cvS.type.piBinders.1, .sort s₀) := by
        have h1 := piBinders_eq_stripPis_ibf cvS.type
        rw [show cvS.type.piBinders = (cvS.type.piBinders.1, .sort s₀) from Prod.ext rfl hpb,
          hlenEq] at h1
        exact h1
      exact formerSort_of_stripPis_ibf hst0
    | bvar j => exact absurd hpb (hnotBvar j)
    | fvar i ty => exact absurd hpb (piBinders_snd_not_fvar_ibf hfv i ty)
    | forallE t b m => exact absurd hpb (piBinders_snd_not_forallE_ibf cvS.type t b m)
    | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      intro lps us pArgs instTy k ibs sM hinst hstripI _
      have hhead : isHeadNonPiSortVarIBF cvS.type.piBinders.2 = true := by rw [hpb]; rfl
      have hheadInst := piBinders_snd_uInstPisWith_ibf hinst
        (piBinders_snd_instLP_ibf lps us cvS.type hhead)
      exact False.elim (stripPis_sort_impossible_ibf hheadInst hstripI)

/-! ## Initialization at `basisEnv` -/

private theorem basisEnv_ind_pos_lps_check :
    IxVM.Refinement.TableInhabit.basisEnv.consts.all (fun ci => match ci with
      | .indInfo cv _ => cv.levelParams == List.range cv.levelParams.length
      | _ => true) = true := by
  decide +kernel

private theorem basisEnv_ctor_pos_lps_check :
    IxVM.Refinement.TableInhabit.basisEnv.consts.all (fun ci => match ci with
      | .ctorInfo cv _ _ => cv.levelParams == List.range cv.levelParams.length
      | _ => true) = true := by
  decide +kernel

private theorem basisEnv_ind_not_aux_check :
    IxVM.Refinement.TableInhabit.basisEnv.consts.all (fun ci => match ci with
      | .indInfo cv _ => match cv.name with | .aux _ _ => false | _ => true
      | _ => true) = true := by
  decide +kernel

/-- `IndBlockFacts` holds at `TableInhabit.basisEnv` for every table and store. -/
theorem indBlockFacts_basis (t : Ix.Kernel.RoleTable) (E : Ixon.Env) :
    IndBlockFacts t E IxVM.Refinement.TableInhabit.basisEnv where
  ind_pos_lps := by
    intro k cv caps hf
    obtain ⟨hmem, -⟩ := basisEnv_find_mem hf
    exact beq_iff_eq.mp (List.all_eq_true.mp basisEnv_ind_pos_lps_check _ hmem)
  ind_not_aux := by
    intro b d cv caps hf
    obtain ⟨hmem, hnm⟩ := basisEnv_find_mem hf
    have hchk := List.all_eq_true.mp basisEnv_ind_not_aux_check _ hmem
    dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hnm
    dsimp only at hchk; rw [hnm] at hchk; cases hchk
  ctor_pos_lps := by
    intro k cv nP nF hf
    obtain ⟨hmem, -⟩ := basisEnv_find_mem hf
    exact beq_iff_eq.mp (List.all_eq_true.mp basisEnv_ctor_pos_lps_check _ hmem)
  nonBasisBlocks := by
    intro a cm ip cv caps hf hnr _ _
    rw [basisEnv_find_ind_reserved hf] at hnr
    cases hnr
  ind_former_sort := by
    intro a cm ip cb ms ind cv caps hf hnr _ _ _ _ _
    rw [basisEnv_find_ind_reserved hf] at hnr
    cases hnr

/-! ## Preservation steps -/

private theorem blockKind_weaken {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {B : _root_.Address} {ms : Array Ixon.MutConst} {ak : Nat}
    (hext : EnvExt env env₂)
    (h1 : 0 < ak)
    (hpref : ∀ i < ms.size, (∃ ind, ms[i]? = some (.indc ind)) ↔ i < ak)
    (hmems : ∀ i < ak, ∀ ind, ms[i]? = some (.indc ind) →
      (∃ cvM capsM,
        env.find? (Core.keyOf t (Core.iprjAddr B i)) = some (.indInfo cvM capsM) ∧
        capsM.all = ((List.range ak).map fun m => Core.keyOf t (Core.iprjAddr B m)) ∧
        capsM.nparams = ind.params.toNat ∧
        capsM.ctors = ((List.range ind.ctors.size).map fun j => Core.keyOf t (Core.cprjAddr B i j))) ∧
      (∀ j < ind.ctors.size,
        ∃ cvC nPc nFj,
          env.find? (Core.keyOf t (Core.cprjAddr B i j)) = some (.ctorInfo cvC nPc nFj) ∧
          ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
            ConstsAtLevels ((List.range ak).map fun m => Core.keyOf t (Core.iprjAddr B m))
              (cvC.levelParams.map .param) body))
    (hkind : (ak = 1 ∧ ∀ ind0, ms[0]? = some (.indc ind0) → ∀ j < ind0.ctors.size,
        ∀ cvC nPc nFj,
          env.find? (Core.keyOf t (Core.cprjAddr B 0 j)) = some (.ctorInfo cvC nPc nFj) →
          ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
            NativeCtorFlat (Core.keyOf t (Core.iprjAddr B 0)) body) ∨
      (ak = ms.size ∧ ModeledBlockCert t E env B ms)) :
    (ak = 1 ∧ ∀ ind0, ms[0]? = some (.indc ind0) → ∀ j < ind0.ctors.size,
        ∀ cvC nPc nFj,
          env₂.find? (Core.keyOf t (Core.cprjAddr B 0 j)) = some (.ctorInfo cvC nPc nFj) →
          ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
            NativeCtorFlat (Core.keyOf t (Core.iprjAddr B 0)) body) ∨
      (ak = ms.size ∧ ModeledBlockCert t E env₂ B ms) := by
  rcases hkind with ⟨hak1, hnat⟩ | ⟨hakms, hcert⟩
  · refine Or.inl ⟨hak1, fun ind0 hind0 j hj cvC nPc nFj hf2 pbs body hst => ?_⟩
    obtain ⟨-, hctors⟩ := hmems 0 h1 ind0 hind0
    obtain ⟨cvC', nPc', nFj', hf1, -⟩ := hctors j hj
    have h2 := hext.find hf1
    rw [hf2] at h2
    obtain ⟨hcv_eq, hnp_eq, hnf_eq⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj h2)
    subst hcv_eq hnp_eq hnf_eq
    exact hnat ind0 hind0 j hj cvC nPc nFj hf1 pbs body hst
  · exact Or.inr ⟨hakms, hcert.weaken hext⟩

/-- Any extension adding no `.indInfo` or `.ctorInfo` preserves `IndBlockFacts`. -/
theorem IndBlockFacts.step_noIndCtor {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} (h : IndBlockFacts t E env) (hext : EnvExt env env₂)
    (hnoInd : ∀ (k : Key .anon) (cv : ConstantVal .anon) (caps : IndCaps .anon),
      env₂.find? k = some (.indInfo cv caps) → env.find? k = none → False)
    (hnoCtor : ∀ (k : Key .anon) (cv : ConstantVal .anon) (nP nF : Nat),
      env₂.find? k = some (.ctorInfo cv nP nF) → env.find? k = none → False) :
    IndBlockFacts t E env₂ where
  ind_pos_lps := by
    intro k cv caps hf
    cases hold : env.find? k with
    | none => exact (hnoInd k cv caps hf hold).elim
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ind_pos_lps hold
  ind_not_aux := by
    intro b d cv caps hf
    cases hold : env.find? (.aux b d) with
    | none => exact hnoInd _ cv caps hf hold
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ind_not_aux hold
  ctor_pos_lps := by
    intro k cv nP nF hf
    cases hold : env.find? k with
    | none => exact (hnoCtor k cv nP nF hf hold).elim
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .ctorInfo cv nP nF := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ctor_pos_lps hold
  nonBasisBlocks := by
    intro a cm ip cv caps hf hnr hcm hinfo
    cases hold : env.find? (Core.keyOf t a) with
    | none => exact (hnoInd _ cv caps hf hold).elim
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps := (Option.some.inj h2).symm
      rw [hci] at hold
      obtain ⟨cb, ms, ak, hcb, hms, h1, h2', h3, hpref, hmems, hkind⟩ :=
        h.nonBasisBlocks hold hnr hcm hinfo
      refine ⟨cb, ms, ak, hcb, hms, h1, h2', h3, hpref, fun i hi ind hind => ?_,
        blockKind_weaken hext h1 hpref hmems hkind⟩
      obtain ⟨⟨cvM, capsM, hfindM, hall, hnp, hct⟩, hctors⟩ := hmems i hi ind hind
      refine ⟨⟨cvM, capsM, hext.find hfindM, hall, hnp, hct⟩, fun j hj => ?_⟩
      obtain ⟨cvC, nPc, nFj, hfindC, hcal⟩ := hctors j hj
      exact ⟨cvC, nPc, nFj, hext.find hfindC, hcal⟩
  ind_former_sort := by
    intro a cm ip cb ms ind cv caps hf hnr hcm hinfo hcb hms hind
    cases hold : env.find? (Core.keyOf t a) with
    | none => exact (hnoInd _ cv caps hf hold).elim
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ind_former_sort hold hnr hcm hinfo hcb hms hind

private theorem nativeCaps_meta (p : Ix.Kernel.NativeParts .anon) :
    (Ix.Kernel.nativeCaps p).all = [p.cvT.name] ∧
    (Ix.Kernel.nativeCaps p).nparams = p.nP ∧
    (Ix.Kernel.nativeCaps p).ctors = p.ctors.map (·.1.name) := by
  unfold Ix.Kernel.nativeCaps Ix.Kernel.nativeCapsAt Ix.Kernel.NativeParts.toInductiveShape
  cases hcs : p.ctors with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c tl =>
    cases tl with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons _ _ => exact ⟨rfl, rfl, rfl⟩

/-- A one-member native inductive block install (either telescope or alias former) preserves
`IndBlockFacts`. -/
theorem IndBlockFacts.install_native {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {fam : NativeFam .anon} {B : _root_.Address}
    {cb : Ixon.Constant} {ind : Ixon.Inductive} {caps : IndCaps .anon}
    {sortss : List (List Level)}
    (h : IndBlockFacts t E env) (htwf : t.wf = true) (hext : EnvExt env env₂)
    (hfreshT : env.find? fam.p.cvT.name = none)
    (hcb : Ix.Cert.recordAt E B = some cb) (hms : cb.info = .muts #[.indc ind])
    (hrecF : Ix.Cert.recordAt E (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind)))
    (hnameT : fam.p.cvT.name = Core.keyOf t (Core.iprjAddr B 0))
    (hnP : fam.p.nP = ind.params.toNat)
    (hnIdx : fam.p.nIdx = ind.indices.toNat)
    (hlpsT : fam.p.cvT.levelParams = List.range ind.lvls.toNat)
    (hlpsS : fam.cvS.levelParams = fam.p.cvT.levelParams)
    (hstripTa : ∃ bs, fam.cvTa.type.stripPis (fam.p.nP + fam.p.nIdx) = some (bs, .sort fam.p.resSort))
    (hfvS : fam.cvS.type.hasFvar = false)
    (halias : fam.cvS = fam.cvTa ∨
      ((∀ j, fam.cvS.type.piBinders.2 ≠ .bvar j) ∧
       (∀ s₀, fam.cvS.type.piBinders.2 = .sort s₀ →
         fam.cvS.type.piBinders.1.length = fam.p.nP + fam.p.nIdx)))
    (hstored : Ix.Kernel.Semantics.NativeFamStored env₂ fam)
    (hlenA : fam.ctorsA.length = ind.ctors.size)
    (hctorMeta : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j) ∧
      cA.1.levelParams = List.range ind.lvls.toNat)
    (hCtors : SumCtorsRunJ Ix.Kernel.Model.rulesJ ⟨.indInfo fam.cvS caps :: env.consts⟩
      ⟨.indInfo fam.cvS caps :: env.consts⟩ fam.p.cvT.name fam.p.cvT.levelParams
      fam.p.nP fam.p.nIdx fam.p.resSort fam.p.isProp fam.p.large fam.cvTa fam.p.ctors
      fam.ctorsA sortss)
    (hFOk : Ix.Kernel.nativeFieldsOk env fam.p.cvT.name fam.p.cvT.levelParams fam.p.nP fam.p.nIdx
      fam.ctorsA fam.p.kinds = true)
    (hnewInd : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv caps', ci = .indInfo cv caps' → cv = fam.cvS)
    (hnewCtor : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv nP nF, ci = .ctorInfo cv nP nF →
        ∃ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA ∧ cv = cA.1) :
    IndBlockFacts t E env₂ where
  ind_pos_lps := by
    intro k cv caps' hf
    cases hold : env.find? k with
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps' := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ind_pos_lps hold
    | none =>
      obtain ⟨new, henv, hind⟩ := hnewInd
      have hf' := hf; rw [henv] at hf'
      rcases find?_append_cases new hf' with hm | ho
      · have hcv := hind _ hm cv caps' rfl
        rw [hcv, hlpsS, hlpsT, List.length_range]
      · rw [hold] at ho; cases ho
  ind_not_aux := by
    intro b d cv caps' hf
    cases hold : env.find? (.aux b d) with
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps' := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ind_not_aux hold
    | none =>
      obtain ⟨new, henv, hind⟩ := hnewInd
      have hf' := hf; rw [henv] at hf'
      rcases find?_append_cases new hf' with hm | ho
      · have hcv := hind _ hm cv caps' rfl
        have hname : cv.name = .aux b d := Core.WhnfAux.name_of_find hf
        have hnameS : fam.cvS.name = fam.p.cvT.name := Core.WhnfAux.name_of_find hstored.former
        have heq : Core.keyOf t (Core.iprjAddr B 0) = .aux b d :=
          hnameT.symm.trans (hnameS.symm.trans (hcv.symm ▸ hname))
        unfold Core.keyOf at heq
        split at heq <;> cases heq
      · rw [hold] at ho; cases ho
  ctor_pos_lps := by
    intro k cv nP nF hf
    cases hold : env.find? k with
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .ctorInfo cv nP nF := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ctor_pos_lps hold
    | none =>
      obtain ⟨new, henv, hct⟩ := hnewCtor
      have hf' := hf; rw [henv] at hf'
      rcases find?_append_cases new hf' with hm | ho
      · obtain ⟨j, cA, hcA, hcv⟩ := hct _ hm cv nP nF rfl
        rw [hcv, (hctorMeta j cA hcA).2, List.length_range]
      · rw [hold] at ho; cases ho
  nonBasisBlocks := by
    intro a cm ip cv caps' hf hnr hcm hinfo
    cases hold : env.find? (Core.keyOf t a) with
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps' := (Option.some.inj h2).symm
      rw [hci] at hold
      obtain ⟨cb', ms', ak', hcb', hms', h1, h2', h3, hpref, hmems, hkind⟩ :=
        h.nonBasisBlocks hold hnr hcm hinfo
      refine ⟨cb', ms', ak', hcb', hms', h1, h2', h3, hpref, fun i hi ind' hind' => ?_,
        blockKind_weaken hext h1 hpref hmems hkind⟩
      obtain ⟨⟨cvM, capsM, hfindM, hall, hnp, hct⟩, hctors⟩ := hmems i hi ind' hind'
      refine ⟨⟨cvM, capsM, hext.find hfindM, hall, hnp, hct⟩, fun j hj => ?_⟩
      obtain ⟨cvC, nPc, nFj, hfindC, hcal⟩ := hctors j hj
      exact ⟨cvC, nPc, nFj, hext.find hfindC, hcal⟩
    | none =>
      obtain ⟨new, henv, hind⟩ := hnewInd
      have hf' := hf; rw [henv] at hf'
      rcases find?_append_cases new hf' with hm | ho
      · have hcv := hind _ hm cv caps' rfl
        have hname : cv.name = Core.keyOf t a := Core.WhnfAux.name_of_find hf
        have hnameS : fam.cvS.name = fam.p.cvT.name :=
          Core.WhnfAux.name_of_find hstored.former
        have ha_eq : a = Core.iprjAddr B 0 :=
          Core.keyOf_inj htwf (hname.symm.trans (by rw [hcv, hnameS, hnameT]))
        rw [ha_eq, hrecF] at hcm
        have hcm_eq : cm = memberProjection B 0 (.indc ind) := (Option.some.inj hcm).symm
        rw [hcm_eq] at hinfo
        have hip_eq : ip = ⟨(0 : Nat).toUInt64, B⟩ := (Ixon.ConstantInfo.iPrj.inj hinfo).symm
        have hblk_eq : ip.block = B := by rw [hip_eq]
        rw [hblk_eq]
        obtain ⟨hnc_all, hnc_np, hnc_ctors⟩ := nativeCaps_meta fam.p
        have hctors_eq : fam.p.ctors.map (·.1.name) =
            (List.range ind.ctors.size).map (fun j => Core.keyOf t (Core.cprjAddr B 0 j)) := by
          apply List.ext_getElem
          · simp [← hCtors.1, hlenA]
          · intro j hj1 hj2
            have hjA : j < fam.ctorsA.length := by simpa [hlenA] using hj2
            have hjP : j < fam.p.ctors.length := by simpa using hj1
            obtain ⟨c, hc⟩ : ∃ c, fam.p.ctors[j]? = some c := ⟨_, List.getElem?_eq_getElem hjP⟩
            obtain ⟨cA, hcA⟩ : ∃ cA, fam.ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hjA⟩
            obtain ⟨-, _, _, hCtor⟩ := hCtors.2.2 j c cA hc hcA
            obtain ⟨⟨cvCa0, hck0, hcaEq⟩, -⟩ := hCtor
            have hname_eq : cA.1.name = c.1.name := by
              rcases hcaEq with rfl | ⟨ty', hck'⟩
              · obtain ⟨_, _, hcv_eq⟩ := hck0; rw [hcv_eq]
              · obtain ⟨_, _, hcv_eq⟩ := hck'; rw [hcv_eq]
            simp only [List.getElem_map, List.getElem_range]
            have hc_eq : fam.p.ctors[j] = c := by
              rw [List.getElem?_eq_getElem hjP] at hc; exact Option.some.inj hc
            rw [hc_eq, ← hname_eq]
            exact (hctorMeta j cA hcA).1
        refine ⟨cb, #[.indc ind], 1, hcb, hms, by omega, by simp, by decide, ?_, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact ⟨fun _ => by omega, fun _ => ⟨ind, rfl⟩⟩
        · intro i hi ind' hind'
          have hi0 : i = 0 := by omega
          subst hi0
          have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj hind'.symm)
          subst hind_eq
          refine ⟨⟨fam.cvS, Ix.Kernel.nativeCaps fam.p, hnameT ▸ hstored.former,
            by simp [hnc_all, hnameT], hnc_np.trans hnP, hnc_ctors.trans hctors_eq⟩, fun j hj => ?_⟩
          have hjA : j < fam.ctorsA.length := hlenA ▸ hj
          obtain ⟨cA, hcA⟩ : ∃ cA, fam.ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hjA⟩
          obtain ⟨hnameC, hlpsC⟩ := hctorMeta j cA hcA
          have hfindC := (hstored.ctor j cA hcA).1
          rw [hnameC] at hfindC
          refine ⟨cA.1, fam.p.nP, cA.2, hfindC, fun pbs body hst => ?_⟩
          have hjP : j < fam.p.ctors.length := hCtors.1 ▸ hjA
          obtain ⟨c, hc⟩ : ∃ c, fam.p.ctors[j]? = some c := ⟨_, List.getElem?_eq_getElem hjP⟩
          obtain ⟨hcA2, sorts, _, hCtor⟩ := hCtors.2.2 j c cA hc hcA
          obtain ⟨-, -, fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, -, -, hopF, -, -, -, -⟩ := hCtor
          unfold Ix.Kernel.nativeFieldsOk at hFOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hFOk
          have hfj := List.all_eq_true.mp hFOk.2 j (List.mem_range.mpr hjA)
          rw [hcA] at hfj
          have hjK : j < fam.p.kinds.length := hFOk.1 ▸ hjA
          obtain ⟨ks, hks⟩ : ∃ ks, fam.p.kinds[j]? = some ks := ⟨_, List.getElem?_eq_getElem hjK⟩
          rw [hks] at hfj
          simp only [Bool.and_eq_true] at hfj
          have hcal := constsAtLevels_of_nativeOpenedOk hfreshT hopP (hcA2 ▸ hopF) hfj.2 pbs body hst
          have hnames_eq :
              ((List.range 1).map fun m => Core.keyOf t (Core.iprjAddr B m)) = [fam.p.cvT.name] := by
            simp [hnameT]
          rw [hnames_eq, hlpsC, ← hlpsT]
          exact hcal
        · refine Or.inl ⟨rfl, fun ind0 hind0 j hj cvC nPc nFj hfC pbs body hst => ?_⟩
          have hind_eq : ind0 = ind := Ixon.MutConst.indc.inj (Option.some.inj hind0.symm)
          subst hind_eq
          have hjA : j < fam.ctorsA.length := hlenA ▸ hj
          obtain ⟨cA, hcA⟩ : ∃ cA, fam.ctorsA[j]? = some cA := ⟨_, List.getElem?_eq_getElem hjA⟩
          obtain ⟨hnameC, _⟩ := hctorMeta j cA hcA
          have hfindC := (hstored.ctor j cA hcA).1
          rw [hnameC, hfC] at hfindC
          obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hfindC)
          have hjP : j < fam.p.ctors.length := hCtors.1 ▸ hjA
          obtain ⟨c, hc⟩ : ∃ c, fam.p.ctors[j]? = some c := ⟨_, List.getElem?_eq_getElem hjP⟩
          obtain ⟨hcA2, sorts, _, hCtor⟩ := hCtors.2.2 j c cA hc hcA
          obtain ⟨-, -, fvsP, crest, tfvs, trest, xFvs, idxArgs, hopP, -, -, hopF, -, -, -, -⟩ := hCtor
          unfold Ix.Kernel.nativeFieldsOk at hFOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hFOk
          have hfj := List.all_eq_true.mp hFOk.2 j (List.mem_range.mpr hjA)
          rw [hcA] at hfj
          have hjK : j < fam.p.kinds.length := hFOk.1 ▸ hjA
          obtain ⟨ks, hks⟩ : ∃ ks, fam.p.kinds[j]? = some ks := ⟨_, List.getElem?_eq_getElem hjK⟩
          rw [hks] at hfj
          simp only [Bool.and_eq_true] at hfj
          rw [← hnameT]
          exact nativeCtorFlat_of_nativeOpenedOk hfreshT hopP (hcA2 ▸ hopF) hfj.2 pbs body hst
      · rw [hold] at ho; cases ho
  ind_former_sort := by
    intro a cm ip cb' ms' ind' cv caps' hf hnr hcm hinfo hcb' hms' hind'
    cases hold : env.find? (Core.keyOf t a) with
    | some ci =>
      have h2 := hext.find hold
      rw [hf] at h2
      have hci : ci = .indInfo cv caps' := (Option.some.inj h2).symm
      rw [hci] at hold
      exact h.ind_former_sort hold hnr hcm hinfo hcb' hms' hind'
    | none =>
      obtain ⟨new, henv, hind⟩ := hnewInd
      have hf' := hf; rw [henv] at hf'
      rcases find?_append_cases new hf' with hm | ho
      · have hcv := hind _ hm cv caps' rfl
        have hname : cv.name = Core.keyOf t a := Core.WhnfAux.name_of_find hf
        have hnameS : fam.cvS.name = fam.p.cvT.name :=
          Core.WhnfAux.name_of_find hstored.former
        have ha_eq : a = Core.iprjAddr B 0 :=
          Core.keyOf_inj htwf (hname.symm.trans (by rw [hcv, hnameS, hnameT]))
        rw [ha_eq, hrecF] at hcm
        have hcm_eq : cm = memberProjection B 0 (.indc ind) := (Option.some.inj hcm).symm
        rw [hcm_eq] at hinfo
        have hip_eq : ip = ⟨(0 : Nat).toUInt64, B⟩ := (Ixon.ConstantInfo.iPrj.inj hinfo).symm
        rw [hip_eq] at hcb' hind'
        have hcb_eq : cb' = cb := Option.some.inj (hcb'.symm.trans hcb)
        subst hcb_eq
        have hms_eq : ms' = #[.indc ind] := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
        subst hms_eq
        have h0 : ((0 : Nat).toUInt64).toNat = 0 := by decide
        rw [h0] at hind'
        have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj hind'.symm)
        subst hind_eq
        obtain ⟨bsT, hstT⟩ := hstripTa
        rw [hcv, ← hnP, ← hnIdx]
        exact formerSort_of_alias_ibf hfvS hstT halias fam.cvS.levelParams
      · rw [hold] at ho; cases ho

theorem IndBlockFacts.of_nativeNoRec {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {blk : List (ConstantInfo .anon)} {nP : Nat}
    {p₀ : Ix.Kernel.NativeParts .anon} {fam : NativeFam .anon}
    {B : _root_.Address} {cb : Ixon.Constant} {ind : Ixon.Inductive}
    (h : IndBlockFacts t E env) (htwf : t.wf = true) (hext : EnvExt env env₂)
    (hfacts : NativeNoRecFacts env env₂ blk nP p₀ fam)
    (hfreshT : env.find? fam.p.cvT.name = none)
    (hcb : Ix.Cert.recordAt E B = some cb) (hms : cb.info = .muts #[.indc ind])
    (hrecF : Ix.Cert.recordAt E (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind)))
    (hnameT : fam.p.cvT.name = Core.keyOf t (Core.iprjAddr B 0))
    (hnP : fam.p.nP = ind.params.toNat)
    (hnIdx : fam.p.nIdx = ind.indices.toNat)
    (hlpsT : fam.p.cvT.levelParams = List.range ind.lvls.toNat)
    (hlpsS : fam.cvS.levelParams = fam.p.cvT.levelParams)
    (hstripTa : ∃ bs, fam.cvTa.type.stripPis (fam.p.nP + fam.p.nIdx) = some (bs, .sort fam.p.resSort))
    (hfvS : fam.cvS.type.hasFvar = false)
    (halias : fam.cvS = fam.cvTa ∨
      ((∀ j, fam.cvS.type.piBinders.2 ≠ .bvar j) ∧
       (∀ s₀, fam.cvS.type.piBinders.2 = .sort s₀ →
         fam.cvS.type.piBinders.1.length = fam.p.nP + fam.p.nIdx)))
    (hstored : Ix.Kernel.Semantics.NativeFamStored env₂ fam)
    (hlenA : fam.ctorsA.length = ind.ctors.size)
    (hctorNames : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j))
    (hnewInd : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv caps', ci = .indInfo cv caps' → cv = fam.cvS)
    (hnewCtor : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv nP nF, ci = .ctorInfo cv nP nF →
        ∃ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA ∧ cv = cA.1) :
    IndBlockFacts t E env₂ := by
  obtain ⟨-, -, isRec, cvS, cvTa, caps, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hfam, -, -, hCtors, -, -, -, -, hFOk, -, -⟩ := hfacts
  subst hfam
  have hctorMeta : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j) ∧
      cA.1.levelParams = List.range ind.lvls.toNat := fun j cA hcA =>
    ⟨hctorNames j cA hcA, (hstored.ctor j cA hcA).2.1.trans hlpsT⟩
  exact IndBlockFacts.install_native h htwf hext hfreshT hcb hms hrecF hnameT hnP hnIdx hlpsT hlpsS
    hstripTa hfvS halias hstored hlenA hctorMeta hCtors hFOk hnewInd hnewCtor

theorem IndBlockFacts.of_nativeAt {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env env₂ : Env .anon} {blk : List (ConstantInfo .anon)} {nP nIdx : Nat}
    {p₀ : Ix.Kernel.NativeParts .anon} {fam : NativeFam .anon}
    {B : _root_.Address} {cb : Ixon.Constant} {ind : Ixon.Inductive}
    (h : IndBlockFacts t E env) (htwf : t.wf = true)
    (hfacts : NativeAtFacts env env₂ blk nP nIdx p₀ fam)
    (hfreshT : env.find? fam.p.cvT.name = none)
    (hcb : Ix.Cert.recordAt E B = some cb) (hms : cb.info = .muts #[.indc ind])
    (hrecF : Ix.Cert.recordAt E (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind)))
    (hnameT : fam.p.cvT.name = Core.keyOf t (Core.iprjAddr B 0))
    (hnP : fam.p.nP = ind.params.toNat)
    (hnIdx : fam.p.nIdx = ind.indices.toNat)
    (hlpsT : fam.p.cvT.levelParams = List.range ind.lvls.toNat)
    (hlpsS : fam.cvS.levelParams = fam.p.cvT.levelParams)
    (hstripTa : ∃ bs, fam.cvTa.type.stripPis (fam.p.nP + fam.p.nIdx) = some (bs, .sort fam.p.resSort))
    (hfvS : fam.cvS.type.hasFvar = false)
    (halias : fam.cvS = fam.cvTa ∨
      ((∀ j, fam.cvS.type.piBinders.2 ≠ .bvar j) ∧
       (∀ s₀, fam.cvS.type.piBinders.2 = .sort s₀ →
         fam.cvS.type.piBinders.1.length = fam.p.nP + fam.p.nIdx)))
    (hstored : Ix.Kernel.Semantics.NativeFamStored env₂ fam)
    (hlenA : fam.ctorsA.length = ind.ctors.size)
    (hctorNames : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j))
    (hnewInd : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv caps', ci = .indInfo cv caps' → cv = fam.cvS)
    (hnewCtor : ∃ new : List (ConstantInfo .anon), env₂ = ⟨new ++ env.consts⟩ ∧
      ∀ ci ∈ new, ∀ cv nP nF, ci = .ctorInfo cv nP nF →
        ∃ (j : Nat) (cA : ConstantVal .anon × Nat), fam.ctorsA[j]? = some cA ∧ cv = cA.1) :
    IndBlockFacts t E env₂ := by
  have hext := hfacts.envExt
  obtain ⟨-, -, isRec, cvS, cvTa, caps, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
    hfam, -, -, hCtors, -, -, -, -, hFOk, -, -⟩ := hfacts
  subst hfam
  have hctorMeta : ∀ (j : Nat) (cA : ConstantVal .anon × Nat), ctorsA[j]? = some cA →
      cA.1.name = Core.keyOf t (Core.cprjAddr B 0 j) ∧
      cA.1.levelParams = List.range ind.lvls.toNat := fun j cA hcA =>
    ⟨hctorNames j cA hcA, (hstored.ctor j cA hcA).2.1.trans hlpsT⟩
  exact IndBlockFacts.install_native h htwf hext hfreshT hcb hms hrecF hnameT hnP hnIdx hlpsT hlpsS
    hstripTa hfvS halias hstored hlenA hctorMeta hCtors hFOk hnewInd hnewCtor

/-- A modeled inductive block install preserves `IndBlockFacts` when every newly added inductive
and constructor belongs to the block `A` (`ms`, all `.indc` members) with positional level params,
aligned `IndCaps` metadata, uniform own-level occurrences after stripping `nPc` parameter binders,
and a `ModeledBlockCert`. -/
theorem IndBlockFacts.install_modeled {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {env : Env .anon} {new : List (ConstantInfo .anon)}
    {A : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (h : IndBlockFacts t E env) (htwf : t.wf = true)
    (hext : EnvExt env ⟨new ++ env.consts⟩)
    (hcb : Ix.Cert.recordAt E A = some cb) (hms : cb.info = .muts ms)
    (hpos : 0 < ms.size) (hlt : ms.size < 72057594037927936)
    (hindcs : ∀ m ∈ ms, ∃ ind, m = .indc ind)
    (hmemRec : ∀ i < ms.size, ∀ ind, ms[i]? = some (.indc ind) →
      Ix.Cert.recordAt E (Core.iprjAddr A i) = some (memberProjection A i (.indc ind)))
    (hnewInd : ∀ ci ∈ new, ∀ cv caps, ci = .indInfo cv caps →
      cv.levelParams = List.range cv.levelParams.length ∧
      ∃ i < ms.size, cv.name = Core.keyOf t (Core.iprjAddr A i))
    (hnewCtor : ∀ ci ∈ new, ∀ cv nP nF, ci = .ctorInfo cv nP nF →
      cv.levelParams = List.range cv.levelParams.length)
    (hstored : ∀ i < ms.size, ∀ ind, ms[i]? = some (.indc ind) →
      (∃ cvM capsM,
        (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.iprjAddr A i)) =
          some (.indInfo cvM capsM) ∧
        capsM.all = ((List.range ms.size).map fun m => Core.keyOf t (Core.iprjAddr A m)) ∧
        capsM.nparams = ind.params.toNat ∧
        capsM.ctors = ((List.range ind.ctors.size).map fun j => Core.keyOf t (Core.cprjAddr A i j))) ∧
      (∀ j < ind.ctors.size,
        ∃ cvC nPc nFj,
          (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.cprjAddr A i j)) =
            some (.ctorInfo cvC nPc nFj) ∧
          ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
            ConstsAtLevels ((List.range ms.size).map fun m => Core.keyOf t (Core.iprjAddr A m))
              (cvC.levelParams.map .param) body))
    (hcert : ModeledBlockCert t E ⟨new ++ env.consts⟩ A ms) :
    IndBlockFacts t E ⟨new ++ env.consts⟩ where
  ind_pos_lps := by
    intro k cv caps hf
    rcases find?_append_cases new hf with hm | ho
    · exact (hnewInd _ hm cv caps rfl).1
    · exact h.ind_pos_lps ho
  ind_not_aux := by
    intro b d cv caps hf
    rcases find?_append_cases new hf with hm | ho
    · obtain ⟨-, i, -, hnm⟩ := hnewInd _ hm cv caps rfl
      have hk : cv.name = .aux b d := Core.WhnfAux.name_of_find hf
      have heq : Core.keyOf t (Core.iprjAddr A i) = .aux b d := hnm.symm.trans hk
      unfold Core.keyOf at heq
      split at heq <;> cases heq
    · exact h.ind_not_aux ho
  ctor_pos_lps := by
    intro k cv nP nF hf
    rcases find?_append_cases new hf with hm | ho
    · exact hnewCtor _ hm cv nP nF rfl
    · exact h.ctor_pos_lps ho
  nonBasisBlocks := by
    intro a cm ip cv caps hf hnr hcm hinfo
    rcases find?_append_cases new hf with hm | ho
    · obtain ⟨-, i, hi, hname⟩ := hnewInd _ hm cv caps rfl
      have hk : cv.name = Core.keyOf t a := Core.WhnfAux.name_of_find hf
      have ha_eq : a = Core.iprjAddr A i := Core.keyOf_inj htwf (hk.symm.trans hname)
      obtain ⟨m, hm_get⟩ : ∃ m, ms[i]? = some m := ⟨_, Array.getElem?_eq_getElem hi⟩
      obtain ⟨ind, rfl⟩ := hindcs m (Array.mem_of_getElem? hm_get)
      have hrecI := hmemRec i hi ind hm_get
      rw [ha_eq, hrecI] at hcm
      have hcm_eq : cm = memberProjection A i (.indc ind) := (Option.some.inj hcm).symm
      rw [hcm_eq] at hinfo
      have hip_eq : ip = ⟨i.toUInt64, A⟩ := (Ixon.ConstantInfo.iPrj.inj hinfo).symm
      have hblk_eq : ip.block = A := by rw [hip_eq]
      rw [hblk_eq]
      refine ⟨cb, ms, ms.size, hcb, hms, hpos, Nat.le_refl _, hlt, ?_, hstored, Or.inr ⟨rfl, hcert⟩⟩
      intro m' hm'
      refine ⟨fun _ => hm', fun _ => ?_⟩
      obtain ⟨mm, hmm⟩ : ∃ mm, ms[m']? = some mm := ⟨_, Array.getElem?_eq_getElem hm'⟩
      obtain ⟨ind', rfl⟩ := hindcs mm (Array.mem_of_getElem? hmm)
      exact ⟨ind', hmm⟩
    · obtain ⟨cb', ms', ak', hcb', hms', h1, h2', h3, hpref, hmems, hkind⟩ :=
        h.nonBasisBlocks ho hnr hcm hinfo
      refine ⟨cb', ms', ak', hcb', hms', h1, h2', h3, hpref, fun i hi ind' hind' => ?_,
        blockKind_weaken hext h1 hpref hmems hkind⟩
      obtain ⟨⟨cvM, capsM, hfindM, hall, hnp, hct⟩, hctors⟩ := hmems i hi ind' hind'
      refine ⟨⟨cvM, capsM, hext.find hfindM, hall, hnp, hct⟩, fun j hj => ?_⟩
      obtain ⟨cvC, nPc, nFj, hfindC, hcal⟩ := hctors j hj
      exact ⟨cvC, nPc, nFj, hext.find hfindC, hcal⟩
  ind_former_sort := by
    intro a cm ip cb' ms' ind' cv caps hf hnr hcm hinfo hcb' hms' hind'
    rcases find?_append_cases new hf with hm | ho
    · obtain ⟨-, i, hi, hname⟩ := hnewInd _ hm cv caps rfl
      have hk : cv.name = Core.keyOf t a := Core.WhnfAux.name_of_find hf
      have ha_eq : a = Core.iprjAddr A i := Core.keyOf_inj htwf (hk.symm.trans hname)
      obtain ⟨m, hm_get⟩ : ∃ m, ms[i]? = some m := ⟨_, Array.getElem?_eq_getElem hi⟩
      obtain ⟨ind, rfl⟩ := hindcs m (Array.mem_of_getElem? hm_get)
      have hrecI := hmemRec i hi ind hm_get
      rw [ha_eq, hrecI] at hcm
      have hcm_eq : cm = memberProjection A i (.indc ind) := (Option.some.inj hcm).symm
      rw [hcm_eq] at hinfo
      have hip_eq : ip = ⟨i.toUInt64, A⟩ := (Ixon.ConstantInfo.iPrj.inj hinfo).symm
      rw [hip_eq] at hcb' hind'
      have hcb_eq : cb' = cb := Option.some.inj (hcb'.symm.trans hcb)
      subst hcb_eq
      have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
      subst hms_eq
      have hi_u64 : i.toUInt64.toNat = i :=
        UInt64.toNat_ofNat_of_lt (by change i < 2 ^ 64; omega)
      rw [hi_u64] at hind'
      have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hind'.symm.trans hm_get))
      subst ind'
      exact hcert.elim fun d => by
        obtain ⟨ind_d, hind_d, hnp_d, _, hnidx_d⟩ := d.ms_indc i hi
        have hind_d_eq : ind_d = ind := Ixon.MutConst.indc.inj (Option.some.inj (hind_d.symm.trans hm_get))
        subst ind_d
        obtain ⟨cvM, capsM, bsM, sM, _, hfM, -, hstM, -, -, -⟩ := d.member_syn i hi
        have hcv_eq : cvM = cv :=
          (ConstantInfo.indInfo.inj (Option.some.inj (hfM.symm.trans (ha_eq ▸ hf)))).1
        have hni_eq : d.nIdxs.getD i 0 = ind.indices.toNat := by
          rw [List.getD_eq_getElem?_getD, hnidx_d]; rfl
        rw [← hcv_eq, hnp_d, ← hni_eq]
        exact formerSort_of_stripPis_ibf hstM cvM.levelParams
    · exact h.ind_former_sort ho hnr hcm hinfo hcb' hms' hind'

end IxVM.Refinement.Typing
