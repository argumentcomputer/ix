module

public import IxCK.Kernel.Cached.Installed
public import IxCK.Kernel.Tier.Check
import IxCK.Kernel.Verify.Cached.PushChain
import IxCK.Kernel.Verify.InstList
import IxCK.Kernel.Verify.AbstractRange
import IxCK.Kernel.Verify.Cached.GuardsC
import IxCK.Kernel.Verify.Cached.KnotCongr
import IxCK.Kernel.Verify.Cached.KnotExt
import IxCK.Kernel.Verify.Cached.KnotExt.EnvClosed
import IxCK.Kernel.Verify.Cached.Overlay
import IxCK.Kernel.Verify.Cached.BlockExt
import all Init.Util
import all IxCK.Kernel.Cached.CoreC
import all Std.Data.HashMap.Basic
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.Defs

/-! # Wave-Parallel Phase A (`installParIO`) & Two-Phase Parallel Tier Check (`checkTierParIO`)

1. **`installParIO`**: Accelerates Phase A (`Ix.Kernel.Cached.InstallRun`) by
   pre-annotating separable value declarations (`.thmDecl`, `.defnDecl`,
   `.opaqueDecl`) in parallel across `workers` tasks in look-ahead windows
   against an immutable prefix snapshot `feSnap`, using a pure structural
   mirror (`annotPure`) proved monotone under `PushChain` (`FEnvExt`) and equal
   to `(coreKnotI .verified fe checkFuel).annotate`. Non-separable declarations
   (`.indDecl`, `.basisDecl`, `.axiomDecl`, `.quotDecl`, pinned `Nat` ops) and
   expressions with `.letE`/`.proj` or unknown `typeSortPW`/`proofPW` fall back
   seamlessly to `annotDeclStep`, producing an exact kernel-verified
   `Ix.Kernel.Cached.InstalledEnv .verified ev ds.toList core` plus
   `fe = mkFEnv fe.env` and `NodupNames fe.env`.

2. **`checkTierParIO`**: Splits `Ix.Kernel.Tier.checkTierC` into a fast serial
   header-install pass and a parallel value/sort checking pass across `workers`
   tasks against `feFinal.restrictTo vis`, proved equal to
   `Ix.Kernel.Tier.checkTierC` via `PushChain`, `mkFEnv_find?_visibleBelow`,
   and `KnotCongr`. On any error, falls back to sequential `checkTierC` so
   error precedence and messages remain 100% identical. -/

public section

namespace Ix.KernelCheck.PhaseAPar

open Ix.Kernel Ix.Kernel.Cached Ix.Kernel.Tier

local instance {α : Type} : Nonempty (α → BaseIO α) := ⟨pure⟩

private def markPersistentAny {α : Type} (x : α) : BaseIO Unit := do
  let _ ← unsafe Runtime.markPersistent x
  pure ()

/-! ## `FEnvExt`: Lookup Monotonicity Across `PushChain` -/

/-- `fe₂` extends `fe₁` monotonically on `find?`. -/
def FEnvExt (fe₁ fe₂ : FEnv .anon) : Prop :=
  ∀ k ci, fe₁.find? k = some ci → fe₂.find? k = some ci

theorem FEnvExt.refl (fe : FEnv .anon) : FEnvExt fe fe :=
  fun _ _ h => h

private theorem list_find?_append_of_nodup {k : Key .anon} {ci : ConstantInfo .anon} :
    ∀ (new base : List (ConstantInfo .anon)),
      ((new ++ base).map (·.name)).Nodup →
      base.find? (·.name == k) = some ci →
      (new ++ base).find? (·.name == k) = some ci
  | [], _, _, hb => hb
  | c :: rest, base, hnd, hb => by
    rw [List.cons_append, List.map_cons, List.nodup_cons] at hnd
    have hmem : ci ∈ base := List.mem_of_find?_eq_some hb
    have hkeq : (ci.name == k) = true :=
      List.find?_some (p := fun (x : ConstantInfo .anon) => x.name == k) hb
    have hcn : c.name ≠ k := by
      intro heq
      have hk : k ∈ ((rest ++ base).map (·.name)) :=
        List.mem_map.mpr ⟨ci, List.mem_append_right rest hmem, eq_of_beq hkeq⟩
      exact hnd.1 (heq ▸ hk)
    have hbeq : (c.name == k) = false := beq_false_of_ne hcn
    rw [List.cons_append, List.find?_cons, hbeq]
    exact list_find?_append_of_nodup rest base hnd.2 hb

private theorem FEnvExt.of_pushChain {feSnap fe : FEnv .anon}
    (hSnap : PushChain Env.empty feSnap) (hStep : PushChain feSnap.env fe) :
    FEnvExt feSnap fe := by
  intro k ci hfind
  rw [hSnap.find? k] at hfind
  rw [hStep.find? k]
  obtain ⟨new, hnew⟩ := hStep.2.1
  have hnd : NodupNames fe.env := hStep.2.2 (hSnap.2.2 List.nodup_nil)
  unfold NodupNames at hnd
  unfold Env.find? at hfind ⊢
  rw [hnew] at hnd ⊢
  exact list_find?_append_of_nodup new feSnap.env.consts hnd hfind

private theorem natIndOk_none : natIndOk (none : Option (ConstantInfo .anon)) = false := rfl
private theorem natZeroOk_none : natZeroOk (none : Option (ConstantInfo .anon)) = false := rfl
private theorem natSuccOk_none : natSuccOk (none : Option (ConstantInfo .anon)) = false := rfl
private theorem stringTyOk_none : stringTyOk (none : Option (ConstantInfo .anon)) = false := rfl
private theorem stringOfListTyOk_none : stringOfListTyOk (none : Option (ConstantInfo .anon)) = false := rfl
private theorem listTyOk_none : listTyOk (none : Option (ConstantInfo .anon)) = false := rfl
private theorem listNilTyOk_none : listNilTyOk (none : Option (ConstantInfo .anon)) = false := rfl
private theorem listConsTyOk_none : listConsTyOk (none : Option (ConstantInfo .anon)) = false := rfl
private theorem charTyOk_none : charTyOk (none : Option (ConstantInfo .anon)) = false := rfl
private theorem charOfNatTyOk_none : charOfNatTyOk (none : Option (ConstantInfo .anon)) = false := rfl

private theorem optPred_mono {f : Option (ConstantInfo .anon) → Bool}
    (hnone : f none = false) {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    (k : Key .anon) (h : f (fe₁.find? k) = true) : f (fe₂.find? k) = true := by
  cases hf : fe₁.find? k with
  | none => rw [hf, hnone] at h; cases h
  | some ci => rw [hExt k ci hf]; rw [hf] at h; exact h

private theorem natLitSupportedF_mono' {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    (h : natLitSupportedF fe₁ = true) : natLitSupportedF fe₂ = true := by
  unfold natLitSupportedF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨optPred_mono natIndOk_none hExt _ h.1.1,
          optPred_mono natZeroOk_none hExt _ h.1.2⟩,
         optPred_mono natSuccOk_none hExt _ h.2⟩

private theorem strLitSupportedF_mono' {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    (h : strLitSupportedF fe₁ = true) : strLitSupportedF fe₂ = true := by
  unfold strLitSupportedF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨natLitSupportedF_mono' hExt h.1.1.1.1.1.1.1,
               optPred_mono stringTyOk_none hExt _ h.1.1.1.1.1.1.2⟩,
              optPred_mono stringOfListTyOk_none hExt _ h.1.1.1.1.1.2⟩,
             optPred_mono listTyOk_none hExt _ h.1.1.1.1.2⟩,
            optPred_mono listNilTyOk_none hExt _ h.1.1.1.2⟩,
           optPred_mono listConsTyOk_none hExt _ h.1.1.2⟩,
          optPred_mono charTyOk_none hExt _ h.1.2⟩,
         optPred_mono charOfNatTyOk_none hExt _ h.2⟩

private theorem headTypePW_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {e : Expr .anon} {n : Nat} {pw : PropWhen}
    (h : headTypePW fe₁.find? e n = some pw) : headTypePW fe₂.find? e n = some pw := by
  cases e with
  | const I us =>
    unfold headTypePW at h ⊢
    dsimp only at h ⊢
    cases hf : fe₁.find? I with
    | none => simp [hf] at h
    | some ci =>
      rw [hf] at h
      rw [hExt I ci hf]
      exact h
  | fvar _ _ => exact h
  | _ => cases h

private theorem typeSortPW_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {T : Expr .anon} {pw : PropWhen}
    (h : typeSortPW fe₁.find? T = some pw) : typeSortPW fe₂.find? T = some pw := by
  unfold typeSortPW at h ⊢
  cases T with
  | forallE _ _ _ => exact h
  | sort _ => exact h
  | _ => exact headTypePW_mono hExt h

private theorem headProofPW_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {e : Expr .anon} {pw : PropWhen}
    (h : headProofPW fe₁.find? e = some pw) : headProofPW fe₂.find? e = some pw := by
  cases e with
  | const c us =>
    unfold headProofPW at h ⊢
    dsimp only at h ⊢
    cases hf : fe₁.find? c with
    | none => simp [hf] at h
    | some ci =>
      rw [hf] at h
      rw [hExt c ci hf]
      dsimp only at h ⊢
      by_cases ht : ci.isTowerEntry = true
      · simp [ht] at h
      · simp only [ht] at h ⊢
        by_cases hl : us.length = ci.toConstantVal.levelParams.length
        · simp only [hl, ↓reduceIte] at h ⊢
          cases hts : typeSortPW fe₁.find? ci.toConstantVal.type with
          | none => simp [hts] at h
          | some pw₀ =>
            rw [hts] at h
            rw [typeSortPW_mono hExt hts]
            exact h
        · simp [hl] at h
  | fvar _ ty => exact typeSortPW_mono hExt h
  | sort _ | forallE _ _ _ | lit _ => exact h
  | _ => cases h

private theorem proofPW_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {a : Expr .anon} {pw : PropWhen}
    (h : proofPW fe₁.find? a = some pw) : proofPW fe₂.find? a = some pw := by
  unfold proofPW at h ⊢
  cases a with
  | lam _ _ _ => exact h
  | _ => exact headProofPW_mono hExt h

private theorem isSome_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    (k : Key .anon) (h : (fe₁.find? k).isSome = true) : (fe₂.find? k).isSome = true :=
  optPred_mono rfl hExt k h

private theorem constsResolveFP_mono' {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂) :
    ∀ (e : Expr .anon), constsResolveFP fe₁ e = true → constsResolveFP fe₂ e = true
  | .bvar _, _ | .sort _, _ => rfl
  | .lit (.natVal _), h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨isSome_mono hExt _ h.1.1, isSome_mono hExt _ h.1.2⟩, isSome_mono hExt _ h.2⟩
  | .lit (.strVal _), h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨isSome_mono hExt _ h.1.1.1.1.1.1.1.1.1,
                   isSome_mono hExt _ h.1.1.1.1.1.1.1.1.2⟩,
                  isSome_mono hExt _ h.1.1.1.1.1.1.1.2⟩,
                 isSome_mono hExt _ h.1.1.1.1.1.1.2⟩,
                isSome_mono hExt _ h.1.1.1.1.1.2⟩,
               isSome_mono hExt _ h.1.1.1.1.2⟩,
              isSome_mono hExt _ h.1.1.1.2⟩,
             isSome_mono hExt _ h.1.1.2⟩,
            isSome_mono hExt _ h.1.2⟩,
           isSome_mono hExt _ h.2⟩
  | .const n _, h => by
    unfold constsResolveFP at h ⊢
    exact isSome_mono hExt n h
  | .fvar _ ty, h => constsResolveFP_mono' hExt ty h
  | .app f a, h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨constsResolveFP_mono' hExt f h.1, constsResolveFP_mono' hExt a h.2⟩
  | .lam ty body _, h | .forallE ty body _, h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨constsResolveFP_mono' hExt ty h.1, constsResolveFP_mono' hExt body h.2⟩
  | .letE ty val body _, h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨constsResolveFP_mono' hExt ty h.1.1, constsResolveFP_mono' hExt val h.1.2⟩,
           constsResolveFP_mono' hExt body h.2⟩
  | .proj sn _ sub, h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨isSome_mono hExt sn h.1, constsResolveFP_mono' hExt sub h.2⟩

private theorem findProj?_mono' {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {T : Key .anon} {i : Nat} {entry : ProjEntry .anon}
    (h : fe₁.findProj? T i = some entry) : fe₂.findProj? T i = some entry := by
  unfold FEnv.findProj? at h ⊢
  cases hf : fe₁.find? (projTableName T) with
  | none => simp [hf] at h
  | some ci =>
    rw [hf] at h
    rw [hExt _ ci hf]
    exact h

/-- Recognize a guaranteed-WHNF-stuck inductive type `sn` (bare or applied) in `fe`
so `.proj sn i (.fvar idx ty)` can be validated purely without modifying `CState`. -/
private def isStuckIndTy (fe : FEnv .anon) (sn : Key .anon) (ty : Expr .anon) : Bool :=
  match ty with
  | .const c _ =>
    c == sn && match fe.find? c with | some (.indInfo ..) => true | _ => false
  | .app f _ =>
    match Expr.getAppFn f with
    | .const c us =>
      c == sn &&
      (match fe.find? c with | some (.indInfo ..) => true | _ => false) &&
      (!us.isEmpty || (c != .role .natSucc && (NatBinOp.ofKey? c).isNone))
    | _ => false
  | _ => false

private theorem isStuckIndTy_spec {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {sn : Key .anon} {ty : Expr .anon} (h : isStuckIndTy fe₁ sn ty = true) :
    isWhnfStuck fe₂ ty = true ∧ ∃ us, Expr.getAppFn ty = .const sn us := by
  cases ty with
  | const c us =>
    unfold isStuckIndTy at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hind⟩ := h
    cases hf : fe₁.find? c with
    | none => simp [hf] at hind
    | some ci =>
      cases ci with
      | indInfo cv nP =>
        have hf2 := hExt c _ hf
        refine ⟨?_, us, rfl⟩
        simp only [isWhnfStuck, hf2]
      | _ => simp [hf] at hind
  | app f a =>
    unfold isStuckIndTy at h
    dsimp only at h
    cases hfn : Expr.getAppFn f with
    | const c us =>
      rw [hfn] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hind⟩, hnat⟩ := h
      cases hf : fe₁.find? c with
      | none => simp [hf] at hind
      | some ci =>
        cases ci with
        | indInfo cv nP =>
          have hf2 := hExt c _ hf
          refine ⟨?_, us, by simp [Expr.getAppFn, hfn]⟩
          simp only [isWhnfStuck, hfn, hf2]
          rcases Bool.or_eq_true _ _ |>.mp hnat with hus | hcn
          · simp [hus]
          · simp only [Bool.and_eq_true, bne_iff_ne] at hcn
            by_cases hus2 : (!us.isEmpty) = true
            · simp [hus2]
            · simp only [hus2, Bool.false_eq_true, ↓reduceIte]
              split
              · exact absurd rfl hcn.1
              · exact hcn.2
        | _ => simp [hf] at hind
    | _ => rw [hfn] at h; cases h
  | _ => simp [isStuckIndTy] at h

theorem constsResolveFC_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {e : Expr .anon} (h : constsResolveFC fe₁ e = true) : constsResolveFC fe₂ e = true := by
  unfold constsResolveFC at h ⊢
  rw [Expr.resBool_eq] at h ⊢
  exact constsResolveFP_mono' hExt e h

/-! ## Untrusted Window-Local Hints + O(1) Commit-Time Validator (`CommitCheck`) -/

/-- Minimal commit-time side checks emitted when `annotPure` resolves a
same-window constant's `PropWhen` or structure projection via untrusted
`WinHints`. Validated in O(1) against live `fe` at commit time. -/
private inductive CommitCheck where
  | piPW (e : Expr .anon) (pw : PropWhen)
  | lamPW (e : Expr .anon) (pw : PropWhen)
  | projFvar (sn : Key .anon) (i : Nat) (ty : Expr .anon)
  | hasConst (k : Key .anon)

private def CommitCheck.holds (fe : FEnv .anon) : CommitCheck → Bool
  | .piPW e pw => typeSortPWF fe e == some pw
  | .lamPW e pw => proofPWF fe e == some pw
  | .projFvar sn i ty =>
    isStuckIndTy fe sn ty &&
    match fe.findProj? sn i with
    | some entry => (Expr.getAppArgsC ty).length == entry.numParams
    | none => false
  | .hasConst k => (fe.find? k).isSome

private def checksHold (fe : FEnv .anon) (cs : List CommitCheck) : Bool :=
  cs.all (CommitCheck.holds fe)

private theorem checksHold_cons (fe : FEnv .anon) (c : CommitCheck) (cs : List CommitCheck) :
    checksHold fe (c :: cs) = (c.holds fe && checksHold fe cs) :=
  List.all_cons

private theorem natLitSupportedF_congr {fe₁ fe₂ : FEnv .anon} (h : fe₁.find? = fe₂.find?) :
    natLitSupportedF fe₁ = natLitSupportedF fe₂ := by
  unfold natLitSupportedF; rw [h]

private theorem strLitSupportedF_congr {fe₁ fe₂ : FEnv .anon} (h : fe₁.find? = fe₂.find?) :
    strLitSupportedF fe₁ = strLitSupportedF fe₂ := by
  unfold strLitSupportedF natLitSupportedF; rw [h]

private theorem optPred_isSome {f : Option (ConstantInfo .anon) → Bool}
    (hnone : f none = false) {o : Option (ConstantInfo .anon)} (h : f o = true) :
    o.isSome = true := by
  cases o with
  | none => rw [hnone] at h; cases h
  | some _ => rfl

private theorem natLitSupportedF_imp_constsResolve {fe : FEnv .anon}
    (h : natLitSupportedF fe = true) (n : Nat) :
    constsResolveFP fe (.lit (.natVal n)) = true := by
  unfold natLitSupportedF at h
  simp only [Bool.and_eq_true] at h
  unfold constsResolveFP
  simp only [Bool.and_eq_true]
  exact ⟨⟨optPred_isSome natIndOk_none h.1.1, optPred_isSome natZeroOk_none h.1.2⟩,
         optPred_isSome natSuccOk_none h.2⟩

private theorem strLitSupportedF_imp_constsResolve {fe : FEnv .anon}
    (h : strLitSupportedF fe = true) (s : String) :
    constsResolveFP fe (.lit (.strVal s)) = true := by
  unfold strLitSupportedF natLitSupportedF at h
  simp only [Bool.and_eq_true] at h
  unfold constsResolveFP
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨optPred_isSome natIndOk_none h.1.1.1.1.1.1.1.1.1,
                 optPred_isSome natZeroOk_none h.1.1.1.1.1.1.1.1.2⟩,
                optPred_isSome natSuccOk_none h.1.1.1.1.1.1.1.2⟩,
               optPred_isSome stringTyOk_none h.1.1.1.1.1.1.2⟩,
              optPred_isSome stringOfListTyOk_none h.1.1.1.1.1.2⟩,
             optPred_isSome listTyOk_none h.1.1.1.1.2⟩,
            optPred_isSome listNilTyOk_none h.1.1.1.2⟩,
           optPred_isSome listConsTyOk_none h.1.1.2⟩,
          optPred_isSome charTyOk_none h.1.2⟩,
         optPred_isSome charOfNatTyOk_none h.2⟩

private theorem isStuckIndTy_find?_isSome {fe : FEnv .anon} {sn : Key .anon} {ty : Expr .anon}
    (h : isStuckIndTy fe sn ty = true) : (fe.find? sn).isSome = true := by
  cases ty with
  | const c _ =>
    unfold isStuckIndTy at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hind⟩ := h
    cases hf : fe.find? c with
    | none => simp [hf] at hind
    | some _ => rfl
  | app f _ =>
    unfold isStuckIndTy at h
    dsimp only at h
    cases hfn : Expr.getAppFn f with
    | const c _ =>
      rw [hfn] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hind⟩, _⟩ := h
      cases hf : fe.find? c with
      | none => simp [hf] at hind
      | some _ => rfl
    | _ => rw [hfn] at h; cases h
  | _ => simp [isStuckIndTy] at h

private theorem reuseAppWith_eq' (orig f a f' a' : Expr .anon) (h : orig = .app f a) :
    reuseAppWith orig f a f' a' h = Expr.app f' a' :=
  Subtype.property (withExprEq (c := Expr.app f' a') f _)

private theorem reuseProjWith_eq' (orig : Expr .anon) (sn : Key .anon) (i : Nat)
    (pe e' : Expr .anon) (h : orig = .proj sn i pe) :
    reuseProjWith orig sn i pe e' h = Expr.proj sn i e' :=
  Subtype.property (withExprEq (c := Expr.proj sn i e') pe _)

private theorem reuseLam_eq' (orig ty' b' : Expr .anon) (mb' : BinderMeta) :
    reuseLam orig ty' b' mb' = Expr.lam ty' b' mb' := by
  cases orig <;> try rfl
  case lam ty b mb =>
    unfold reuseLam
    dsimp only
    split
    · exact Subtype.property (withExprEq (c := Expr.lam ty' b' mb') ty _)
    · rfl

private theorem reuseForallE_eq' (orig ty' b' : Expr .anon) (mb' : BinderMeta) :
    reuseForallE orig ty' b' mb' = Expr.forallE ty' b' mb' := by
  cases orig <;> try rfl
  case forallE ty b mb =>
    unfold reuseForallE
    dsimp only
    split
    · exact Subtype.property (withExprEq (c := Expr.forallE ty' b' mb') ty _)
    · rfl

private theorem cstate_with_annotC_self (s : CState .anon) :
    { s with annotC := s.annotC } = s := by
  cases s; rfl

private theorem cstate_with_annotC_with (s : CState .anon)
    (m₁ m₂ : FlatExprMap .anon) :
    { { s with annotC := m₁ } with annotC := m₂ } = { s with annotC := m₂ } := by
  cases s; rfl

/-- All free-variable type annotations inside `e` satisfy `constsResolveFP fe`. -/
private def fvarsRes (fe : FEnv .anon) : Expr .anon → Bool
  | .fvar _ ty => constsResolveFP fe ty
  | .app f a | .lam f a _ | .forallE f a _ => fvarsRes fe f && fvarsRes fe a
  | .letE t v b _ => fvarsRes fe t && fvarsRes fe v && fvarsRes fe b
  | .proj _ _ s => fvarsRes fe s
  | _ => true

private theorem fvarsRes_of_hasFvar_false (fe : FEnv .anon) :
    ∀ (e : Expr .anon), e.hasFvar = false → fvarsRes fe e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h => by simp [Expr.hasFvar] at h
  | .app f a, h | .lam f a _, h | .forallE f a _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [fvarsRes, fvarsRes_of_hasFvar_false fe f h.1, fvarsRes_of_hasFvar_false fe a h.2,
      Bool.and_self]
  | .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [fvarsRes, fvarsRes_of_hasFvar_false fe t h.1.1, fvarsRes_of_hasFvar_false fe v h.1.2,
      fvarsRes_of_hasFvar_false fe b h.2, Bool.and_self]
  | .proj _ _ s, h => by
    simp only [Expr.hasFvar] at h
    exact fvarsRes_of_hasFvar_false fe s h

private theorem fvarsRes_instantiate1 {fe : FEnv .anon} {v : Expr .anon}
    (hv : fvarsRes fe v = true) :
    ∀ (e : Expr .anon) (d : Nat), fvarsRes fe e = true →
      fvarsRes fe (Expr.instantiate1 e v d) = true
  | .bvar i, d, _ => by
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, d, h | .lam f a _, d, h | .forallE f a _, d, h => by
    simp only [fvarsRes, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, fvarsRes, Bool.and_eq_true]
    exact ⟨fvarsRes_instantiate1 hv f _ h.1, fvarsRes_instantiate1 hv a _ h.2⟩
  | .letE t v0 b _, d, h => by
    simp only [fvarsRes, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, fvarsRes, Bool.and_eq_true]
    exact ⟨⟨fvarsRes_instantiate1 hv t _ h.1.1, fvarsRes_instantiate1 hv v0 _ h.1.2⟩,
           fvarsRes_instantiate1 hv b _ h.2⟩
  | .proj _ _ s, d, h => fvarsRes_instantiate1 hv s d h

private theorem fvarsRes_instantiate1C {fe : FEnv .anon} {e v : Expr .anon} {d : Nat}
    (he : fvarsRes fe e = true) (hv : fvarsRes fe v = true) :
    fvarsRes fe (Expr.instantiate1C e v d) = true := by
  rw [Expr.instantiate1C_spec]
  exact fvarsRes_instantiate1 hv e d he

private theorem fvarsRes_instantiateList {fe : FEnv .anon} {vs : List (Expr .anon)}
    {e : Expr .anon} {d : Nat}
    (he : fvarsRes fe e = true) (hvs : ∀ v ∈ vs, fvarsRes fe v = true) :
    fvarsRes fe (Expr.instantiateList e vs d) = true := by
  induction vs generalizing d with
  | nil => rw [Expr.instantiateList_nil]; exact he
  | cons v vs ih =>
    rw [Expr.instantiateList_cons]
    exact fvarsRes_instantiate1 (hvs v List.mem_cons_self) _ d
      (ih fun x hx => hvs x (List.mem_cons_of_mem v hx))

private theorem fvarsRes_instantiateRev {fe : FEnv .anon} {e : Expr .anon}
    {vs : Array (Expr .anon)} {d : Nat}
    (he : fvarsRes fe e = true) (hvs : ∀ v ∈ vs.toList, fvarsRes fe v = true) :
    fvarsRes fe (Expr.instantiateRev e vs d) = true := by
  rw [Expr.instantiateRev_spec]
  exact fvarsRes_instantiateList he fun v hv => hvs v (List.mem_reverse.mp hv)

private theorem allLP_instantiate1 {lps : List LevelParam} {v : Expr .anon}
    (hv : v.allLevelParamsDefined lps = true) :
    ∀ (e : Expr .anon) (d : Nat), e.allLevelParamsDefined lps = true →
      (Expr.instantiate1 e v d).allLevelParamsDefined lps = true
  | .bvar i, d, _ => by
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨allLP_instantiate1 hv f d h.1, allLP_instantiate1 hv a d h.2⟩
  | .lam t b _, d, h | .forallE t b _, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLP_instantiate1 hv t d h.1.1, allLP_instantiate1 hv b (d + 1) h.1.2⟩, h.2⟩
  | .letE t v0 b _, d, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLP_instantiate1 hv t d h.1.1, allLP_instantiate1 hv v0 d h.1.2⟩,
           allLP_instantiate1 hv b (d + 1) h.2⟩
  | .proj _ _ s, d, h => allLP_instantiate1 hv s d h

private theorem allLP_instantiate1C {lps : List LevelParam} {e v : Expr .anon} {d : Nat}
    (he : e.allLevelParamsDefined lps = true) (hv : v.allLevelParamsDefined lps = true) :
    (Expr.instantiate1C e v d).allLevelParamsDefined lps = true := by
  rw [Expr.instantiate1C_spec]
  exact allLP_instantiate1 hv e d he

private theorem allLP_instantiateList {lps : List LevelParam} {vs : List (Expr .anon)}
    {e : Expr .anon} {d : Nat}
    (he : e.allLevelParamsDefined lps = true)
    (hvs : ∀ v ∈ vs, v.allLevelParamsDefined lps = true) :
    (Expr.instantiateList e vs d).allLevelParamsDefined lps = true := by
  induction vs generalizing d with
  | nil => rw [Expr.instantiateList_nil]; exact he
  | cons v vs ih =>
    rw [Expr.instantiateList_cons]
    exact allLP_instantiate1 (hvs v List.mem_cons_self) _ d
      (ih fun x hx => hvs x (List.mem_cons_of_mem v hx))

private theorem allLP_instantiateRev {lps : List LevelParam} {e : Expr .anon}
    {vs : Array (Expr .anon)} {d : Nat}
    (he : e.allLevelParamsDefined lps = true)
    (hvs : ∀ v ∈ vs.toList, v.allLevelParamsDefined lps = true) :
    (Expr.instantiateRev e vs d).allLevelParamsDefined lps = true := by
  rw [Expr.instantiateRev_spec]
  exact allLP_instantiateList he fun v hv => hvs v (List.mem_reverse.mp hv)

private theorem allLP_abstract1 {lps : List LevelParam} (d : Nat) :
    ∀ (e : Expr .anon) (k : Nat), e.allLevelParamsDefined lps = true →
      (Expr.abstract1 e d k).allLevelParamsDefined lps = true
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .fvar _ _, _, h => by
    unfold Expr.abstract1
    split
    · rfl
    · exact h
  | .app f a, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨allLP_abstract1 d f k h.1, allLP_abstract1 d a k h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLP_abstract1 d t k h.1.1, allLP_abstract1 d b (k + 1) h.1.2⟩, h.2⟩
  | .letE t v b _, k, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨allLP_abstract1 d t k h.1.1, allLP_abstract1 d v k h.1.2⟩,
           allLP_abstract1 d b (k + 1) h.2⟩
  | .proj _ _ s, k, h => allLP_abstract1 d s k h

private theorem allLP_abstract1C {lps : List LevelParam} {e : Expr .anon} {d k : Nat}
    (he : e.allLevelParamsDefined lps = true) :
    (Expr.abstract1C e d k).allLevelParamsDefined lps = true := by
  rw [Expr.abstract1C_spec]
  exact allLP_abstract1 d e k he

private theorem allLP_abstractRange {lps : List LevelParam} (d : Nat) :
    ∀ (k : Nat) (e : Expr .anon) (c : Nat), e.allLevelParamsDefined lps = true →
      (Expr.abstractRange e d k c).allLevelParamsDefined lps = true
  | 0, e, c, he => by rw [abstractRange_zero]; exact he
  | k + 1, e, c, he => by
    rw [abstractRange_succ]
    exact allLP_abstractRange d k _ (c + 1) (allLP_abstract1 (d + k) e c he)

private theorem allLP_abstractRangeC {lps : List LevelParam} {e : Expr .anon} {d k c : Nat}
    (he : e.allLevelParamsDefined lps = true) :
    (Expr.abstractRangeC e d k c).allLevelParamsDefined lps = true := by
  rw [Expr.abstractRangeC_spec]
  exact allLP_abstractRange d k e c he

/-- Zero-allocation-when-empty deduplication set for same-window `.hasConst` checks. -/
@[inline] private def missContains (miss : @& Option (Std.HashSet (Key .anon)))
    (k : Key .anon) : Bool :=
  match miss with
  | none => false
  | some s => s.contains k

@[inline] private def missInsert (miss : Option (Std.HashSet (Key .anon)))
    (k : Key .anon) : Option (Std.HashSet (Key .anon)) :=
  match miss with
  | none => some ((Std.HashSet.emptyWithCapacity 8).insert k)
  | some s => some (s.insert k)

private abbrev AnnotMp := FlatExprMap .anon
private abbrev MissSet := Option (Std.HashSet (Key .anon))

private def MissInv (miss : MissSet) (chks : List CommitCheck) : Prop :=
  ∀ k, missContains miss k = true → ∀ fe₂, checksHold fe₂ chks = true → (fe₂.find? k).isSome = true

private theorem MissInv.none_nil (chks : List CommitCheck) : MissInv none chks :=
  fun _ h => by cases h

private theorem MissInv.weaken {miss : MissSet} {c₁ c₂ : List CommitCheck}
    (h : MissInv miss c₁) (hSub : ∀ fe₂, checksHold fe₂ c₂ = true → checksHold fe₂ c₁ = true) :
    MissInv miss c₂ :=
  fun k hk fe₂ hc => h k hk fe₂ (hSub fe₂ hc)

private theorem MissInv.insert_hasConst {miss : MissSet}
    {chks : List CommitCheck} {n : Key .anon} (h : MissInv miss chks) :
    MissInv (missInsert miss n) (.hasConst n :: chks) := by
  intro k hk fe₂ hc
  rw [checksHold_cons, Bool.and_eq_true] at hc
  cases miss with
  | none =>
    simp only [missInsert, missContains, Std.HashSet.contains_insert,
      Std.HashSet.contains_emptyWithCapacity, Bool.or_false] at hk
    rw [← beq_iff_eq.mp hk]
    exact hc.1
  | some s =>
    simp only [missInsert, missContains, Std.HashSet.contains_insert, Bool.or_eq_true] at hk
    rcases hk with hEq | hOld
    · rw [← beq_iff_eq.mp hEq]; exact hc.1
    · exact h k hOld fe₂ hc.2

private def AnnotMapInv (fe₁ : FEnv .anon) (lps : List LevelParam)
    (mp : AnnotMp) (chks : List CommitCheck) : Prop :=
  ∀ (k v : Expr .anon), mp.Mem k v →
    v.allLevelParamsDefined lps = true ∧
    ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → constsResolveFP fe₂ v = true

private theorem AnnotMapInv.empty (fe₁ : FEnv .anon) (lps : List LevelParam)
    (chks : List CommitCheck) : AnnotMapInv fe₁ lps {} chks :=
  fun _ _ h => absurd h FlatExprMap.not_mem_empty

private theorem AnnotMapInv.weaken {fe₁ : FEnv .anon} {lps : List LevelParam}
    {mp : AnnotMp} {c₁ c₂ : List CommitCheck}
    (h : AnnotMapInv fe₁ lps mp c₁)
    (hSub : ∀ fe₂, checksHold fe₂ c₂ = true → checksHold fe₂ c₁ = true) :
    AnnotMapInv fe₁ lps mp c₂ :=
  fun k v hkv => ⟨(h k v hkv).1, fun fe₂ hExt hc => (h k v hkv).2 fe₂ hExt (hSub fe₂ hc)⟩

private theorem AnnotMapInv.insert {fe₁ : FEnv .anon} {lps : List LevelParam}
    {mp : AnnotMp} {chks : List CommitCheck}
    {e r : Expr .anon} (h : AnnotMapInv fe₁ lps mp chks)
    (hLp : r.allLevelParamsDefined lps = true)
    (hr : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → constsResolveFP fe₂ r = true) :
    AnnotMapInv fe₁ lps (mp.insert e r) chks := by
  intro k v hkv
  rcases FlatExprMap.mem_insert hkv with ⟨_, rfl⟩ | hOld
  · exact ⟨hLp, hr⟩
  · exact h k v hOld

private theorem hashMap_containsThenInsertIfNew_eq {α β : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α β) (a : α) (b : β) :
    (m.containsThenInsertIfNew a b).1 = m.contains a ∧
    ((m.containsThenInsertIfNew a b).1 = false → (m.containsThenInsertIfNew a b).2 = m.insert a b) ∧
    ((m.containsThenInsertIfNew a b).1 = true → (m.containsThenInsertIfNew a b).2 = m) := by
  rcases m with ⟨⟨⟨sz, bkts⟩, wf⟩⟩
  unfold Std.HashMap.containsThenInsertIfNew Std.HashMap.contains Std.HashMap.insert
    Std.DHashMap.containsThenInsertIfNew Std.DHashMap.contains Std.DHashMap.insert
    Std.DHashMap.Internal.Raw₀.containsThenInsertIfNew
    Std.DHashMap.Internal.Raw₀.contains
    Std.DHashMap.Internal.Raw₀.insert
  dsimp only
  split
  · next h =>
    refine ⟨h.symm, ?_, fun _ => rfl⟩
    intro hf; cases hf
  · next h =>
    refine ⟨(Bool.eq_false_iff.mpr h).symm, fun _ => rfl, ?_⟩
    intro ht; cases ht

/-- Single-probe freshness check + insert for flat `.anon` environments.
Uses `Std.HashMap.containsThenInsertIfNew` so checking `(fe.find? ci.name).isSome`
and inserting `ci` performs ONE hash probe instead of two, keeping `fe.idx`
uniquely owned for in-place mutation. -/
@[inline] private def pushIfFreshAnon (fe : FEnv .anon) (ci : ConstantInfo .anon) :
    Bool × FEnv .anon :=
  match fe with
  | ⟨env, idx, vis, none, _, _⟩ =>
    let (present, idx') := idx.containsThenInsertIfNew ci.name (vis, ci)
    if present then
      (true, ⟨env, idx', vis, none, none, trivial⟩)
    else
      (false, ⟨⟨ci :: env.consts⟩, idx', vis + 1, none, none, trivial⟩)
  | ⟨env, idx, vis, some ov, fr, hFr⟩ =>
    if (FEnv.find? ⟨env, idx, vis, some ov, fr, hFr⟩ ci.name).isSome then
      (true, ⟨env, idx, vis, some ov, fr, hFr⟩)
    else
      (false, ⟨⟨ci :: env.consts⟩, idx, vis + 1, some (ov.insert ci.name (vis, ci)), fr, hFr⟩)

private theorem pushIfFreshAnon_spec {fe : FEnv .anon} (hCanon : fe = mkFEnv fe.env)
    (ci : ConstantInfo .anon) :
    (pushIfFreshAnon fe ci).1 = (fe.find? ci.name).isSome ∧
    ((pushIfFreshAnon fe ci).1 = false → (pushIfFreshAnon fe ci).2 = fe.push ci) ∧
    ((pushIfFreshAnon fe ci).1 = true → (pushIfFreshAnon fe ci).2 = fe) := by
  have hb : IdxBounded fe := hCanon ▸ IdxBounded.of_mkFEnv fe.env
  have hov : fe.overlay = none := by rw [hCanon]; rfl
  have hfr : fe.frozen = none := by rw [hCanon]; rfl
  rcases fe with ⟨env, idx, vis, ov, fr, hFr⟩
  dsimp only at hov hfr
  subst hov; subst hfr
  have hCont : idx.contains ci.name = (FEnv.find? ⟨env, idx, vis, none, none, hFr⟩ ci.name).isSome := by
    unfold FEnv.find?
    dsimp only
    rw [Std.HashMap.contains_eq_isSome_getElem?]
    cases hget : idx[ci.name]? with
    | none => rfl
    | some p =>
      have hlt : p.1 < vis := hb ci.name p.1 p.2 (by simpa [FEnv.mergedIdxGet?] using hget)
      simp [hlt]
  have hMap := hashMap_containsThenInsertIfNew_eq idx ci.name (vis, ci)
  unfold pushIfFreshAnon FEnv.push
  dsimp only
  cases hp : (idx.containsThenInsertIfNew ci.name (vis, ci)).1 with
  | true =>
    simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hCont, ← hMap.1, hp]
    · intro hf; cases hf
    · intro _; rw [hMap.2.2 hp]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [← hCont, ← hMap.1, hp]
    · intro _; rw [hMap.2.1 hp]
    · intro ht; cases ht

/-- Untrusted window-local signature table built once per wave (`< 0.5ms`) so
`annotPure` can speculatively predict `PropWhen` and structure projections for
constants defined earlier in the SAME wave, then validate each prediction in
O(1) via `CommitCheck.holds` against live `fe` at commit time. -/
private structure WinHints where
  thms : Std.HashSet (Key .anon)
  sigs : Std.HashMap (Key .anon) (ConstantVal .anon)
  indParams : Std.HashMap (Key .anon) (Nat × Nat)

/-- Build `WinHints` and the 3-bucket heavy-first worklist (`indIdxs`, `defnIdxs`,
`thmIdxs`) over `ds[lo..hi)`. Pre-counts bucket sizes so `thms`/`sigs`/`indParams`
are tightly sized (`{}` when empty) and stores already-persistent `ConstantVal`
pointers directly (zero `Prod` allocations). -/
private def WinHints.ofWindowWithBuckets (ds : Array (Declaration .anon)) (lo hi : Nat) :
    WinHints × Array Nat × Array Nat × Array Nat := Id.run do
  let mut nThm : Nat := 0
  let mut nThmIdx : Nat := 0
  let mut nSig : Nat := 0
  let mut nDefn : Nat := 0
  let mut nInd : Nat := 0
  for k in [lo:hi] do
    if hk : k < ds.size then
      match ds[k] with
      | .thmDecl cv _ =>
        nThmIdx := nThmIdx + 1
        match cv.type with
        | .forallE .. => nThm := nThm + 1
        | _ => nSig := nSig + 1
      | .defnDecl .. | .opaqueDecl .. =>
        nDefn := nDefn + 1
        nSig := nSig + 1
      | .axiomDecl _ | .quotDecl .. =>
        nSig := nSig + 1
      | .indDecl block _ =>
        nInd := nInd + 1
        nSig := nSig + block.length
      | _ => pure ()
  let mut thms : Std.HashSet (Key .anon) :=
    if nThm == 0 then {} else Std.HashSet.emptyWithCapacity nThm
  let mut sigs : Std.HashMap (Key .anon) (ConstantVal .anon) :=
    if nSig == 0 then {} else Std.HashMap.emptyWithCapacity nSig
  let mut indParams : Std.HashMap (Key .anon) (Nat × Nat) :=
    if nInd == 0 then {} else Std.HashMap.emptyWithCapacity nInd
  let mut indIdxs : Array Nat := Array.emptyWithCapacity nInd
  let mut defnIdxs : Array Nat := Array.emptyWithCapacity nDefn
  let mut thmIdxs : Array Nat := Array.emptyWithCapacity nThmIdx
  for k in [lo:hi] do
    if hk : k < ds.size then
      match ds[k] with
      | .thmDecl cv _ =>
        thmIdxs := thmIdxs.push k
        match cv.type with
        | .forallE .. => thms := thms.insert cv.name
        | _ => sigs := sigs.insert cv.name cv
      | .defnDecl cv _ _ =>
        sigs := sigs.insert cv.name cv
        if natDivModNames.contains cv.name then indIdxs := indIdxs.push k
        else defnIdxs := defnIdxs.push k
      | .opaqueDecl cv _ =>
        sigs := sigs.insert cv.name cv
        defnIdxs := defnIdxs.push k
      | .axiomDecl cv | .quotDecl _ cv =>
        sigs := sigs.insert cv.name cv
      | .indDecl block _ =>
        indIdxs := indIdxs.push k
        let mut indName? : Option (Key .anon) := none
        let mut indTy? : Option (Expr .anon) := none
        let mut indCount : Nat := 0
        let mut ctorInfo? : Option (Nat × Nat) := none
        let mut ctorCount : Nat := 0
        for ci in block do
          let cv := ci.toConstantVal
          sigs := sigs.insert cv.name cv
          match ci with
          | .indInfo cvT _ =>
            indName? := some cvT.name; indTy? := some cvT.type; indCount := indCount + 1
          | .ctorInfo _ nP nF => ctorInfo? := some (nP, nF); ctorCount := ctorCount + 1
          | _ => pure ()
        if indCount == 1 && ctorCount == 1 then
          if let (some nm, some indTy, some (nP, nF)) := (indName?, indTy?, ctorInfo?) then
            if indTy.piSortTeleLen? == some nP then
              indParams := indParams.insert nm (nP, nF)
      | _ => pure ()
  return ({ thms, sigs, indParams }, indIdxs, defnIdxs, thmIdxs)

/-- Theorem-only half of `WinHints.ofWindowWithBuckets` for parallel split build
on large waves (`winLen ≥ 2048`): builds `thms` and `thmIdxs` independently from
`sigs`/`indParams`/`indIdxs`/`defnIdxs`. -/
private def WinHints.buildThmsPart (ds : Array (Declaration .anon)) (lo hi : Nat) :
    Std.HashSet (Key .anon) × Array Nat := Id.run do
  let mut nThm : Nat := 0
  let mut nThmIdx : Nat := 0
  for k in [lo:hi] do
    if hk : k < ds.size then
      match ds[k] with
      | .thmDecl cv _ =>
        nThmIdx := nThmIdx + 1
        match cv.type with
        | .forallE .. => nThm := nThm + 1
        | _ => pure ()
      | _ => pure ()
  let mut thms : Std.HashSet (Key .anon) :=
    if nThm == 0 then {} else Std.HashSet.emptyWithCapacity nThm
  let mut thmIdxs : Array Nat := Array.emptyWithCapacity nThmIdx
  for k in [lo:hi] do
    if hk : k < ds.size then
      match ds[k] with
      | .thmDecl cv _ =>
        thmIdxs := thmIdxs.push k
        match cv.type with
        | .forallE .. => thms := thms.insert cv.name
        | _ => pure ()
      | _ => pure ()
  return (thms, thmIdxs)

/-- Non-theorem (plus non-`forallE` theorem sigs) half of `WinHints.ofWindowWithBuckets`
for parallel split build on large waves (`winLen ≥ 2048`). -/
private def WinHints.buildSigsPart (ds : Array (Declaration .anon)) (lo hi : Nat) :
    Std.HashMap (Key .anon) (ConstantVal .anon) × Std.HashMap (Key .anon) (Nat × Nat) ×
      Array Nat × Array Nat := Id.run do
  let mut nSig : Nat := 0
  let mut nDefn : Nat := 0
  let mut nInd : Nat := 0
  for k in [lo:hi] do
    if hk : k < ds.size then
      match ds[k] with
      | .thmDecl cv _ =>
        match cv.type with
        | .forallE .. => pure ()
        | _ => nSig := nSig + 1
      | .defnDecl .. | .opaqueDecl .. =>
        nDefn := nDefn + 1
        nSig := nSig + 1
      | .axiomDecl _ | .quotDecl .. =>
        nSig := nSig + 1
      | .indDecl block _ =>
        nInd := nInd + 1
        nSig := nSig + block.length
      | _ => pure ()
  let mut sigs : Std.HashMap (Key .anon) (ConstantVal .anon) :=
    if nSig == 0 then {} else Std.HashMap.emptyWithCapacity nSig
  let mut indParams : Std.HashMap (Key .anon) (Nat × Nat) :=
    if nInd == 0 then {} else Std.HashMap.emptyWithCapacity nInd
  let mut indIdxs : Array Nat := Array.emptyWithCapacity nInd
  let mut defnIdxs : Array Nat := Array.emptyWithCapacity nDefn
  for k in [lo:hi] do
    if hk : k < ds.size then
      match ds[k] with
      | .thmDecl cv _ =>
        match cv.type with
        | .forallE .. => pure ()
        | _ => sigs := sigs.insert cv.name cv
      | .defnDecl cv _ _ =>
        sigs := sigs.insert cv.name cv
        if natDivModNames.contains cv.name then indIdxs := indIdxs.push k
        else defnIdxs := defnIdxs.push k
      | .opaqueDecl cv _ =>
        sigs := sigs.insert cv.name cv
        defnIdxs := defnIdxs.push k
      | .axiomDecl cv | .quotDecl _ cv =>
        sigs := sigs.insert cv.name cv
      | .indDecl block _ =>
        indIdxs := indIdxs.push k
        let mut indName? : Option (Key .anon) := none
        let mut indTy? : Option (Expr .anon) := none
        let mut indCount : Nat := 0
        let mut ctorInfo? : Option (Nat × Nat) := none
        let mut ctorCount : Nat := 0
        for ci in block do
          let cv := ci.toConstantVal
          sigs := sigs.insert cv.name cv
          match ci with
          | .indInfo cvT _ =>
            indName? := some cvT.name; indTy? := some cvT.type; indCount := indCount + 1
          | .ctorInfo _ nP nF => ctorInfo? := some (nP, nF); ctorCount := ctorCount + 1
          | _ => pure ()
        if indCount == 1 && ctorCount == 1 then
          if let (some nm, some indTy, some (nP, nF)) := (indName?, indTy?, ctorInfo?) then
            if indTy.piSortTeleLen? == some nP then
              indParams := indParams.insert nm (nP, nF)
      | _ => pure ()
  return (sigs, indParams, indIdxs, defnIdxs)

private def peelPisToLeaf : Expr .anon → List (Expr .anon) → Expr .anon × List (Expr .anon)
  | .forallE ty body _, bvars => peelPisToLeaf body (ty :: bvars)
  | e, bvars => (e, bvars)

private def peelNPis? : Nat → Expr .anon → Option (Expr .anon)
  | 0, e => some e
  | n + 1, .forallE _ body _ => peelNPis? n body
  | _ + 1, _ => none

/-- Predict `headTypePWF fe leaf.getAppFn leaf.numArgs` for an ALREADY-annotated
expression `leaf` when `typeSortPWF feSnap leaf = none`. Only a same-window
constant head `I ∈ wh.sigs` can flip `typeSortPWF` from `none` to `some pw` at
commit time (`.fvar` does not consult `fe`). -/
private def guessHeadTypePWH (wh : WinHints) (leaf : Expr .anon) : Option PropWhen :=
  match leaf.getAppFn with
  | .const I us =>
    match wh.sigs[I]? with
    | some cv =>
      if us.length == cv.levelParams.length then
        match peelNPis? leaf.numArgs cv.type with
        | some (.sort u) => some (Level.substPW cv.levelParams us (Level.zeronessOf u))
        | _ => none
      else none
    | none => none
  | _ => none

/-- Predict `typeSortPWF fe cv.type` (after `c` is annotated and installed in `fe`)
from `c`'s unannotated `rawTy` in `wh.sigs`. Matches `typeSortPWF` exactly:
`.sort _` and `∀ ..., .sort _` always inhabit `Sort (u+1)` (`some .never`, NEVER
`zeronessOf u`). -/
private def guessRawTypeSortPWH (fe : FEnv .anon) (wh : WinHints) (rawTy : Expr .anon) :
    Option PropWhen :=
  match rawTy with
  | .sort _ => some .never
  | .forallE _ _ mb =>
    if pwWritten mb.pw then some mb.pw
    else
      let (leaf, bvars') := peelPisToLeaf rawTy []
      match leaf with
      | .sort _ => some .never
      | _ =>
        match typeSortPWF fe leaf with
        | some pw => some pw
        | none =>
          match leaf.getAppFn with
          | .const I us =>
            match wh.sigs[I]? with
            | some cvI =>
              if us.length == cvI.levelParams.length then
                match peelNPis? leaf.numArgs cvI.type with
                | some (.sort u) => some (Level.substPW cvI.levelParams us (Level.zeronessOf u))
                | _ => none
              else none
            | none => none
          | .bvar idx =>
            match bvars'[idx]? with
            | some ty =>
              match peelNPis? leaf.numArgs ty with
              | some (.sort u) => some (Level.zeronessOf u)
              | _ => none
            | none => none
          | _ => none
  | _ =>
    match typeSortPWF fe rawTy with
    | some pw => some pw
    | none => guessHeadTypePWH wh rawTy

/-- Predict `proofPWF fe a` for an ALREADY-annotated expression `a` when
`proofPWF feSnap a = none`. -/
private def guessProofPWH (fe : FEnv .anon) (wh : WinHints) (a : Expr .anon) : Option PropWhen :=
  match a.getAppFn with
  | .const c us =>
    if wh.thms.contains c then some (.ifAllZero [])
    else
      match wh.sigs[c]? with
      | some cv =>
        if us.length == cv.levelParams.length then
          (guessRawTypeSortPWH fe wh cv.type).map (Level.substPW cv.levelParams us)
        else none
      | none => none
  | .fvar _ ty => guessHeadTypePWH wh ty
  | _ => none

/-! ## Pure Structural Annotation Mirror (`annotPure`) -/

private def annotateBindersOutPure (mk : Expr .anon → Expr .anon → BinderMeta → Expr .anon)
    (d : Nat) (pw? : Option PropWhen) :
    List (AnnotBinderEntry .anon) → Nat → Expr .anon → Expr .anon
  | [], _, cur => cur
  | (ty', mb) :: rest, j, cur =>
    let tyAbs := Expr.abstractRangeC ty' d j
    let node := mk tyAbs cur (annotBinderMetaI pw? mb)
    annotateBindersOutPure mk d (pw?.map fun _ => (annotBinderMetaI pw? mb).pw) rest (j - 1) node

private def annotateBindersOutPureFast
    (mk : Expr .anon → Expr .anon → Expr .anon → BinderMeta → Expr .anon)
    (d : Nat) (pw? : Option PropWhen) :
    AnnotStkFast .anon → Nat → Expr .anon → Expr .anon
  | .nil, _, cur => cur
  | .cons orig ty' mb rest, j, cur =>
    let tyAbs := Expr.abstractRangeC ty' d j
    let mb' := annotBinderMetaI pw? mb
    let node := mk orig tyAbs cur mb'
    annotateBindersOutPureFast mk d (pw?.map fun _ => mb'.pw) rest (j - 1) node

private theorem annotateBindersOutPureFast_eq
    {mk : Expr .anon → Expr .anon → Expr .anon → BinderMeta → Expr .anon}
    {mk0 : Expr .anon → Expr .anon → BinderMeta → Expr .anon}
    (hmk : ∀ orig ty b mb, mk orig ty b mb = mk0 ty b mb)
    (d : Nat) (pw? : Option PropWhen) :
    ∀ (stk : AnnotStkFast .anon) (j : Nat) (cur : Expr .anon),
      annotateBindersOutPureFast mk d pw? stk j cur =
        annotateBindersOutPure mk0 d pw? stk.toList j cur
  | .nil, _, _ => rfl
  | .cons orig ty' mb rest, j, cur => by
    unfold annotateBindersOutPureFast annotateBindersOutPure AnnotStkFast.toList
    dsimp only
    rw [hmk]
    exact annotateBindersOutPureFast_eq hmk d (pw?.map fun _ => (annotBinderMetaI pw? mb).pw)
      rest (j - 1) _

private theorem annotateBindersOutI_eq_pure
    (mk : Expr .anon → Expr .anon → BinderMeta → Expr .anon)
    (d : Nat) (pw? : Option PropWhen) :
    ∀ (stk : List (AnnotBinderEntry .anon)) (j : Nat) (cur : Expr .anon) (s : CState .anon),
      annotateBindersOutI mk d pw? stk j cur s =
        .ok (annotateBindersOutPure mk d pw? stk j cur, s)
  | [], _, _, _ => rfl
  | (ty', mb) :: rest, j, cur, s => by
    unfold annotateBindersOutI annotateBindersOutPure
    dsimp only [abstractRangeM, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
    exact annotateBindersOutI_eq_pure mk d (pw?.map fun _ => (annotBinderMetaI pw? mb).pw)
      rest (j - 1) (mk (Expr.abstractRangeC ty' d j) cur (annotBinderMetaI pw? mb)) s

private def StkRes (fe : FEnv .anon) : List (AnnotBinderEntry .anon) → Prop
  | [] => True
  | (ty', _) :: rest => constsResolveFP fe ty' = true ∧ StkRes fe rest

private def StkLP (lps : List LevelParam) : List (AnnotBinderEntry .anon) → Prop
  | [] => True
  | (ty', mb) :: rest =>
    ty'.allLevelParamsDefined lps = true ∧ mb.pw.paramsDefined lps = true ∧ StkLP lps rest

private theorem constsResolveFP_annotateBindersOutPure {fe : FEnv .anon}
    {mk : Expr .anon → Expr .anon → BinderMeta → Expr .anon}
    (hmk : ∀ ty b mb, constsResolveFP fe ty = true → constsResolveFP fe b = true →
      constsResolveFP fe (mk ty b mb) = true)
    (d : Nat) (pw? : Option PropWhen) :
    ∀ (stk : List (AnnotBinderEntry .anon)) (j : Nat) (cur : Expr .anon),
      StkRes fe stk → constsResolveFP fe cur = true →
      constsResolveFP fe (annotateBindersOutPure mk d pw? stk j cur) = true
  | [], _, _, _, hcur => hcur
  | (ty', mb) :: rest, j, cur, ⟨hty, hrest⟩, hcur => by
    unfold annotateBindersOutPure
    exact constsResolveFP_annotateBindersOutPure hmk d _ rest (j - 1) _ hrest
      (hmk _ _ _ (constsResolveFP_abstractRangeC hty) hcur)

private theorem allLP_annotateBindersOutPure {lps : List LevelParam}
    {mk : Expr .anon → Expr .anon → BinderMeta → Expr .anon}
    (hmk : ∀ ty b mb, ty.allLevelParamsDefined lps = true → b.allLevelParamsDefined lps = true →
      mb.pw.paramsDefined lps = true → (mk ty b mb).allLevelParamsDefined lps = true)
    (d : Nat) :
    ∀ (pw : PropWhen) (stk : List (AnnotBinderEntry .anon)) (j : Nat) (cur : Expr .anon),
      pw.paramsDefined lps = true → StkLP lps stk → cur.allLevelParamsDefined lps = true →
      (annotateBindersOutPure mk d (some pw) stk j cur).allLevelParamsDefined lps = true
  | _, [], _, _, _, _, hcur => hcur
  | pw, (ty', mb) :: rest, j, cur, hpw, ⟨hty, hmb, hrest⟩, hcur => by
    unfold annotateBindersOutPure
    have hmb' : (annotBinderMetaI (some pw) mb).pw.paramsDefined lps = true := by
      unfold annotBinderMetaI
      dsimp only
      split
      · exact hmb
      · simpa [BinderMeta.withPw_eq] using hpw
    exact allLP_annotateBindersOutPure hmk d (annotBinderMetaI (some pw) mb).pw rest (j - 1) _
      hmb' hrest (hmk _ _ _ (allLP_abstractRangeC hty) hcur hmb')

@[inline] private def instRevFast (e : Expr .anon) (fvs : Array (Expr .anon)) : Expr .anon :=
  if e.bvarB == 0 || fvs.size == 0 then e else Expr.instantiateRev e fvs 0

private theorem instRevFast_eq (e : Expr .anon) (fvs : Array (Expr .anon)) :
    instRevFast e fvs = Expr.instantiateRev e fvs 0 := by
  unfold instRevFast
  split
  · next h =>
    unfold Expr.instantiateRev Expr.instantiateRevRange
    rcases Bool.or_eq_true _ _ |>.mp h with hb | he
    · simp [beq_iff_eq.mp hb]
    · simp [beq_iff_eq.mp he]
  · rfl

private def annotPurePisWith (fe : @& FEnv .anon) (wh : @& WinHints)
    (lps : @& List LevelParam)
    (go : Nat → Expr .anon → AnnotMp → MissSet → List CommitCheck →
      Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)) (d : Nat) :
    Nat → Expr .anon → Nat → Array (Expr .anon) → AnnotStkFast .anon →
    AnnotMp → MissSet → List CommitCheck →
    Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)
  | 0, t, k, fvs, stk, mp, miss, chks =>
    let to := instRevFast t fvs
    match go (d + k) to mp miss chks with
    | none => none
    | some (leaf', mp₁, miss₁, chks₁) =>
      match typeSortPWF fe leaf' with
      | some pw =>
        if pw.paramsDefined lps then
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPureFast reuseForallE d (some pw) stk (k - 1) cur, mp₁, miss₁, chks₁)
        else none
      | none =>
        match guessHeadTypePWH wh leaf' with
        | some pw =>
          if pw.paramsDefined lps then
            let cur := Expr.abstractRangeC leaf' d k
            some (annotateBindersOutPureFast reuseForallE d (some pw) stk (k - 1) cur,
              mp₁, miss₁, .piPW leaf' pw :: chks₁)
          else none
        | none => none
  | pfuel + 1, t, k, fvs, stk, mp, miss, chks =>
    match t with
    | .forallE ty body mb =>
      let tyo := instRevFast ty fvs
      match go (d + k) tyo mp miss chks with
      | none => none
      | some (ty', mp₁, miss₁, chks₁) =>
        let fv := Expr.fvar (d + k) ty'
        annotPurePisWith fe wh lps go d pfuel body (k + 1) (fvs.push fv)
          (.cons t ty' mb stk) mp₁ miss₁ chks₁
    | _ =>
      let to := instRevFast t fvs
      match go (d + k) to mp miss chks with
      | none => none
      | some (leaf', mp₁, miss₁, chks₁) =>
        match typeSortPWF fe leaf' with
        | some pw =>
          if pw.paramsDefined lps then
            let cur := Expr.abstractRangeC leaf' d k
            some (annotateBindersOutPureFast reuseForallE d (some pw) stk (k - 1) cur, mp₁, miss₁, chks₁)
          else none
        | none =>
          match guessHeadTypePWH wh leaf' with
          | some pw =>
            if pw.paramsDefined lps then
              let cur := Expr.abstractRangeC leaf' d k
              some (annotateBindersOutPureFast reuseForallE d (some pw) stk (k - 1) cur,
                mp₁, miss₁, .piPW leaf' pw :: chks₁)
            else none
          | none => none

private def annotPureLamsWith (fe : @& FEnv .anon) (wh : @& WinHints)
    (lps : @& List LevelParam)
    (go : Nat → Expr .anon → AnnotMp → MissSet → List CommitCheck →
      Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)) (d : Nat) :
    Nat → Expr .anon → Nat → Array (Expr .anon) → AnnotStkFast .anon →
    AnnotMp → MissSet → List CommitCheck →
    Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)
  | 0, t, k, fvs, stk, mp, miss, chks =>
    let to := instRevFast t fvs
    match go (d + k) to mp miss chks with
    | none => none
    | some (leaf', mp₁, miss₁, chks₁) =>
      match proofPWF fe leaf' with
      | some pw =>
        if pw.paramsDefined lps then
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPureFast reuseLam d (some pw) stk (k - 1) cur, mp₁, miss₁, chks₁)
        else none
      | none =>
        match guessProofPWH fe wh leaf' with
        | some pw =>
          if pw.paramsDefined lps then
            let cur := Expr.abstractRangeC leaf' d k
            some (annotateBindersOutPureFast reuseLam d (some pw) stk (k - 1) cur,
              mp₁, miss₁, .lamPW leaf' pw :: chks₁)
          else none
        | none => none
  | pfuel + 1, t, k, fvs, stk, mp, miss, chks =>
    match t with
    | .lam ty body mb =>
      let tyo := instRevFast ty fvs
      match go (d + k) tyo mp miss chks with
      | none => none
      | some (ty', mp₁, miss₁, chks₁) =>
        let fv := Expr.fvar (d + k) ty'
        annotPureLamsWith fe wh lps go d pfuel body (k + 1) (fvs.push fv)
          (.cons t ty' mb stk) mp₁ miss₁ chks₁
    | _ =>
      let to := instRevFast t fvs
      match go (d + k) to mp miss chks with
      | none => none
      | some (leaf', mp₁, miss₁, chks₁) =>
        match proofPWF fe leaf' with
        | some pw =>
          if pw.paramsDefined lps then
            let cur := Expr.abstractRangeC leaf' d k
            some (annotateBindersOutPureFast reuseLam d (some pw) stk (k - 1) cur, mp₁, miss₁, chks₁)
          else none
        | none =>
          match guessProofPWH fe wh leaf' with
          | some pw =>
            if pw.paramsDefined lps then
              let cur := Expr.abstractRangeC leaf' d k
              some (annotateBindersOutPureFast reuseLam d (some pw) stk (k - 1) cur,
                mp₁, miss₁, .lamPW leaf' pw :: chks₁)
            else none
          | none => none

/-- Pure structural mirror of `(coreKnotI .verified fe fuel).annotate` on `.anon`.
Threads a bare `annotC` `HashMap` (zero `CState` boxing), reuses unchanged DAG
nodes in place (`reuseAppWith`/`reuseProjWith`/`reuseLam`/`reuseForallE`),
fuses `.const` resolution with `Key`-deduplicated `.hasConst` checks (eliminating
`constsResolveCollectGo`), and verifies `pw.paramsDefined lps` inline (eliminating
the second `allLevelParamsDefinedC` walk). -/
private def annotPure (fe : @& FEnv .anon) (wh : @& WinHints)
    (lps : @& List LevelParam) (natOk strOk : Bool) :
    Nat → Nat → Expr .anon → AnnotMp → MissSet → List CommitCheck →
    Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)
  | 0, _, _, _, _, _ => none
  | fuel + 1, d, e, mp, miss, chks =>
    match e with
    | .bvar _ | .sort _ => some (e, mp, miss, chks)
    | .const n _ =>
      if (fe.find? n).isSome then some (e, mp, miss, chks)
      else if missContains miss n then some (e, mp, miss, chks)
      else some (e, mp, missInsert miss n, .hasConst n :: chks)
    | .fvar idx _ => if idx < d then some (e, mp, miss, chks) else none
    | .lit (.natVal _) => if natOk then some (e, mp, miss, chks) else none
    | .lit (.strVal _) => if strOk then some (e, mp, miss, chks) else none
    | _ =>
      match mp[e]? with
      | some r => some (r, mp, miss, chks)
      | none =>
        let bodyRes : Option (Expr .anon × AnnotMp × MissSet × List CommitCheck) :=
          match h2 : e with
          | .app f a =>
            match annotPure fe wh lps natOk strOk fuel d f mp miss chks with
            | none => none
            | some (f', mp₁, miss₁, chks₁) =>
              match annotPure fe wh lps natOk strOk fuel d a mp₁ miss₁ chks₁ with
              | none => none
              | some (a', mp₂, miss₂, chks₂) =>
                some (reuseAppWith e f a f' a' h2, mp₂, miss₂, chks₂)
          | .forallE ty body mb =>
            match annotPure fe wh lps natOk strOk fuel d ty mp miss chks with
            | none => none
            | some (ty', mp₁, miss₁, chks₁) =>
              let fv := Expr.fvar d ty'
              let pfuel := peelFuelTo true mp₁ peelFuel body 0
              annotPurePisWith fe wh lps (annotPure fe wh lps natOk strOk fuel) d pfuel
                body 1 #[fv] (.cons e ty' mb .nil) mp₁ miss₁ chks₁
          | .lam ty body mb =>
            if e.bvarB = 0 then
              match annotPure fe wh lps natOk strOk fuel d ty mp miss chks with
              | none => none
              | some (ty', mp₁, miss₁, chks₁) =>
                let fv := Expr.fvar d ty'
                let pfuel := peelFuelTo false mp₁ peelFuel body 0
                annotPureLamsWith fe wh lps (annotPure fe wh lps natOk strOk fuel) d pfuel
                  body 1 #[fv] (.cons e ty' mb .nil) mp₁ miss₁ chks₁
            else
              match annotPure fe wh lps natOk strOk fuel d ty mp miss chks with
              | none => none
              | some (ty', mp₁, miss₁, chks₁) =>
                let fv := Expr.fvar d ty'
                let ob := Expr.instantiate1C body fv 0
                match annotPure fe wh lps natOk strOk fuel (d + 1) ob mp₁ miss₁ chks₁ with
                | none => none
                | some (body', mp₂, miss₂, chks₂) =>
                  let bAbs := Expr.abstract1C body' d
                  if !pwWritten mb.pw then
                    match proofPWF fe body' with
                    | some pw =>
                      if pw.paramsDefined lps then
                        some (reuseLam e ty' bAbs (mb.withPw pw), mp₂, miss₂, chks₂)
                      else none
                    | none =>
                      match guessProofPWH fe wh body' with
                      | some pw =>
                        if pw.paramsDefined lps then
                          some (reuseLam e ty' bAbs (mb.withPw pw), mp₂, miss₂, .lamPW body' pw :: chks₂)
                        else none
                      | none => none
                  else
                    some (reuseLam e ty' bAbs (mb.withPw mb.pw), mp₂, miss₂, chks₂)
          | .proj sn i pe =>
            match fuel with
            | 0 => none
            | _ + 1 =>
              match annotPure fe wh lps natOk strOk fuel d pe mp miss chks with
              | none => none
              | some (e', mp₁, miss₁, chks₁) =>
                match e' with
                | .fvar idx ty =>
                  if idx < d then
                    if isStuckIndTy fe sn ty then
                      match fe.findProj? sn i with
                      | some entry =>
                        if (Expr.getAppArgsC ty).length == entry.numParams then
                          some (reuseProjWith e sn i pe e' h2, mp₁, miss₁, chks₁)
                        else none
                      | none => none
                    else
                      match wh.indParams[sn]? with
                      | some (nP, nF) =>
                        if i < nF && (Expr.getAppArgsC ty).length == nP then
                          match ty.getAppFn with
                          | .const c _ =>
                            if c == sn then
                              some (reuseProjWith e sn i pe e' h2, mp₁, miss₁, .projFvar sn i ty :: chks₁)
                            else none
                          | _ => none
                        else none
                      | none => none
                  else none
                | _ => none
          | _ => none
        match bodyRes with
        | none => none
        | some (r, mp₁, miss₁, chks₁) =>
          some (r, mp₁.insert e r, miss₁, chks₁)

private theorem annotPurePisWith_chks {fe : FEnv .anon} {wh : WinHints} {lps : List LevelParam}
    {go : Nat → Expr .anon → AnnotMp → MissSet → List CommitCheck →
      Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)}
    (hgo : ∀ d e mp miss chks r mp' miss' chks',
      go d e mp miss chks = some (r, mp', miss', chks') →
      ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true)
    {d : Nat} :
    ∀ pfuel t k fvs stk mp miss chks r mp' miss' chks',
      annotPurePisWith fe wh lps go d pfuel t k fvs stk mp miss chks = some (r, mp', miss', chks') →
      ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true
  | 0, t, k, fvs, stk, mp, miss, chks, r, mp', miss', chks', h => by
    unfold annotPurePisWith at h; dsimp only at h
    cases hg : go (d + k) (instRevFast t fvs) mp miss chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      have hk := hgo _ _ _ _ _ _ _ _ _ hg
      cases hpw : typeSortPWF fe leaf' with
      | some pw =>
        rw [hpw] at h; dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h; exact hk
        · cases h
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessHeadTypePWH wh leaf' with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl⟩ := h
            exact fun fe₂ hh => hk fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
          · cases h
  | pfuel + 1, t, k, fvs, stk, mp, miss, chks, r, mp', miss', chks', h => by
    unfold annotPurePisWith at h
    cases t with
    | forallE ty body mb =>
      dsimp only at h
      cases hg : go (d + k) (instRevFast ty fvs) mp miss chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hk1 := hgo _ _ _ _ _ _ _ _ _ hg
        have hk2 := annotPurePisWith_chks hgo pfuel body (k + 1) _ _ mp₁ miss₁ chks₁ r mp' miss' chks' h
        exact fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)
    | _ =>
      dsimp only at h
      cases hg : go (d + k) (instRevFast _ fvs) mp miss chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hk := hgo _ _ _ _ _ _ _ _ _ hg
        cases hpw : typeSortPWF fe leaf' with
        | some pw =>
          rw [hpw] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl⟩ := h; exact hk
          · cases h
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessHeadTypePWH wh leaf' with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; dsimp only at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, _, rfl⟩ := h
              exact fun fe₂ hh => hk fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
            · cases h

private theorem annotPureLamsWith_chks {fe : FEnv .anon} {wh : WinHints} {lps : List LevelParam}
    {go : Nat → Expr .anon → AnnotMp → MissSet → List CommitCheck →
      Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)}
    (hgo : ∀ d e mp miss chks r mp' miss' chks',
      go d e mp miss chks = some (r, mp', miss', chks') →
      ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true)
    {d : Nat} :
    ∀ pfuel t k fvs stk mp miss chks r mp' miss' chks',
      annotPureLamsWith fe wh lps go d pfuel t k fvs stk mp miss chks = some (r, mp', miss', chks') →
      ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true
  | 0, t, k, fvs, stk, mp, miss, chks, r, mp', miss', chks', h => by
    unfold annotPureLamsWith at h; dsimp only at h
    cases hg : go (d + k) (instRevFast t fvs) mp miss chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      have hk := hgo _ _ _ _ _ _ _ _ _ hg
      cases hpw : proofPWF fe leaf' with
      | some pw =>
        rw [hpw] at h; dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h; exact hk
        · cases h
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessProofPWH fe wh leaf' with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl⟩ := h
            exact fun fe₂ hh => hk fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
          · cases h
  | pfuel + 1, t, k, fvs, stk, mp, miss, chks, r, mp', miss', chks', h => by
    unfold annotPureLamsWith at h
    cases t with
    | lam ty body mb =>
      dsimp only at h
      cases hg : go (d + k) (instRevFast ty fvs) mp miss chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hk1 := hgo _ _ _ _ _ _ _ _ _ hg
        have hk2 := annotPureLamsWith_chks hgo pfuel body (k + 1) _ _ mp₁ miss₁ chks₁ r mp' miss' chks' h
        exact fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)
    | _ =>
      dsimp only at h
      cases hg : go (d + k) (instRevFast _ fvs) mp miss chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hk := hgo _ _ _ _ _ _ _ _ _ hg
        cases hpw : proofPWF fe leaf' with
        | some pw =>
          rw [hpw] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl⟩ := h; exact hk
          · cases h
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessProofPWH fe wh leaf' with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; dsimp only at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, _, rfl⟩ := h
              exact fun fe₂ hh => hk fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
            · cases h

private theorem annotPure_chks {fe : FEnv .anon} {wh : WinHints} {lps : List LevelParam}
    {natOk strOk : Bool} :
    ∀ fuel d e mp miss chks r mp' miss' chks',
      annotPure fe wh lps natOk strOk fuel d e mp miss chks = some (r, mp', miss', chks') →
      ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true
  | 0, _, _, _, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, d, e, mp, miss, chks, r, mp', miss', chks', h => by
    have ih := annotPure_chks (fe := fe) (wh := wh) (lps := lps) (natOk := natOk) (strOk := strOk) fuel
    unfold annotPure at h
    cases e with
    | bvar _ | sort _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
    | const n _ =>
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h
          exact fun fe₂ hh => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
    | fvar idx _ =>
      dsimp only at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
      · cases h
    | lit l =>
      cases l with
      | natVal _ =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
        · cases h
      | strVal _ =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
        · cases h
    | app f a =>
      dsimp only at h
      cases hmem : mp[Expr.app f a]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hf : annotPure fe wh lps natOk strOk fuel d f mp miss chks with
        | none => rw [hf] at h; cases h
        | some pf =>
          obtain ⟨f', mp₁, miss₁, chks₁⟩ := pf
          rw [hf] at h; dsimp only at h
          cases ha : annotPure fe wh lps natOk strOk fuel d a mp₁ miss₁ chks₁ with
          | none => rw [ha] at h; cases h
          | some pa =>
            obtain ⟨a', mp₂, miss₂, chks₂⟩ := pa
            rw [ha] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl⟩ := h
            exact fun fe₂ hh => ih _ _ _ _ _ _ _ _ _ hf fe₂ (ih _ _ _ _ _ _ _ _ _ ha fe₂ hh)
    | forallE ty body mb =>
      dsimp only at h
      cases hmem : mp[Expr.forallE ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hty : annotPure fe wh lps natOk strOk fuel d ty mp miss chks with
        | none => rw [hty] at h; cases h
        | some pty =>
          obtain ⟨ty', mp₁, miss₁, chks₁⟩ := pty
          rw [hty] at h; dsimp only at h
          cases hpi : annotPurePisWith fe wh lps (annotPure fe wh lps natOk strOk fuel) d
              (peelFuelTo true mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
              (.cons (Expr.forallE ty body mb) ty' mb .nil) mp₁ miss₁ chks₁ with
          | none => rw [hpi] at h; cases h
          | some ppi =>
            obtain ⟨res, mp₂, miss₂, chks₂⟩ := ppi
            rw [hpi] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, _, rfl⟩ := h
            exact fun fe₂ hh => ih _ _ _ _ _ _ _ _ _ hty fe₂
              (annotPurePisWith_chks ih _ _ _ _ _ _ _ _ _ _ _ _ hpi fe₂ hh)
    | lam ty body mb =>
      dsimp only at h
      cases hmem : mp[Expr.lam ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
      | none =>
        rw [hmem] at h; dsimp only at h
        by_cases hbb : (Expr.lam ty body mb).bvarB = 0
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe wh lps natOk strOk fuel d ty mp miss chks with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', mp₁, miss₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hlm : annotPureLamsWith fe wh lps (annotPure fe wh lps natOk strOk fuel) d
                (peelFuelTo false mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
                (.cons (Expr.lam ty body mb) ty' mb .nil) mp₁ miss₁ chks₁ with
            | none => rw [hlm] at h; cases h
            | some plm =>
              obtain ⟨res, mp₂, miss₂, chks₂⟩ := plm
              rw [hlm] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, _, rfl⟩ := h
              exact fun fe₂ hh => ih _ _ _ _ _ _ _ _ _ hty fe₂
                (annotPureLamsWith_chks ih _ _ _ _ _ _ _ _ _ _ _ _ hlm fe₂ hh)
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe wh lps natOk strOk fuel d ty mp miss chks with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', mp₁, miss₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hb : annotPure fe wh lps natOk strOk fuel (d + 1)
                (Expr.instantiate1C body (Expr.fvar d ty') 0) mp₁ miss₁ chks₁ with
            | none => rw [hb] at h; cases h
            | some pb =>
              obtain ⟨body', mp₂, miss₂, chks₂⟩ := pb
              rw [hb] at h; dsimp only at h
              have hk1 := ih _ _ _ _ _ _ _ _ _ hty
              have hk2 := ih _ _ _ _ _ _ _ _ _ hb
              by_cases hpwW : (!pwWritten mb.pw) = true
              · simp only [hpwW, ↓reduceIte] at h
                cases hpw : proofPWF fe body' with
                | some pw =>
                  rw [hpw] at h; dsimp only at h
                  by_cases hPwOk : pw.paramsDefined lps = true
                  · simp only [hPwOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨_, _, _, rfl⟩ := h; exact fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)
                  · simp only [hPwOk, Bool.false_eq_true, ↓reduceIte] at h; cases h
                | none =>
                  rw [hpw] at h; dsimp only at h
                  cases hgp : guessProofPWH fe wh body' with
                  | none => rw [hgp] at h; cases h
                  | some pw =>
                    rw [hgp] at h; dsimp only at h
                    by_cases hPwOk : pw.paramsDefined lps = true
                    · simp only [hPwOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨_, _, _, rfl⟩ := h
                      exact fun fe₂ hh =>
                        hk1 fe₂ (hk2 fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2)
                    · simp only [hPwOk, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hpwW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, _, _, rfl⟩ := h; exact fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)
    | letE ty v b n =>
      dsimp only at h
      cases hmem : mp[Expr.letE ty v b n]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
      | none => rw [hmem] at h; cases h
    | proj sn i sub =>
      dsimp only at h
      cases hmem : mp[Expr.proj sn i sub]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h; exact fun _ hh => hh
      | none =>
        rw [hmem] at h; dsimp only at h
        cases fuel with
        | zero => simp at h
        | succ fuel' =>
          dsimp only at h
          cases hsub : annotPure fe wh lps natOk strOk (fuel' + 1) d sub mp miss chks with
          | none => rw [hsub] at h; cases h
          | some psub =>
            obtain ⟨e', mp₁, miss₁, chks₁⟩ := psub
            rw [hsub] at h; dsimp only at h
            have hk1 := ih _ _ _ _ _ _ _ _ _ hsub
            cases e' with
            | fvar idx ty =>
              dsimp only at h
              by_cases hlt : idx < d
              · simp only [hlt, ↓reduceIte] at h
                by_cases hst : isStuckIndTy fe sn ty = true
                · simp only [hst, ↓reduceIte] at h
                  cases hfp : fe.findProj? sn i with
                  | none => rw [hfp] at h; cases h
                  | some entry =>
                    rw [hfp] at h; dsimp only at h
                    by_cases hnp : ((Expr.getAppArgsC ty).length == entry.numParams) = true
                    · simp only [hnp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨_, _, _, rfl⟩ := h; exact hk1
                    · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
                  cases hip : wh.indParams[sn]? with
                  | none => rw [hip] at h; cases h
                  | some npf =>
                    obtain ⟨nP, nF⟩ := npf
                    rw [hip] at h; dsimp only at h
                    by_cases hcond : (decide (i < nF) && ((Expr.getAppArgsC ty).length == nP)) = true
                    · simp only [hcond, ↓reduceIte] at h
                      cases hfn : ty.getAppFn with
                      | const c us =>
                        rw [hfn] at h; dsimp only at h
                        by_cases hcs : (c == sn) = true
                        · simp only [hcs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨_, _, _, rfl⟩ := h
                          exact fun fe₂ hh =>
                            hk1 fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
                        · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at h; cases h
                      | _ => rw [hfn] at h; cases h
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h; cases h
            | _ => cases h

private theorem annotPurePisWith_eq_core {fe₁ fe₂ : FEnv .anon} {wh : WinHints}
    {lps : List LevelParam} (hExt : FEnvExt fe₁ fe₂) {r : CoreFnsI .anon}
    {go : Nat → Expr .anon → AnnotMp → MissSet → List CommitCheck →
      Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)}
    (hgoM : ∀ d e mp miss chks res mp' miss' chks',
      go d e mp miss chks = some (res, mp', miss', chks') →
      ∀ fe', checksHold fe' chks' = true → checksHold fe' chks = true)
    (hgo : ∀ d e mp miss chks res mp' miss' chks' (s : CState .anon),
      go d e mp miss chks = some (res, mp', miss', chks') →
      checksHold fe₂ chks' = true → s.annotC = mp →
      r.annotate d e s = .ok (res, { s with annotC := mp' }))
    {d : Nat} :
    ∀ pfuel t k fvs stk mp miss chks res mp' miss' chks' (s : CState .anon),
      annotPurePisWith fe₁ wh lps go d pfuel t k fvs stk mp miss chks =
        some (res, mp', miss', chks') →
      checksHold fe₂ chks' = true → s.annotC = mp →
      annotatePisI r fe₂ d pfuel t k fvs stk.toList s = .ok (res, { s with annotC := mp' })
  | 0, t, k, fvs, stk, mp, miss, chks, res, mp', miss', chks', s, h, hChks, hMp => by
    unfold annotPurePisWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) mp miss chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : typeSortPWF fe₁ leaf' with
      | some pw =>
        rw [hpw] at h; rw [typeSortPWF_eq] at hpw; dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ _ _ _ _ s hg hChks hMp]
          dsimp only [Except.bind]
          rw [typeSortPW_mono hExt hpw]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          rw [annotateBindersOutPureFast_eq reuseForallE_eq']
          exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
        · cases h
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessHeadTypePWH wh leaf' with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            rw [checksHold_cons, Bool.and_eq_true] at hChks
            obtain ⟨hHead, hTail⟩ := hChks
            have hpw2 : typeSortPW fe₂.find? leaf' = some pw := by
              have := eq_of_beq hHead
              rwa [typeSortPWF_eq] at this
            unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
            dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
              Except.pure, Except.bind]
            rw [hgo _ _ _ _ _ _ _ _ _ s hg hTail hMp]
            dsimp only [Except.bind]
            rw [hpw2]
            dsimp only [pure, StateT.pure, Except.pure, Except.bind]
            rw [annotateBindersOutPureFast_eq reuseForallE_eq']
            exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
          · cases h
  | pfuel + 1, t, k, fvs, stk, mp, miss, chks, res, mp', miss', chks', s, h, hChks, hMp => by
    unfold annotPurePisWith at h
    cases t with
    | forallE ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) mp miss chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hChks1 : checksHold fe₂ chks₁ = true :=
          annotPurePisWith_chks hgoM pfuel body (k + 1) _ _ mp₁ miss₁ chks₁ res mp' miss' chks' h fe₂ hChks
        unfold annotatePisI
        dsimp only [instListRevM, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ _ _ _ _ s hg hChks1 hMp]
        dsimp only [Except.bind]
        have hRec := annotPurePisWith_eq_core hExt hgoM hgo pfuel body (k + 1) _
          (.cons (Expr.forallE ty body mb) ty' mb stk) mp₁ miss₁ chks₁ res mp' miss' chks'
          { s with annotC := mp₁ } h hChks rfl
        rw [cstate_with_annotC_with] at hRec
        exact hRec
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) mp miss chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : typeSortPWF fe₁ leaf' with
        | some pw =>
          rw [hpw] at h; rw [typeSortPWF_eq] at hpw; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
            dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
              Except.pure, Except.bind]
            rw [hgo _ _ _ _ _ _ _ _ _ s hg hChks hMp]
            dsimp only [Except.bind]
            rw [typeSortPW_mono hExt hpw]
            dsimp only [pure, StateT.pure, Except.pure, Except.bind]
            rw [annotateBindersOutPureFast_eq reuseForallE_eq']
            exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
          · cases h
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessHeadTypePWH wh leaf' with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; dsimp only at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, _, rfl⟩ := h
              rw [checksHold_cons, Bool.and_eq_true] at hChks
              obtain ⟨hHead, hTail⟩ := hChks
              have hpw2 : typeSortPW fe₂.find? leaf' = some pw := by
                have := eq_of_beq hHead
                rwa [typeSortPWF_eq] at this
              unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
              dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
                Except.pure, Except.bind]
              rw [hgo _ _ _ _ _ _ _ _ _ s hg hTail hMp]
              dsimp only [Except.bind]
              rw [hpw2]
              dsimp only [pure, StateT.pure, Except.pure, Except.bind]
              rw [annotateBindersOutPureFast_eq reuseForallE_eq']
              exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
            · cases h

private theorem annotPureLamsWith_eq_core {fe₁ fe₂ : FEnv .anon} {wh : WinHints}
    {lps : List LevelParam} (hExt : FEnvExt fe₁ fe₂) {r : CoreFnsI .anon}
    {go : Nat → Expr .anon → AnnotMp → MissSet → List CommitCheck →
      Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)}
    (hgoM : ∀ d e mp miss chks res mp' miss' chks',
      go d e mp miss chks = some (res, mp', miss', chks') →
      ∀ fe', checksHold fe' chks' = true → checksHold fe' chks = true)
    (hgo : ∀ d e mp miss chks res mp' miss' chks' (s : CState .anon),
      go d e mp miss chks = some (res, mp', miss', chks') →
      checksHold fe₂ chks' = true → s.annotC = mp →
      r.annotate d e s = .ok (res, { s with annotC := mp' }))
    {d : Nat} :
    ∀ pfuel t k fvs stk mp miss chks res mp' miss' chks' (s : CState .anon),
      annotPureLamsWith fe₁ wh lps go d pfuel t k fvs stk mp miss chks =
        some (res, mp', miss', chks') →
      checksHold fe₂ chks' = true → s.annotC = mp →
      annotateLamsI r fe₂ d pfuel t k fvs stk.toList s = .ok (res, { s with annotC := mp' })
  | 0, t, k, fvs, stk, mp, miss, chks, res, mp', miss', chks', s, h, hChks, hMp => by
    unfold annotPureLamsWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) mp miss chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : proofPWF fe₁ leaf' with
      | some pw =>
        rw [hpw] at h; rw [proofPWF_eq] at hpw; dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ _ _ _ _ s hg hChks hMp]
          dsimp only [Except.bind]
          rw [proofPW_mono hExt hpw]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          rw [annotateBindersOutPureFast_eq reuseLam_eq']
          exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
        · cases h
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessProofPWH fe₁ wh leaf' with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            rw [checksHold_cons, Bool.and_eq_true] at hChks
            obtain ⟨hHead, hTail⟩ := hChks
            have hpw2 : proofPW fe₂.find? leaf' = some pw := by
              have := eq_of_beq hHead
              rwa [proofPWF_eq] at this
            unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
            dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
              Except.pure, Except.bind]
            rw [hgo _ _ _ _ _ _ _ _ _ s hg hTail hMp]
            dsimp only [Except.bind]
            rw [hpw2]
            dsimp only [pure, StateT.pure, Except.pure, Except.bind]
            rw [annotateBindersOutPureFast_eq reuseLam_eq']
            exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
          · cases h
  | pfuel + 1, t, k, fvs, stk, mp, miss, chks, res, mp', miss', chks', s, h, hChks, hMp => by
    unfold annotPureLamsWith at h
    cases t with
    | lam ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) mp miss chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hChks1 : checksHold fe₂ chks₁ = true :=
          annotPureLamsWith_chks hgoM pfuel body (k + 1) _ _ mp₁ miss₁ chks₁ res mp' miss' chks' h fe₂ hChks
        unfold annotateLamsI
        dsimp only [instListRevM, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ _ _ _ _ s hg hChks1 hMp]
        dsimp only [Except.bind]
        have hRec := annotPureLamsWith_eq_core hExt hgoM hgo pfuel body (k + 1) _
          (.cons (Expr.lam ty body mb) ty' mb stk) mp₁ miss₁ chks₁ res mp' miss' chks'
          { s with annotC := mp₁ } h hChks rfl
        rw [cstate_with_annotC_with] at hRec
        exact hRec
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) mp miss chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : proofPWF fe₁ leaf' with
        | some pw =>
          rw [hpw] at h; rw [proofPWF_eq] at hpw; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
            dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
              Except.pure, Except.bind]
            rw [hgo _ _ _ _ _ _ _ _ _ s hg hChks hMp]
            dsimp only [Except.bind]
            rw [proofPW_mono hExt hpw]
            dsimp only [pure, StateT.pure, Except.pure, Except.bind]
            rw [annotateBindersOutPureFast_eq reuseLam_eq']
            exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
          · cases h
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessProofPWH fe₁ wh leaf' with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; dsimp only at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, _, rfl⟩ := h
              rw [checksHold_cons, Bool.and_eq_true] at hChks
              obtain ⟨hHead, hTail⟩ := hChks
              have hpw2 : proofPW fe₂.find? leaf' = some pw := by
                have := eq_of_beq hHead
                rwa [proofPWF_eq] at this
              unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
              dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
                Except.pure, Except.bind]
              rw [hgo _ _ _ _ _ _ _ _ _ s hg hTail hMp]
              dsimp only [Except.bind]
              rw [hpw2]
              dsimp only [pure, StateT.pure, Except.pure, Except.bind]
              rw [annotateBindersOutPureFast_eq reuseLam_eq']
              exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
            · cases h

/-- Combined monotonicity and soundness theorem: any `some (res, mp', miss', chks')`
produced by `annotPure fe₁ wh lps natOk strOk` matches
`(coreKnotI .verified fe₂ fuel).annotate` for EVERY extension `fe₂` of `fe₁`
satisfying the emitted `CommitCheck`s. -/
private theorem annotPure_eq_coreKnotI {fe₁ fe₂ : FEnv .anon} {wh : WinHints}
    {lps : List LevelParam} {natOk strOk : Bool} (hExt : FEnvExt fe₁ fe₂)
    (hNat : natOk = natLitSupportedF fe₁) (hStr : strOk = strLitSupportedF fe₁) :
    ∀ fuel d e mp miss chks res mp' miss' chks' (s : CState .anon),
      annotPure fe₁ wh lps natOk strOk fuel d e mp miss chks = some (res, mp', miss', chks') →
      checksHold fe₂ chks' = true → s.annotC = mp →
      (coreKnotI .verified fe₂ fuel).annotate d e s = .ok (res, { s with annotC := mp' })
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, _ => nomatch h
  | fuel + 1, d, e, mp, miss, chks, res, mp', miss', chks', s, h, hChks, hMp => by
    have ih := annotPure_eq_coreKnotI (fe₁ := fe₁) (fe₂ := fe₂) (wh := wh) (lps := lps)
      (natOk := natOk) (strOk := strOk) hExt hNat hStr fuel
    have ihM := annotPure_chks (fe := fe₁) (wh := wh) (lps := lps)
      (natOk := natOk) (strOk := strOk) fuel
    unfold annotPure at h
    show memoAnnotI fe₂ (fun d e => annotateBodyI (coreKnotI .verified fe₂ fuel) fe₂ d e) d e s =
      .ok (res, { s with annotC := mp' })
    cases e with
    | bvar _ | sort _ =>
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _, rfl⟩ := h
      rw [← hMp, cstate_with_annotC_self s]; rfl
    | const n _ =>
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          rw [← hMp, cstate_with_annotC_self s]; rfl
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          rw [← hMp, cstate_with_annotC_self s]; rfl
    | fvar idx ty =>
      dsimp only at h
      unfold memoAnnotI
      by_cases hlt : idx < d
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]
        simp [hlt, pure, StateT.pure, Except.pure]
      · simp [hlt] at h
    | lit l =>
      cases l with
      | natVal _ =>
        dsimp only at h
        unfold memoAnnotI
        by_cases hn : natOk = true
        · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          rw [← hMp, cstate_with_annotC_self s]
          have hn1 : natLitSupportedF fe₁ = true := by rwa [← hNat]
          simp [natLitSupportedF_mono' hExt hn1, pure, StateT.pure, Except.pure]
        · simp [hn] at h
      | strVal _ =>
        dsimp only at h
        unfold memoAnnotI
        by_cases hs : strOk = true
        · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          rw [← hMp, cstate_with_annotC_self s]
          have hs1 : strLitSupportedF fe₁ = true := by rwa [← hStr]
          simp [strLitSupportedF_mono' hExt hs1, pure, StateT.pure, Except.pure]
        · simp [hs] at h
    | app f a =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.app f a]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hf : annotPure fe₁ wh lps natOk strOk fuel d f mp miss chks with
        | none => simp [hf] at h
        | some pf =>
          obtain ⟨f', mp₁, miss₁, chks₁⟩ := pf
          rw [hf] at h; dsimp only at h
          cases ha : annotPure fe₁ wh lps natOk strOk fuel d a mp₁ miss₁ chks₁ with
          | none => simp [ha] at h
          | some pa =>
            obtain ⟨a', mp₂, miss₂, chks₂⟩ := pa
            rw [ha] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            have hChks1 : checksHold fe₂ chks₁ = true := ihM _ _ _ _ _ _ _ _ _ ha fe₂ hChks
            unfold annotateBodyI
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
            rw [ih _ _ _ _ _ _ _ _ _ s hf hChks1 hMp]
            dsimp only [Except.bind]
            rw [ih _ _ _ _ _ _ _ _ _ { s with annotC := mp₁ } ha hChks rfl]
            dsimp only [Except.bind]
            rw [reuseAppWith_eq', cstate_with_annotC_with, cstate_with_annotC_with]; rfl
    | forallE ty body mb =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.forallE ty body mb]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hty : annotPure fe₁ wh lps natOk strOk fuel d ty mp miss chks with
        | none => simp [hty] at h
        | some pty =>
          obtain ⟨ty', mp₁, miss₁, chks₁⟩ := pty
          rw [hty] at h; dsimp only at h
          cases hpi : annotPurePisWith fe₁ wh lps (annotPure fe₁ wh lps natOk strOk fuel) d
              (peelFuelTo true mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
              (.cons (Expr.forallE ty body mb) ty' mb .nil) mp₁ miss₁ chks₁ with
          | none => simp [hpi] at h
          | some ppi =>
            obtain ⟨r₀, mp₂, miss₂, chks₂⟩ := ppi
            rw [hpi] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            have hChks1 : checksHold fe₂ chks₁ = true :=
              annotPurePisWith_chks ihM _ _ _ _ _ _ _ _ _ _ _ _ hpi fe₂ hChks
            unfold annotateBodyI
            dsimp only [withChain, peelFuelToM, bind, StateT.bind, get, getThe,
              MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
            rw [ih _ _ _ _ _ _ _ _ _ s hty hChks1 hMp]
            dsimp only [Except.bind]
            have hPiEq := annotPurePisWith_eq_core hExt ihM ih _ _ _ _ _ _ _ _ _ _ _ _ { s with annotC := mp₁ } hpi hChks rfl
            dsimp only [AnnotStkFast.toList] at hPiEq
            rw [hPiEq]; dsimp only [Except.bind]
            rw [cstate_with_annotC_with, cstate_with_annotC_with]; rfl
    | lam ty body mb =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.lam ty body mb]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        by_cases hbb : (Expr.lam ty body mb).bvarB = 0
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe₁ wh lps natOk strOk fuel d ty mp miss chks with
          | none => simp [hty] at h
          | some pty =>
            obtain ⟨ty', mp₁, miss₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hlm : annotPureLamsWith fe₁ wh lps (annotPure fe₁ wh lps natOk strOk fuel) d
                (peelFuelTo false mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
                (.cons (Expr.lam ty body mb) ty' mb .nil) mp₁ miss₁ chks₁ with
            | none => simp [hlm] at h
            | some plm =>
              obtain ⟨r₀, mp₂, miss₂, chks₂⟩ := plm
              rw [hlm] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, _, rfl⟩ := h
              have hChks1 : checksHold fe₂ chks₁ = true :=
                annotPureLamsWith_chks ihM _ _ _ _ _ _ _ _ _ _ _ _ hlm fe₂ hChks
              unfold annotateBodyI
              dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                Except.pure, Except.bind]
              simp only [hbb, ↓reduceIte]
              dsimp only [peelFuelToM, get, getThe, MonadStateOf.get, StateT.get,
                bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
              rw [ih _ _ _ _ _ _ _ _ _ s hty hChks1 hMp]
              dsimp only [Except.bind]
              have hLmEq := annotPureLamsWith_eq_core hExt ihM ih _ _ _ _ _ _ _ _ _ _ _ _ { s with annotC := mp₁ } hlm hChks rfl
              dsimp only [AnnotStkFast.toList] at hLmEq
              rw [hLmEq]; dsimp only [Except.bind]
              rw [cstate_with_annotC_with, cstate_with_annotC_with]; rfl
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe₁ wh lps natOk strOk fuel d ty mp miss chks with
          | none => simp [hty] at h
          | some pty =>
            obtain ⟨ty', mp₁, miss₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hb : annotPure fe₁ wh lps natOk strOk fuel (d + 1)
                (Expr.instantiate1C body (Expr.fvar d ty') 0) mp₁ miss₁ chks₁ with
            | none => simp [hb] at h
            | some pb =>
              obtain ⟨body', mp₂, miss₂, chks₂⟩ := pb
              rw [hb] at h; dsimp only at h
              by_cases hpwW : (!pwWritten mb.pw) = true
              · simp only [hpwW, ↓reduceIte] at h
                cases hpw : proofPWF fe₁ body' with
                | some pw =>
                  rw [hpw] at h; rw [proofPWF_eq] at hpw; dsimp only at h
                  by_cases hPwOk : pw.paramsDefined lps = true
                  · simp only [hPwOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl, _, rfl⟩ := h
                    have hChks1 : checksHold fe₂ chks₁ = true := ihM _ _ _ _ _ _ _ _ _ hb fe₂ hChks
                    unfold annotateBodyI
                    dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                      Except.pure, Except.bind]
                    simp only [hbb, ↓reduceIte]
                    dsimp only [inst1M, abstract1M, annotPwLamI,
                      bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                    rw [ih _ _ _ _ _ _ _ _ _ s hty hChks1 hMp]
                    dsimp only [Except.bind]
                    rw [ih _ _ _ _ _ _ _ _ _ { s with annotC := mp₁ } hb hChks rfl]
                    dsimp only [Except.bind]
                    simp only [hpwW, ↓reduceIte, proofPW_mono hExt hpw,
                      bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                    rw [reuseLam_eq', cstate_with_annotC_with, cstate_with_annotC_with]; rfl
                  · simp only [hPwOk, Bool.false_eq_true, ↓reduceIte] at h; cases h
                | none =>
                  rw [hpw] at h; dsimp only at h
                  cases hgp : guessProofPWH fe₁ wh body' with
                  | none => simp [hgp] at h
                  | some pw =>
                    rw [hgp] at h; dsimp only at h
                    by_cases hPwOk : pw.paramsDefined lps = true
                    · simp only [hPwOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, _, rfl⟩ := h
                      rw [checksHold_cons, Bool.and_eq_true] at hChks
                      obtain ⟨hHead, hTail⟩ := hChks
                      have hpw2 : proofPW fe₂.find? body' = some pw := by
                        have := eq_of_beq hHead
                        rwa [proofPWF_eq] at this
                      have hChks1 : checksHold fe₂ chks₁ = true := ihM _ _ _ _ _ _ _ _ _ hb fe₂ hTail
                      unfold annotateBodyI
                      dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                        Except.pure, Except.bind]
                      simp only [hbb, ↓reduceIte]
                      dsimp only [inst1M, abstract1M, annotPwLamI,
                        bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                      rw [ih _ _ _ _ _ _ _ _ _ s hty hChks1 hMp]
                      dsimp only [Except.bind]
                      rw [ih _ _ _ _ _ _ _ _ _ { s with annotC := mp₁ } hb hTail rfl]
                      dsimp only [Except.bind]
                      simp only [hpwW, ↓reduceIte, hpw2,
                        bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                      rw [reuseLam_eq', cstate_with_annotC_with, cstate_with_annotC_with]; rfl
                    · simp only [hPwOk, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hpwW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, _, rfl⟩ := h
                have hChks1 : checksHold fe₂ chks₁ = true := ihM _ _ _ _ _ _ _ _ _ hb fe₂ hChks
                unfold annotateBodyI
                dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                  Except.pure, Except.bind]
                simp only [hbb, ↓reduceIte]
                dsimp only [inst1M, abstract1M,
                  bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                rw [ih _ _ _ _ _ _ _ _ _ s hty hChks1 hMp]
                dsimp only [Except.bind]
                rw [ih _ _ _ _ _ _ _ _ _ { s with annotC := mp₁ } hb hChks rfl]
                dsimp only [Except.bind]
                simp only [hpwW, Bool.false_eq_true, ↓reduceIte,
                  bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                rw [reuseLam_eq', cstate_with_annotC_with, cstate_with_annotC_with]; rfl
    | letE ty v b n =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.letE ty v b n]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none => rw [hmem] at h; simp at h
    | proj sn i sub =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.proj sn i sub]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases fuel with
        | zero => simp at h
        | succ fuel' =>
          dsimp only at h
          cases hsub : annotPure fe₁ wh lps natOk strOk (fuel' + 1) d sub mp miss chks with
          | none => simp [hsub] at h
          | some psub =>
            obtain ⟨e', mp₁, miss₁, chks₁⟩ := psub
            rw [hsub] at h; dsimp only at h
            cases e' with
            | fvar idx ty =>
              dsimp only at h
              by_cases hlt : idx < d
              · simp only [hlt, ↓reduceIte] at h
                by_cases hst : isStuckIndTy fe₁ sn ty = true
                · simp only [hst, ↓reduceIte] at h
                  cases hfp : fe₁.findProj? sn i with
                  | none => simp [hfp] at h
                  | some entry =>
                    rw [hfp] at h; dsimp only at h
                    by_cases hnp : ((Expr.getAppArgsC ty).length == entry.numParams) = true
                    · simp only [hnp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, _, rfl⟩ := h
                      obtain ⟨hstuck2, us, hfn⟩ := isStuckIndTy_spec hExt hst
                      have hfp2 := findProj?_mono' hExt hfp
                      have hnp' : (Expr.getAppArgsC ty).length = entry.numParams := eq_of_beq hnp
                      unfold annotateBodyI
                      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                      rw [ih _ _ _ _ _ _ _ _ _ s hsub hChks hMp]
                      dsimp only [Except.bind]
                      have hinf : (coreKnotI .verified fe₂ (fuel' + 1)).inferIO d (Expr.fvar idx ty)
                          { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ }) := by
                        show memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
                          (inferBodyIOI .verified (coreKnotI .verified fe₂ fuel') fe₂) d (Expr.fvar idx ty)
                          { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ })
                        simp [memoInferI, hlt, pure, StateT.pure, Except.pure]
                      have hwh : (coreKnotI .verified fe₂ (fuel' + 1)).whnf d ty
                          { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ }) := by
                        show memoWhnfI fe₂ (whnfBodyI (coreKnotI .verified fe₂ fuel') fe₂) d ty
                          { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ })
                        simp [memoWhnfI, hstuck2, pure, StateT.pure, Except.pure]
                      rw [hinf]; dsimp only [Except.bind]
                      rw [hwh]; dsimp only [Except.bind]
                      rw [hfn]
                      dsimp only [StateT.pure, StateT.bind, pure, bind, Except.pure, Except.bind]
                      rw [hfp2]
                      dsimp only [StateT.pure, StateT.bind, StateT.modifyGet, pure, bind,
                        Except.pure, Except.bind]
                      simp only [hnp', ↓reduceIte]
                      rw [reuseProjWith_eq', cstate_with_annotC_with]; rfl
                    · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
                  cases hip : wh.indParams[sn]? with
                  | none => simp [hip] at h
                  | some npf =>
                    obtain ⟨nP, nF⟩ := npf
                    rw [hip] at h; dsimp only at h
                    by_cases hcond : (decide (i < nF) && ((Expr.getAppArgsC ty).length == nP)) = true
                    · simp only [hcond, ↓reduceIte] at h
                      cases hfn : ty.getAppFn with
                      | const c us0 =>
                        rw [hfn] at h; dsimp only at h
                        by_cases hcs : (c == sn) = true
                        · simp only [hcs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨rfl, rfl, _, rfl⟩ := h
                          rw [checksHold_cons, Bool.and_eq_true] at hChks
                          obtain ⟨hHead, hTail⟩ := hChks
                          unfold CommitCheck.holds at hHead
                          rw [Bool.and_eq_true] at hHead
                          obtain ⟨hst2, hfpCheck⟩ := hHead
                          obtain ⟨hstuck2, us, hfn2⟩ := isStuckIndTy_spec (FEnvExt.refl fe₂) hst2
                          cases hfp2 : fe₂.findProj? sn i with
                          | none => rw [hfp2] at hfpCheck; cases hfpCheck
                          | some entry =>
                            rw [hfp2] at hfpCheck
                            have hnp' : (Expr.getAppArgsC ty).length = entry.numParams := eq_of_beq hfpCheck
                            unfold annotateBodyI
                            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                            rw [ih _ _ _ _ _ _ _ _ _ s hsub hTail hMp]
                            dsimp only [Except.bind]
                            have hinf : (coreKnotI .verified fe₂ (fuel' + 1)).inferIO d (Expr.fvar idx ty)
                                { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ }) := by
                              show memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
                                (inferBodyIOI .verified (coreKnotI .verified fe₂ fuel') fe₂) d (Expr.fvar idx ty)
                                { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ })
                              simp [memoInferI, hlt, pure, StateT.pure, Except.pure]
                            have hwh : (coreKnotI .verified fe₂ (fuel' + 1)).whnf d ty
                                { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ }) := by
                              show memoWhnfI fe₂ (whnfBodyI (coreKnotI .verified fe₂ fuel') fe₂) d ty
                                { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ })
                              simp [memoWhnfI, hstuck2, pure, StateT.pure, Except.pure]
                            rw [hinf]; dsimp only [Except.bind]
                            rw [hwh]; dsimp only [Except.bind]
                            rw [hfn2]
                            dsimp only [StateT.pure, StateT.bind, pure, bind, Except.pure, Except.bind]
                            rw [hfp2]
                            dsimp only [StateT.pure, StateT.bind, StateT.modifyGet, pure, bind,
                              Except.pure, Except.bind]
                            simp only [hnp', ↓reduceIte]
                            rw [reuseProjWith_eq', cstate_with_annotC_with]; rfl
                        · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at h; cases h
                      | _ => rw [hfn] at h; cases h
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h; cases h
            | _ => simp at h

private theorem annotPurePisWith_inv {fe₁ : FEnv .anon} {wh : WinHints} {lps : List LevelParam}
    {go : Nat → Expr .anon → AnnotMp → MissSet → List CommitCheck →
      Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)}
    (hgoM : ∀ d e mp miss chks r mp' miss' chks',
      go d e mp miss chks = some (r, mp', miss', chks') →
      ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true)
    (hgoI : ∀ d e mp miss chks r mp' miss' chks',
      go d e mp miss chks = some (r, mp', miss', chks') →
      MissInv miss chks → AnnotMapInv fe₁ lps mp chks →
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → fvarsRes fe₂ e = true) →
      e.allLevelParamsDefined lps = true →
      MissInv miss' chks' ∧ AnnotMapInv fe₁ lps mp' chks' ∧
      r.allLevelParamsDefined lps = true ∧
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks' = true → constsResolveFP fe₂ r = true))
    {d : Nat} :
    ∀ pfuel t k fvs stk mp miss chks r mp' miss' chks',
      annotPurePisWith fe₁ wh lps go d pfuel t k fvs stk mp miss chks =
        some (r, mp', miss', chks') →
      MissInv miss chks → AnnotMapInv fe₁ lps mp chks →
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → fvarsRes fe₂ t = true) →
      t.allLevelParamsDefined lps = true →
      (∀ v ∈ fvs.toList, v.allLevelParamsDefined lps = true ∧
        ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → fvarsRes fe₂ v = true) →
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → StkRes fe₂ stk.toList) →
      StkLP lps stk.toList →
      MissInv miss' chks' ∧ AnnotMapInv fe₁ lps mp' chks' ∧
      r.allLevelParamsDefined lps = true ∧
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks' = true → constsResolveFP fe₂ r = true)
  | 0, t, k, fvs, stk, mp, miss, chks, r, mp', miss', chks', h, hMiss, hMp, hFvs, hLp, hArr, hSR, hSL => by
    unfold annotPurePisWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) mp miss chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      have hSub := hgoM _ _ _ _ _ _ _ _ _ hg
      have hFvsTo : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true →
          fvarsRes fe₂ (Expr.instantiateRev t fvs 0) = true :=
        fun fe₂ hExt hc => fvarsRes_instantiateRev (hFvs fe₂ hExt hc)
          (fun v hv => (hArr v hv).2 fe₂ hExt hc)
      have hLpTo : (Expr.instantiateRev t fvs 0).allLevelParamsDefined lps = true :=
        allLP_instantiateRev hLp (fun v hv => (hArr v hv).1)
      obtain ⟨hMiss₁, hMp₁, hLpL, hResL⟩ := hgoI _ _ _ _ _ _ _ _ _ hg hMiss hMp hFvsTo hLpTo
      cases hpw : typeSortPWF fe₁ leaf' with
      | some pw =>
        rw [hpw] at h; dsimp only at h
        split at h
        · next hPwOk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rw [annotateBindersOutPureFast_eq reuseForallE_eq']
          refine ⟨hMiss₁, hMp₁,
            allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
              d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
            fun fe₂ hExt hc =>
              constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                d (some pw) stk.toList (k - 1) _ (hSR fe₂ hExt (hSub fe₂ hc))
                (constsResolveFP_abstractRangeC (hResL fe₂ hExt hc))⟩
        · cases h
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessHeadTypePWH wh leaf' with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; dsimp only at h
          split at h
          · next hPwOk =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            have hTail : ∀ fe₂, checksHold fe₂ (.piPW leaf' pw :: chks₁) = true →
                checksHold fe₂ chks₁ = true :=
              fun fe₂ hh => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
            rw [annotateBindersOutPureFast_eq reuseForallE_eq']
            refine ⟨hMiss₁.weaken hTail, hMp₁.weaken hTail,
              allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
                d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
              fun fe₂ hExt hc =>
                constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                  d (some pw) stk.toList (k - 1) _ (hSR fe₂ hExt (hSub fe₂ (hTail fe₂ hc)))
                  (constsResolveFP_abstractRangeC (hResL fe₂ hExt (hTail fe₂ hc)))⟩
          · cases h
  | pfuel + 1, t, k, fvs, stk, mp, miss, chks, r, mp', miss', chks', h, hMiss, hMp, hFvs, hLp, hArr, hSR, hSL => by
    unfold annotPurePisWith at h
    cases t with
    | forallE ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
      have hFvsTy : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true →
          fvarsRes fe₂ (Expr.instantiateRev ty fvs 0) = true :=
        fun fe₂ hExt hc =>
          fvarsRes_instantiateRev ((Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt hc)).1)
            (fun v hv => (hArr v hv).2 fe₂ hExt hc)
      have hLpTy : (Expr.instantiateRev ty fvs 0).allLevelParamsDefined lps = true :=
        allLP_instantiateRev hLp.1.1 (fun v hv => (hArr v hv).1)
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) mp miss chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hSub := hgoM _ _ _ _ _ _ _ _ _ hg
        obtain ⟨hMiss₁, hMp₁, hLpT, hResT⟩ := hgoI _ _ _ _ _ _ _ _ _ hg hMiss hMp hFvsTy hLpTy
        have hArr' : ∀ v ∈ (fvs.push (Expr.fvar (d + k) ty')).toList,
            v.allLevelParamsDefined lps = true ∧
            ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks₁ = true → fvarsRes fe₂ v = true := by
          intro v hv
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
          rcases hv with hOld | rfl
          · exact ⟨(hArr v hOld).1, fun fe₂ hExt hc => (hArr v hOld).2 fe₂ hExt (hSub fe₂ hc)⟩
          · exact ⟨hLpT, fun fe₂ hExt hc => hResT fe₂ hExt hc⟩
        exact annotPurePisWith_inv hgoM hgoI pfuel body (k + 1) _
          (.cons (Expr.forallE ty body mb) ty' mb stk) mp₁ miss₁ chks₁ r mp' miss' chks' h
          hMiss₁ hMp₁
          (fun fe₂ hExt hc => (Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt (hSub fe₂ hc))).2)
          hLp.1.2 hArr'
          (fun fe₂ hExt hc => ⟨hResT fe₂ hExt hc, hSR fe₂ hExt (hSub fe₂ hc)⟩)
          ⟨hLpT, hLp.2, hSL⟩
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) mp miss chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hSub := hgoM _ _ _ _ _ _ _ _ _ hg
        have hFvsTo : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true →
            fvarsRes fe₂ (Expr.instantiateRev _ fvs 0) = true :=
          fun fe₂ hExt hc => fvarsRes_instantiateRev (hFvs fe₂ hExt hc)
            (fun v hv => (hArr v hv).2 fe₂ hExt hc)
        have hLpTo : (Expr.instantiateRev _ fvs 0).allLevelParamsDefined lps = true :=
          allLP_instantiateRev hLp (fun v hv => (hArr v hv).1)
        obtain ⟨hMiss₁, hMp₁, hLpL, hResL⟩ := hgoI _ _ _ _ _ _ _ _ _ hg hMiss hMp hFvsTo hLpTo
        cases hpw : typeSortPWF fe₁ leaf' with
        | some pw =>
          rw [hpw] at h; dsimp only at h
          split at h
          · next hPwOk =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            rw [annotateBindersOutPureFast_eq reuseForallE_eq']
            refine ⟨hMiss₁, hMp₁,
              allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
                d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
              fun fe₂ hExt hc =>
                constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                  d (some pw) stk.toList (k - 1) _ (hSR fe₂ hExt (hSub fe₂ hc))
                  (constsResolveFP_abstractRangeC (hResL fe₂ hExt hc))⟩
          · cases h
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessHeadTypePWH wh leaf' with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; dsimp only at h
            split at h
            · next hPwOk =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              have hTail : ∀ fe₂, checksHold fe₂ (.piPW leaf' pw :: chks₁) = true →
                  checksHold fe₂ chks₁ = true :=
                fun fe₂ hh => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
              rw [annotateBindersOutPureFast_eq reuseForallE_eq']
              refine ⟨hMiss₁.weaken hTail, hMp₁.weaken hTail,
                allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
                  d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
                fun fe₂ hExt hc =>
                  constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                    d (some pw) stk.toList (k - 1) _ (hSR fe₂ hExt (hSub fe₂ (hTail fe₂ hc)))
                    (constsResolveFP_abstractRangeC (hResL fe₂ hExt (hTail fe₂ hc)))⟩
            · cases h

private theorem annotPureLamsWith_inv {fe₁ : FEnv .anon} {wh : WinHints} {lps : List LevelParam}
    {go : Nat → Expr .anon → AnnotMp → MissSet → List CommitCheck →
      Option (Expr .anon × AnnotMp × MissSet × List CommitCheck)}
    (hgoM : ∀ d e mp miss chks r mp' miss' chks',
      go d e mp miss chks = some (r, mp', miss', chks') →
      ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true)
    (hgoI : ∀ d e mp miss chks r mp' miss' chks',
      go d e mp miss chks = some (r, mp', miss', chks') →
      MissInv miss chks → AnnotMapInv fe₁ lps mp chks →
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → fvarsRes fe₂ e = true) →
      e.allLevelParamsDefined lps = true →
      MissInv miss' chks' ∧ AnnotMapInv fe₁ lps mp' chks' ∧
      r.allLevelParamsDefined lps = true ∧
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks' = true → constsResolveFP fe₂ r = true))
    {d : Nat} :
    ∀ pfuel t k fvs stk mp miss chks r mp' miss' chks',
      annotPureLamsWith fe₁ wh lps go d pfuel t k fvs stk mp miss chks =
        some (r, mp', miss', chks') →
      MissInv miss chks → AnnotMapInv fe₁ lps mp chks →
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → fvarsRes fe₂ t = true) →
      t.allLevelParamsDefined lps = true →
      (∀ v ∈ fvs.toList, v.allLevelParamsDefined lps = true ∧
        ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → fvarsRes fe₂ v = true) →
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → StkRes fe₂ stk.toList) →
      StkLP lps stk.toList →
      MissInv miss' chks' ∧ AnnotMapInv fe₁ lps mp' chks' ∧
      r.allLevelParamsDefined lps = true ∧
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks' = true → constsResolveFP fe₂ r = true)
  | 0, t, k, fvs, stk, mp, miss, chks, r, mp', miss', chks', h, hMiss, hMp, hFvs, hLp, hArr, hSR, hSL => by
    unfold annotPureLamsWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) mp miss chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      have hSub := hgoM _ _ _ _ _ _ _ _ _ hg
      have hFvsTo : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true →
          fvarsRes fe₂ (Expr.instantiateRev t fvs 0) = true :=
        fun fe₂ hExt hc => fvarsRes_instantiateRev (hFvs fe₂ hExt hc)
          (fun v hv => (hArr v hv).2 fe₂ hExt hc)
      have hLpTo : (Expr.instantiateRev t fvs 0).allLevelParamsDefined lps = true :=
        allLP_instantiateRev hLp (fun v hv => (hArr v hv).1)
      obtain ⟨hMiss₁, hMp₁, hLpL, hResL⟩ := hgoI _ _ _ _ _ _ _ _ _ hg hMiss hMp hFvsTo hLpTo
      cases hpw : proofPWF fe₁ leaf' with
      | some pw =>
        rw [hpw] at h; dsimp only at h
        split at h
        · next hPwOk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          rw [annotateBindersOutPureFast_eq reuseLam_eq']
          refine ⟨hMiss₁, hMp₁,
            allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
              d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
            fun fe₂ hExt hc =>
              constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                d (some pw) stk.toList (k - 1) _ (hSR fe₂ hExt (hSub fe₂ hc))
                (constsResolveFP_abstractRangeC (hResL fe₂ hExt hc))⟩
        · cases h
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessProofPWH fe₁ wh leaf' with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; dsimp only at h
          split at h
          · next hPwOk =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            have hTail : ∀ fe₂, checksHold fe₂ (.lamPW leaf' pw :: chks₁) = true →
                checksHold fe₂ chks₁ = true :=
              fun fe₂ hh => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
            rw [annotateBindersOutPureFast_eq reuseLam_eq']
            refine ⟨hMiss₁.weaken hTail, hMp₁.weaken hTail,
              allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
                d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
              fun fe₂ hExt hc =>
                constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                  d (some pw) stk.toList (k - 1) _ (hSR fe₂ hExt (hSub fe₂ (hTail fe₂ hc)))
                  (constsResolveFP_abstractRangeC (hResL fe₂ hExt (hTail fe₂ hc)))⟩
          · cases h
  | pfuel + 1, t, k, fvs, stk, mp, miss, chks, r, mp', miss', chks', h, hMiss, hMp, hFvs, hLp, hArr, hSR, hSL => by
    unfold annotPureLamsWith at h
    cases t with
    | lam ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
      have hFvsTy : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true →
          fvarsRes fe₂ (Expr.instantiateRev ty fvs 0) = true :=
        fun fe₂ hExt hc =>
          fvarsRes_instantiateRev ((Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt hc)).1)
            (fun v hv => (hArr v hv).2 fe₂ hExt hc)
      have hLpTy : (Expr.instantiateRev ty fvs 0).allLevelParamsDefined lps = true :=
        allLP_instantiateRev hLp.1.1 (fun v hv => (hArr v hv).1)
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) mp miss chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hSub := hgoM _ _ _ _ _ _ _ _ _ hg
        obtain ⟨hMiss₁, hMp₁, hLpT, hResT⟩ := hgoI _ _ _ _ _ _ _ _ _ hg hMiss hMp hFvsTy hLpTy
        have hArr' : ∀ v ∈ (fvs.push (Expr.fvar (d + k) ty')).toList,
            v.allLevelParamsDefined lps = true ∧
            ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks₁ = true → fvarsRes fe₂ v = true := by
          intro v hv
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
          rcases hv with hOld | rfl
          · exact ⟨(hArr v hOld).1, fun fe₂ hExt hc => (hArr v hOld).2 fe₂ hExt (hSub fe₂ hc)⟩
          · exact ⟨hLpT, fun fe₂ hExt hc => hResT fe₂ hExt hc⟩
        exact annotPureLamsWith_inv hgoM hgoI pfuel body (k + 1) _
          (.cons (Expr.lam ty body mb) ty' mb stk) mp₁ miss₁ chks₁ r mp' miss' chks' h
          hMiss₁ hMp₁
          (fun fe₂ hExt hc => (Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt (hSub fe₂ hc))).2)
          hLp.1.2 hArr'
          (fun fe₂ hExt hc => ⟨hResT fe₂ hExt hc, hSR fe₂ hExt (hSub fe₂ hc)⟩)
          ⟨hLpT, hLp.2, hSL⟩
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) mp miss chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁, miss₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hSub := hgoM _ _ _ _ _ _ _ _ _ hg
        have hFvsTo : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true →
            fvarsRes fe₂ (Expr.instantiateRev _ fvs 0) = true :=
          fun fe₂ hExt hc => fvarsRes_instantiateRev (hFvs fe₂ hExt hc)
            (fun v hv => (hArr v hv).2 fe₂ hExt hc)
        have hLpTo : (Expr.instantiateRev _ fvs 0).allLevelParamsDefined lps = true :=
          allLP_instantiateRev hLp (fun v hv => (hArr v hv).1)
        obtain ⟨hMiss₁, hMp₁, hLpL, hResL⟩ := hgoI _ _ _ _ _ _ _ _ _ hg hMiss hMp hFvsTo hLpTo
        cases hpw : proofPWF fe₁ leaf' with
        | some pw =>
          rw [hpw] at h; dsimp only at h
          split at h
          · next hPwOk =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            rw [annotateBindersOutPureFast_eq reuseLam_eq']
            refine ⟨hMiss₁, hMp₁,
              allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
                d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
              fun fe₂ hExt hc =>
                constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                  d (some pw) stk.toList (k - 1) _ (hSR fe₂ hExt (hSub fe₂ hc))
                  (constsResolveFP_abstractRangeC (hResL fe₂ hExt hc))⟩
          · cases h
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessProofPWH fe₁ wh leaf' with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; dsimp only at h
            split at h
            · next hPwOk =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              have hTail : ∀ fe₂, checksHold fe₂ (.lamPW leaf' pw :: chks₁) = true →
                  checksHold fe₂ chks₁ = true :=
                fun fe₂ hh => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
              rw [annotateBindersOutPureFast_eq reuseLam_eq']
              refine ⟨hMiss₁.weaken hTail, hMp₁.weaken hTail,
                allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
                  d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
                fun fe₂ hExt hc =>
                  constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                    d (some pw) stk.toList (k - 1) _ (hSR fe₂ hExt (hSub fe₂ (hTail fe₂ hc)))
                    (constsResolveFP_abstractRangeC (hResL fe₂ hExt (hTail fe₂ hc)))⟩
            · cases h

private theorem annotPure_inv {fe₁ : FEnv .anon} {wh : WinHints} {lps : List LevelParam}
    {natOk strOk : Bool} (hNat : natOk = natLitSupportedF fe₁) (hStr : strOk = strLitSupportedF fe₁) :
    ∀ fuel d e mp miss chks r mp' miss' chks',
      annotPure fe₁ wh lps natOk strOk fuel d e mp miss chks = some (r, mp', miss', chks') →
      MissInv miss chks → AnnotMapInv fe₁ lps mp chks →
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks = true → fvarsRes fe₂ e = true) →
      e.allLevelParamsDefined lps = true →
      MissInv miss' chks' ∧ AnnotMapInv fe₁ lps mp' chks' ∧
      r.allLevelParamsDefined lps = true ∧
      (∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks' = true → constsResolveFP fe₂ r = true)
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _, _ => nomatch h
  | fuel + 1, d, e, mp, miss, chks, r, mp', miss', chks', h, hMiss, hMp, hFvs, hLp => by
    have ih := annotPure_inv (fe₁ := fe₁) (wh := wh) (lps := lps) (natOk := natOk) (strOk := strOk) hNat hStr fuel
    have ihM := annotPure_chks (fe := fe₁) (wh := wh) (lps := lps) (natOk := natOk) (strOk := strOk) fuel
    unfold annotPure at h
    cases e with
    | bvar _ | sort _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨hMiss, hMp, hLp, fun _ _ _ => rfl⟩
    | const n us =>
      dsimp only at h
      cases hf : (fe₁.find? n).isSome with
      | true =>
        simp only [hf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hMiss, hMp, hLp, fun fe₂ hExt _ => isSome_mono hExt n hf⟩
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        cases hm : missContains miss n with
        | true =>
          simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨hMiss, hMp, hLp, fun fe₂ _ hc => hMiss n hm fe₂ hc⟩
        | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hTail : ∀ fe₂, checksHold fe₂ (.hasConst n :: chks) = true →
              checksHold fe₂ chks = true :=
            fun fe₂ hh => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
          exact ⟨hMiss.insert_hasConst, hMp.weaken hTail, hLp,
            fun fe₂ _ hc => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hc)).1⟩
    | fvar idx ty =>
      dsimp only at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨hMiss, hMp, hLp, fun fe₂ hExt hc => hFvs fe₂ hExt hc⟩
      · cases h
    | lit l =>
      cases l with
      | natVal n =>
        dsimp only at h
        cases hn : natOk with
        | true =>
          simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hn1 : natLitSupportedF fe₁ = true := by rwa [← hNat]
          exact ⟨hMiss, hMp, hLp, fun fe₂ hExt _ =>
            natLitSupportedF_imp_constsResolve (natLitSupportedF_mono' hExt hn1) n⟩
        | false => simp [hn] at h
      | strVal s =>
        dsimp only at h
        cases hs : strOk with
        | true =>
          simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hs1 : strLitSupportedF fe₁ = true := by rwa [← hStr]
          exact ⟨hMiss, hMp, hLp, fun fe₂ hExt _ =>
            strLitSupportedF_imp_constsResolve (strLitSupportedF_mono' hExt hs1) s⟩
        | false => simp [hs] at h
    | app f a =>
      dsimp only at h
      cases hmem : mp[Expr.app f a]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMiss, hMp, hLpH, hResH⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
        cases hf : annotPure fe₁ wh lps natOk strOk fuel d f mp miss chks with
        | none => rw [hf] at h; cases h
        | some pf =>
          obtain ⟨f', mp₁, miss₁, chks₁⟩ := pf
          rw [hf] at h; dsimp only at h
          have hSub1 := ihM _ _ _ _ _ _ _ _ _ hf
          obtain ⟨hMiss₁, hMp₁, hLpF, hResF⟩ := ih _ _ _ _ _ _ _ _ _ hf hMiss hMp
            (fun fe₂ hExt hc => (Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt hc)).1) hLp.1
          cases ha : annotPure fe₁ wh lps natOk strOk fuel d a mp₁ miss₁ chks₁ with
          | none => rw [ha] at h; cases h
          | some pa =>
            obtain ⟨a', mp₂, miss₂, chks₂⟩ := pa
            rw [ha] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            have hSub2 := ihM _ _ _ _ _ _ _ _ _ ha
            obtain ⟨hMiss₂, hMp₂, hLpA, hResA⟩ := ih _ _ _ _ _ _ _ _ _ ha hMiss₁ hMp₁
              (fun fe₂ hExt hc => (Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt (hSub1 fe₂ hc))).2) hLp.2
            rw [reuseAppWith_eq']
            have hLpR : (Expr.app f' a').allLevelParamsDefined lps = true := by
              simp [Expr.allLevelParamsDefined, hLpF, hLpA]
            have hResR : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks₂ = true →
                constsResolveFP fe₂ (Expr.app f' a') = true := fun fe₂ hExt hc => by
              simp [constsResolveFP, hResF fe₂ hExt (hSub2 fe₂ hc), hResA fe₂ hExt hc]
            exact ⟨hMiss₂, hMp₂.insert hLpR hResR, hLpR, hResR⟩
    | forallE ty body mb =>
      dsimp only at h
      cases hmem : mp[Expr.forallE ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMiss, hMp, hLpH, hResH⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
        cases hty : annotPure fe₁ wh lps natOk strOk fuel d ty mp miss chks with
        | none => rw [hty] at h; cases h
        | some pty =>
          obtain ⟨ty', mp₁, miss₁, chks₁⟩ := pty
          rw [hty] at h; dsimp only at h
          have hSub1 := ihM _ _ _ _ _ _ _ _ _ hty
          obtain ⟨hMiss₁, hMp₁, hLpT, hResT⟩ := ih _ _ _ _ _ _ _ _ _ hty hMiss hMp
            (fun fe₂ hExt hc => (Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt hc)).1) hLp.1.1
          cases hpi : annotPurePisWith fe₁ wh lps (annotPure fe₁ wh lps natOk strOk fuel) d
              (peelFuelTo true mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
              (.cons (Expr.forallE ty body mb) ty' mb .nil) mp₁ miss₁ chks₁ with
          | none => rw [hpi] at h; cases h
          | some ppi =>
            obtain ⟨res, mp₂, miss₂, chks₂⟩ := ppi
            rw [hpi] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            have hArr0 : ∀ v ∈ (#[Expr.fvar d ty'] : Array (Expr .anon)).toList,
                v.allLevelParamsDefined lps = true ∧
                ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks₁ = true → fvarsRes fe₂ v = true := by
              intro v hv
              simp only [List.mem_singleton] at hv
              subst hv
              exact ⟨hLpT, fun fe₂ hExt hc => hResT fe₂ hExt hc⟩
            obtain ⟨hMiss₂, hMp₂, hLpR, hResR⟩ := annotPurePisWith_inv ihM ih _ _ _ _ _ _ _ _ _ _ _ _ hpi
              hMiss₁ hMp₁
              (fun fe₂ hExt hc => (Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt (hSub1 fe₂ hc))).2)
              hLp.1.2 hArr0
              (fun fe₂ hExt hc => ⟨hResT fe₂ hExt hc, trivial⟩)
              ⟨hLpT, hLp.2, trivial⟩
            exact ⟨hMiss₂, hMp₂.insert hLpR hResR, hLpR, hResR⟩
    | lam ty body mb =>
      dsimp only at h
      cases hmem : mp[Expr.lam ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMiss, hMp, hLpH, hResH⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
        by_cases hbb : (Expr.lam ty body mb).bvarB = 0
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe₁ wh lps natOk strOk fuel d ty mp miss chks with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', mp₁, miss₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            have hSub1 := ihM _ _ _ _ _ _ _ _ _ hty
            obtain ⟨hMiss₁, hMp₁, hLpT, hResT⟩ := ih _ _ _ _ _ _ _ _ _ hty hMiss hMp
              (fun fe₂ hExt hc => (Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt hc)).1) hLp.1.1
            cases hlm : annotPureLamsWith fe₁ wh lps (annotPure fe₁ wh lps natOk strOk fuel) d
                (peelFuelTo false mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
                (.cons (Expr.lam ty body mb) ty' mb .nil) mp₁ miss₁ chks₁ with
            | none => rw [hlm] at h; cases h
            | some plm =>
              obtain ⟨res, mp₂, miss₂, chks₂⟩ := plm
              rw [hlm] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              have hArr0 : ∀ v ∈ (#[Expr.fvar d ty'] : Array (Expr .anon)).toList,
                  v.allLevelParamsDefined lps = true ∧
                  ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks₁ = true → fvarsRes fe₂ v = true := by
                intro v hv
                simp only [List.mem_singleton] at hv
                subst hv
                exact ⟨hLpT, fun fe₂ hExt hc => hResT fe₂ hExt hc⟩
              obtain ⟨hMiss₂, hMp₂, hLpR, hResR⟩ := annotPureLamsWith_inv ihM ih _ _ _ _ _ _ _ _ _ _ _ _ hlm
                hMiss₁ hMp₁
                (fun fe₂ hExt hc => (Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt (hSub1 fe₂ hc))).2)
                hLp.1.2 hArr0
                (fun fe₂ hExt hc => ⟨hResT fe₂ hExt hc, trivial⟩)
                ⟨hLpT, hLp.2, trivial⟩
              exact ⟨hMiss₂, hMp₂.insert hLpR hResR, hLpR, hResR⟩
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe₁ wh lps natOk strOk fuel d ty mp miss chks with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', mp₁, miss₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            have hSub1 := ihM _ _ _ _ _ _ _ _ _ hty
            obtain ⟨hMiss₁, hMp₁, hLpT, hResT⟩ := ih _ _ _ _ _ _ _ _ _ hty hMiss hMp
              (fun fe₂ hExt hc => (Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt hc)).1) hLp.1.1
            have hFvsOb : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks₁ = true →
                fvarsRes fe₂ (Expr.instantiate1C body (Expr.fvar d ty') 0) = true :=
              fun fe₂ hExt hc => fvarsRes_instantiate1C
                ((Bool.and_eq_true _ _ |>.mp (hFvs fe₂ hExt (hSub1 fe₂ hc))).2)
                (hResT fe₂ hExt hc)
            have hLpOb : (Expr.instantiate1C body (Expr.fvar d ty') 0).allLevelParamsDefined lps = true :=
              allLP_instantiate1C hLp.1.2 hLpT
            cases hb : annotPure fe₁ wh lps natOk strOk fuel (d + 1)
                (Expr.instantiate1C body (Expr.fvar d ty') 0) mp₁ miss₁ chks₁ with
            | none => rw [hb] at h; cases h
            | some pb =>
              obtain ⟨body', mp₂, miss₂, chks₂⟩ := pb
              rw [hb] at h; dsimp only at h
              have hSub2 := ihM _ _ _ _ _ _ _ _ _ hb
              obtain ⟨hMiss₂, hMp₂, hLpB, hResB⟩ := ih _ _ _ _ _ _ _ _ _ hb hMiss₁ hMp₁ hFvsOb hLpOb
              by_cases hpwW : (!pwWritten mb.pw) = true
              · simp only [hpwW, ↓reduceIte] at h
                cases hpw : proofPWF fe₁ body' with
                | some pw =>
                  rw [hpw] at h; dsimp only at h
                  by_cases hPwOk : pw.paramsDefined lps = true
                  · simp only [hPwOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                    rw [reuseLam_eq']
                    have hLpR : (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw pw)).allLevelParamsDefined lps = true := by
                      simp [Expr.allLevelParamsDefined, hLpT, allLP_abstract1C hLpB, BinderMeta.withPw_eq, hPwOk]
                    have hResR : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks₂ = true →
                        constsResolveFP fe₂ (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw pw)) = true :=
                      fun fe₂ hExt hc => by
                        simp [constsResolveFP, hResT fe₂ hExt (hSub2 fe₂ hc),
                          constsResolveFP_abstract1C (hResB fe₂ hExt hc)]
                    exact ⟨hMiss₂, hMp₂.insert hLpR hResR, hLpR, hResR⟩
                  · simp only [hPwOk, Bool.false_eq_true, ↓reduceIte] at h; cases h
                | none =>
                  rw [hpw] at h; dsimp only at h
                  cases hgp : guessProofPWH fe₁ wh body' with
                  | none => rw [hgp] at h; cases h
                  | some pw =>
                    rw [hgp] at h; dsimp only at h
                    by_cases hPwOk : pw.paramsDefined lps = true
                    · simp only [hPwOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                      have hTail : ∀ fe₂, checksHold fe₂ (.lamPW body' pw :: chks₂) = true →
                          checksHold fe₂ chks₂ = true :=
                        fun fe₂ hh => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
                      rw [reuseLam_eq']
                      have hLpR : (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw pw)).allLevelParamsDefined lps = true := by
                        simp [Expr.allLevelParamsDefined, hLpT, allLP_abstract1C hLpB, BinderMeta.withPw_eq, hPwOk]
                      have hResR : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ (.lamPW body' pw :: chks₂) = true →
                          constsResolveFP fe₂ (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw pw)) = true :=
                        fun fe₂ hExt hc => by
                          simp [constsResolveFP, hResT fe₂ hExt (hSub2 fe₂ (hTail fe₂ hc)),
                            constsResolveFP_abstract1C (hResB fe₂ hExt (hTail fe₂ hc))]
                      exact ⟨hMiss₂.weaken hTail, (hMp₂.weaken hTail).insert hLpR hResR, hLpR, hResR⟩
                    · simp only [hPwOk, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hpwW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                rw [reuseLam_eq']
                have hLpR : (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw mb.pw)).allLevelParamsDefined lps = true := by
                  simp [Expr.allLevelParamsDefined, hLpT, allLP_abstract1C hLpB, BinderMeta.withPw_eq, hLp.2]
                have hResR : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks₂ = true →
                    constsResolveFP fe₂ (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw mb.pw)) = true :=
                  fun fe₂ hExt hc => by
                    simp [constsResolveFP, hResT fe₂ hExt (hSub2 fe₂ hc),
                      constsResolveFP_abstract1C (hResB fe₂ hExt hc)]
                exact ⟨hMiss₂, hMp₂.insert hLpR hResR, hLpR, hResR⟩
    | letE ty v b n =>
      dsimp only at h
      cases hmem : mp[Expr.letE ty v b n]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMiss, hMp, hLpH, hResH⟩
      | none => rw [hmem] at h; cases h
    | proj sn i sub =>
      dsimp only at h
      cases hmem : mp[Expr.proj sn i sub]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMiss, hMp, hLpH, hResH⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        cases fuel with
        | zero => simp at h
        | succ fuel' =>
          dsimp only at h
          cases hsub : annotPure fe₁ wh lps natOk strOk (fuel' + 1) d sub mp miss chks with
          | none => rw [hsub] at h; cases h
          | some psub =>
            obtain ⟨e', mp₁, miss₁, chks₁⟩ := psub
            rw [hsub] at h; dsimp only at h
            obtain ⟨hMiss₁, hMp₁, hLpE, hResE⟩ := ih _ _ _ _ _ _ _ _ _ hsub hMiss hMp hFvs hLp
            cases e' with
            | fvar idx ty =>
              dsimp only at h
              by_cases hlt : idx < d
              · simp only [hlt, ↓reduceIte] at h
                by_cases hst : isStuckIndTy fe₁ sn ty = true
                · simp only [hst, ↓reduceIte] at h
                  cases hfp : fe₁.findProj? sn i with
                  | none => rw [hfp] at h; cases h
                  | some entry =>
                    rw [hfp] at h; dsimp only at h
                    by_cases hnp : ((Expr.getAppArgsC ty).length == entry.numParams) = true
                    · simp only [hnp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                      rw [reuseProjWith_eq']
                      have hSn1 : (fe₁.find? sn).isSome = true := isStuckIndTy_find?_isSome hst
                      have hResR : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ chks₁ = true →
                          constsResolveFP fe₂ (Expr.proj sn i (Expr.fvar idx ty)) = true :=
                        fun fe₂ hExt hc => by
                          have hTy : constsResolveFP fe₂ ty = true := by simpa [constsResolveFP] using hResE fe₂ hExt hc
                          simp [constsResolveFP, isSome_mono hExt sn hSn1, hTy]
                      exact ⟨hMiss₁, hMp₁.insert hLpE hResR, hLpE, hResR⟩
                    · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
                  cases hip : wh.indParams[sn]? with
                  | none => rw [hip] at h; cases h
                  | some npf =>
                    obtain ⟨nP, nF⟩ := npf
                    rw [hip] at h; dsimp only at h
                    by_cases hcond : (decide (i < nF) && ((Expr.getAppArgsC ty).length == nP)) = true
                    · simp only [hcond, ↓reduceIte] at h
                      cases hfn : ty.getAppFn with
                      | const c us =>
                        rw [hfn] at h; dsimp only at h
                        by_cases hcs : (c == sn) = true
                        · simp only [hcs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                          have hTail : ∀ fe₂, checksHold fe₂ (.projFvar sn i ty :: chks₁) = true →
                              checksHold fe₂ chks₁ = true :=
                            fun fe₂ hh => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2
                          rw [reuseProjWith_eq']
                          have hResR : ∀ fe₂, FEnvExt fe₁ fe₂ → checksHold fe₂ (.projFvar sn i ty :: chks₁) = true →
                              constsResolveFP fe₂ (Expr.proj sn i (Expr.fvar idx ty)) = true :=
                            fun fe₂ hExt hc => by
                              have hHead := (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hc)).1
                              have hst2 := (Bool.and_eq_true _ _ |>.mp hHead).1
                              have hTy : constsResolveFP fe₂ ty = true := by simpa [constsResolveFP] using hResE fe₂ hExt (hTail fe₂ hc)
                              simp [constsResolveFP, isStuckIndTy_find?_isSome hst2, hTy]
                          exact ⟨hMiss₁.weaken hTail, (hMp₁.weaken hTail).insert hLpE hResR, hLpE, hResR⟩
                        · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at h; cases h
                      | _ => rw [hfn] at h; cases h
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h; cases h
            | _ => cases h

/-! ## Proof-Carrying Parallel Pre-Annotation (`PreAnnotEntry`) -/

private inductive PreAnnotEntry (ev : Evidences .anon) (feSnap : FEnv .anon) (core : CoreConfig) (pd : Declaration .anon) where
  | thm (cvA : ConstantVal .anon) (value : Expr .anon) (chks : List CommitCheck)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        FEnvExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        checksHold fe chks = true →
        s.core = core →
        ∃ s₁, s₁.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.thmInfo cvA value),
                  pend.push ⟨⟨.thm, cvA, value⟩, pos, fe.visibleBelow⟩), s₁))
  | defn (cvA : ConstantVal .anon) (jv : Expr .anon) (hint : ReducibilityHint)
      (chks : List CommitCheck)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        FEnvExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        checksHold fe chks = true →
        s.core = core →
        ∃ s₂, s₂.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.defnInfo cvA jv hint),
                  pend.push ⟨⟨.defn, cvA, jv⟩, pos, fe.visibleBelow⟩), s₂))
  | opaq (cvA : ConstantVal .anon) (jv : Expr .anon) (chks : List CommitCheck)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        FEnvExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        checksHold fe chks = true →
        s.core = core →
        ∃ s₂, s₂.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.axiomInfo cvA),
                  pend.push ⟨⟨.opaque, cvA, jv⟩, pos, fe.visibleBelow⟩), s₂))
  | knotThm (cvA : ConstantVal .anon) (value : Expr .anon)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        ClosedExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        s.core = core →
        ∃ s₁, s₁.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.thmInfo cvA value),
                  pend.push ⟨⟨.thm, cvA, value⟩, pos, fe.visibleBelow⟩), s₁))
  | knotDefn (cvA : ConstantVal .anon) (jv : Expr .anon) (hint : ReducibilityHint)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        ClosedExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        s.core = core →
        ∃ s₁, s₁.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.defnInfo cvA jv hint),
                  pend.push ⟨⟨.defn, cvA, jv⟩, pos, fe.visibleBelow⟩), s₁))
  | knotOpaq (cvA : ConstantVal .anon) (jv : Expr .anon)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        ClosedExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        s.core = core →
        ∃ s₁, s₁.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.axiomInfo cvA),
                  pend.push ⟨⟨.opaque, cvA, jv⟩, pos, fe.visibleBelow⟩), s₁))
  | blockInd (added : List (ConstantInfo .anon)) (ctorNames : List (Key .anon))
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        ClosedExt feSnap fe →
        IdxBounded feSnap →
        IdxBounded fe →
        (∀ k ci, feSnap.find? k = some ci → ci.name = k) →
        NoOrphanProjAux fe →
        (∀ c ∈ added, fe.find? c.name = none) →
        (∀ c ∈ ctorNames, fe.find? c = none) →
        s.core = core →
        ∃ s₁, s₁.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, FEnv.pushAll added fe, pend), s₁))
  | knotDivMod (cvA : ConstantVal .anon) (jv : Expr .anon) (hint : ReducibilityHint)
      (proofs : List (Expr .anon))
      (h : ∀ (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        ClosedExt feSnap fe →
        IdxBounded feSnap →
        IdxBounded fe →
        (fe.find? cvA.name).isSome = false →
        evidenceLocal fe.find? cvA.name jv proofs = true →
        s.core = core →
        ∃ s₁, s₁.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.defnInfo cvA jv hint), pend), s₁))
  | fallback

private theorem annotConstantValC_of_pure {feSnap fe : FEnv .anon} {wh : WinHints}
    {natOk strOk : Bool} (hExt : FEnvExt feSnap fe)
    (hNat : natOk = natLitSupportedF feSnap) (hStr : strOk = strLitSupportedF feSnap)
    {cv : ConstantVal .anon} {s : CState .anon} {mp mp₁ : AnnotMp} {miss miss₁ : MissSet}
    {jty : Expr .anon} {chks chks₁ : List CommitCheck}
    (hFresh : (fe.find? cv.name).isSome = false)
    (hResB : reservedBasisNames.contains cv.name = false)
    (hProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hBvar : Expr.looseBVarsBounded 0 cv.type = true)
    (hFvar : Expr.hasFvar cv.type = false)
    (hMp : s.annotC = mp)
    (hAnn : annotPure feSnap wh cv.levelParams natOk strOk checkFuel 0 cv.type mp miss chks =
      some (jty, mp₁, miss₁, chks₁))
    (hChks : checksHold fe chks₁ = true)
    (hLpTy : Expr.allLevelParamsDefinedC cv.levelParams cv.type = true)
    (hLpJ : jty.allLevelParamsDefined cv.levelParams = true)
    (hCR : constsResolveFP fe jty = true) :
    annotConstantValC .verified fe cv s =
      .ok ((⟨cv.name, cv.levelParams, jty⟩, jty), { s with annotC := mp₁ }) := by
  have hLpJ' : Expr.allLevelParamsDefinedC cv.levelParams jty = true := by
    rwa [Expr.allLevelParamsDefinedC_spec]
  have hCR' : constsResolveFC fe jty = true := by
    unfold constsResolveFC; rwa [Expr.resBool_eq]
  unfold annotConstantValC
  simp only [hFresh, hResB, hProj, hNodup, hBvar, hFvar, Bool.false_eq_true, ↓reduceIte,
    bind, StateT.bind, pure, Except.bind]
  rw [annotPure_eq_coreKnotI hExt hNat hStr checkFuel 0 cv.type mp miss chks jty mp₁ miss₁ chks₁ s hAnn hChks hMp]
  dsimp only [Except.bind]
  simp only [hLpTy, hLpJ', hCR', Bool.and_self, ↓reduceIte, pure, StateT.pure, Except.pure]

private theorem annotValC_of_pure {feSnap fe : FEnv .anon} {wh : WinHints}
    {natOk strOk : Bool} (hExt : FEnvExt feSnap fe)
    (hNat : natOk = natLitSupportedF feSnap) (hStr : strOk = strLitSupportedF feSnap)
    {cvA : ConstantVal .anon} {value jv : Expr .anon} {s₁ : CState .anon}
    {mp₁ mp₂ : AnnotMp} {miss₁ miss₂ : MissSet} {chks₁ chks₂ : List CommitCheck}
    (hBvar : Expr.looseBVarsBounded 0 value = true)
    (hFvar : value.hasFvar = false)
    (hMp : s₁.annotC = mp₁)
    (hAnn : annotPure feSnap wh cvA.levelParams natOk strOk checkFuel 0 value mp₁ miss₁ chks₁ =
      some (jv, mp₂, miss₂, chks₂))
    (hChks : checksHold fe chks₂ = true)
    (hLpV : Expr.allLevelParamsDefinedC cvA.levelParams value = true)
    (hLpJ : jv.allLevelParamsDefined cvA.levelParams = true)
    (hCR : constsResolveFP fe jv = true) :
    annotValC .verified fe cvA value s₁ = .ok (jv, { s₁ with annotC := {} }) := by
  have hLpJ' : Expr.allLevelParamsDefinedC cvA.levelParams jv = true := by
    rwa [Expr.allLevelParamsDefinedC_spec]
  have hCR' : constsResolveFC fe jv = true := by
    unfold constsResolveFC; rwa [Expr.resBool_eq]
  unfold annotValC
  simp only [hBvar, hFvar, hLpV, Bool.false_eq_true, ↓reduceIte,
    bind, StateT.bind, pure, Except.bind]
  rw [annotPure_eq_coreKnotI hExt hNat hStr checkFuel 0 value mp₁ miss₁ chks₁ jv mp₂ miss₂ chks₂ s₁ hAnn hChks hMp]
  dsimp only [modify, MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind]
  simp only [hLpJ', hCR', ↓reduceIte, pure, StateT.pure, Except.pure]

private theorem reset_eq_mk {s : CState .anon} {core : CoreConfig} (h : s.core = core) :
    s.reset = { core } := by
  unfold CState.reset; rw [h]

@[noinline] private def annotConstantValCAnon (fe : FEnv .anon) (cv : ConstantVal .anon)
    (s : CState .anon) :
    Except (CheckError .anon) ((ConstantVal .anon × Expr .anon) × CState .anon) :=
  annotConstantValC .verified (md := .anon) fe cv s

@[noinline] private def annotValueCAnon (fe : FEnv .anon) (cv : ConstantVal .anon)
    (value : Expr .anon) (s : CState .anon) :
    Except (CheckError .anon) ((ConstantVal .anon × Expr .anon × Expr .anon) × CState .anon) :=
  annotValueC .verified (md := .anon) fe cv value s

@[noinline] private def checkBlockSAnon (fe : FEnv .anon) (block : List (ConstantInfo .anon))
    (p₀ : BlockParts .anon) (s : CState .anon) :
    Except (CheckError .anon) (FEnv .anon × CState .anon) :=
  checkBlockS .verified (md := .anon) fe block p₀ s

@[noinline] private def checkDeclCAnon (ev : Evidences .anon) (fe : FEnv .anon)
    (pd : Declaration .anon) (s : CState .anon) :
    Except (CheckError .anon) (FEnv .anon × CState .anon) :=
  Cached.checkDeclC .verified (md := .anon) ev fe pd s

private def pushAllAnon : List (ConstantInfo .anon) → FEnv .anon → FEnv .anon
  | [], fe => fe
  | ci :: rest, fe => pushAllAnon rest (fe.push ci)

private theorem pushAllAnon_eq :
    ∀ cis (fe : FEnv .anon), pushAllAnon cis fe = FEnv.pushAll cis fe
  | [], _ => rfl
  | ci :: rest, fe => pushAllAnon_eq rest (fe.push ci)

private theorem annotValueC_name_eq {fe : FEnv .anon} {cv cvA : ConstantVal .anon}
    {value jty jv : Expr .anon} {s s' : CState .anon}
    (h : annotValueC .verified fe cv value s = .ok ((cvA, jty, jv), s')) :
    cvA.name = cv.name := by
  unfold annotValueC at h
  dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind] at h
  cases hcv : annotConstantValC .verified fe cv s.reset with
  | error e => rw [hcv] at h; cases h
  | ok p =>
    obtain ⟨⟨cvA₀, jty₀⟩, s₁⟩ := p
    rw [hcv] at h; dsimp only [Except.bind] at h
    cases hv : annotValC .verified fe cvA₀ value s₁ with
    | error e => rw [hv] at h; cases h
    | ok q =>
      rw [hv] at h; dsimp only [Except.bind] at h
      obtain ⟨hEq, _⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      exact (annotConstantValC_fresh .verified fe cv s.reset (cvA₀, jty₀) s₁ hcv).1

private theorem find?_push_of_bounded {fe : FEnv .anon} (hb : IdxBounded fe)
    (ci : ConstantInfo .anon) (k : Key .anon) :
    (fe.push ci).find? k = if ci.name = k then some ci else fe.find? k := by
  rw [FEnv.find?_eq_mergedIdxGet?, FEnv.mergedIdxGet?_push, FEnv.find?_eq_mergedIdxGet?]
  simp only [FEnv.push]
  by_cases h : ci.name = k
  · simp [h]
  · have hb' : (ci.name == k) = false := beq_false_of_ne h
    simp only [h, ↓reduceIte, hb']
    cases hm : fe.mergedIdxGet? k with
    | none => rfl
    | some p =>
      have hlt : p.1 < fe.visibleBelow := hb k p.1 p.2 hm
      have hlt' : p.1 < fe.visibleBelow + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']

private theorem FEnvExt.push_of_bounded {fe₁ fe₂ : FEnv .anon}
    (hExt : FEnvExt fe₁ fe₂) (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    (ci : ConstantInfo .anon) :
    FEnvExt (fe₁.push ci) (fe₂.push ci) := by
  intro k ci₀ hk
  rw [find?_push_of_bounded hb₁ ci k] at hk
  rw [find?_push_of_bounded hb₂ ci k]
  by_cases h : ci.name = k
  · simp only [h, ↓reduceIte] at hk ⊢; exact hk
  · simp only [h, ↓reduceIte] at hk ⊢; exact hExt k ci₀ hk

private theorem natOpCodF_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {c : Key .anon} {e : Expr .anon} (h : natOpCodF fe₁ c e = true) :
    natOpCodF fe₂ c e = true := by
  unfold natOpCodF at h ⊢
  by_cases hc : (c = natBeqName || c = natBleName) = true
  · simp only [hc, ↓reduceIte, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    cases hf : fe₁.find? boolName with
    | none => rw [hf] at h; exact nomatch h.2
    | some ci => rw [hExt _ _ hf]; rw [hf] at h; exact h.2
  · simp only [hc] at h ⊢; exact h

private theorem natOpTyPinnedF_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {c : Key .anon} {ty : Expr .anon} (h : natOpTyPinnedF fe₁ c ty = true) :
    natOpTyPinnedF fe₂ c ty = true := by
  unfold natOpTyPinnedF at h ⊢
  by_cases hc : c = natPredName
  · simp only [hc, ↓reduceIte] at h ⊢
    cases ty with
    | forallE dom body mb =>
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, natOpCodF_mono hExt h.2⟩
    | _ => exact nomatch h
  · simp only [hc, ↓reduceIte] at h ⊢
    cases ty with
    | forallE dom body mb =>
      cases body with
      | forallE dom2 body2 mb2 =>
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, natOpCodF_mono hExt h.2⟩
      | _ => exact nomatch h
    | _ => exact nomatch h

private theorem natOpStoredOkF_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {n : Key .anon} (h : natOpStoredOkF fe₁ n = true) :
    natOpStoredOkF fe₂ n = true := by
  unfold natOpStoredOkF at h ⊢
  cases hf : fe₁.find? n with
  | none => rw [hf] at h; exact nomatch h
  | some ci =>
    rw [hExt _ _ hf]
    rw [hf] at h
    cases ci with
    | defnInfo cv v hint =>
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, natOpTyPinnedF_mono hExt h.2⟩
    | _ => exact nomatch h

private theorem natOpGuardF_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {c : Key .anon} (h : natOpGuardF fe₁ c = true) :
    natOpGuardF fe₂ c = true := by
  unfold natOpGuardF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨natLitSupportedF_mono' hExt h.1.1, List.all_eq_true.mpr fun n hn => ?_⟩, ?_⟩
  · have hn1 := List.all_eq_true.mp h.1.2 n hn
    cases hf : fe₁.find? n with
    | none => rw [hf] at hn1; exact nomatch hn1
    | some ci => rw [hExt _ _ hf]; rw [hf] at hn1; exact hn1
  · have h2 := h.2
    by_cases hc : (decide (c = natBeqName) || decide (c = natBleName) || natDivModNames.contains c) = true
    · simp only [hc, ↓reduceIte, Bool.and_eq_true] at h2 ⊢
      refine ⟨?_, ?_⟩
      · cases hf : fe₁.find? boolTrueName with
        | none => rw [hf] at h2; exact nomatch h2.1
        | some ci => rw [hExt _ _ hf]; rw [hf] at h2; exact h2.1
      · cases hf : fe₁.find? boolFalseName with
        | none => rw [hf] at h2; exact nomatch h2.2
        | some ci => rw [hExt _ _ hf]; rw [hf] at h2; exact h2.2
    · simp only [hc] at h2 ⊢; exact h2

private theorem divModEnvGuardF_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {c : Key .anon} (h : divModEnvGuardF fe₁ c = true) :
    divModEnvGuardF fe₂ c = true := by
  unfold divModEnvGuardF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨⟨natOpGuardF_mono hExt h.1.1.1.1,
    List.all_eq_true.mpr fun n hn => natOpStoredOkF_mono hExt (List.all_eq_true.mp h.1.1.1.2 n hn)⟩,
    ?_⟩, ?_⟩, ?_⟩
  · have heq : fe₁.find? eqName = some eqA := eq_of_beq h.1.1.2
    rw [hExt _ _ heq]; simp
  · cases hf : fe₁.find? boolTrueName with
    | none => rw [hf] at h; exact nomatch h.1.2
    | some ci => rw [hExt _ _ hf]; rw [hf] at h; exact h.1.2
  · cases hf : fe₁.find? boolFalseName with
    | none => rw [hf] at h; exact nomatch h.2
    | some ci => rw [hExt _ _ hf]; rw [hf] at h; exact h.2

private theorem constsResolveF_mono_ext {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {e : Expr .anon} (h : Expr.constsResolveF fe₁ e = true) :
    Expr.constsResolveF fe₂ e = true := by
  rw [← constsResolveFP_spec] at h ⊢
  exact constsResolveFP_mono hExt h

private theorem divModCertGuardF_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {c : Key .anon} {annVal : Expr .anon} {hyps : List (Expr .anon)} {eqE proof : Expr .anon}
    (h : divModCertGuardF fe₁ c annVal hyps eqE proof = true) :
    divModCertGuardF fe₂ c annVal hyps eqE proof = true := by
  unfold divModCertGuardF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩,
    constsResolveF_mono_ext hExt h.1.1.2⟩,
    List.all_eq_true.mpr fun x hx => constsResolveF_mono_ext hExt (List.all_eq_true.mp h.1.2 x hx)⟩,
    constsResolveF_mono_ext hExt h.2⟩

private theorem divModCertsGuardF_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {proofs : List (Expr .anon)} {c : Key .anon} {annVal : Expr .anon}
    (h : divModCertsGuardF proofs fe₁ c annVal = true) :
    divModCertsGuardF proofs fe₂ c annVal = true := by
  unfold divModCertsGuardF at h ⊢
  exact List.all_eq_true.mpr fun p hp => divModCertGuardF_mono hExt (List.all_eq_true.mp h p hp)

private theorem constsResolveFP_divModCertApplied {fe : FEnv .anon}
    (hNat : (fe.find? natName).isSome = true)
    {proofS : Expr .anon} {hyps : List (Expr .anon)}
    (hPrf : constsResolveFP fe proofS = true)
    (hHyps : ∀ h ∈ hyps, constsResolveFP fe h = true) :
    constsResolveFP fe (divModCertApplied proofS hyps) = true := by
  unfold divModCertApplied
  have hBase : constsResolveFP fe
      (.app (.app proofS (.fvar 0 (.const natName []))) (.fvar 1 (.const natName []))) = true := by
    simp [hPrf, hNat]
  cases hyps with
  | nil => exact hBase
  | cons h1 rest =>
    cases rest with
    | nil => simp [hBase, hHyps h1 (by simp)]
    | cons h2 rest2 =>
      cases rest2 with
      | nil => simp [hBase, hHyps h1 (by simp), hHyps h2 (by simp)]
      | cons _ _ => exact hBase

private theorem natName_isSome_of_divModEnvGuard {fe : FEnv .anon} (hb : IdxBounded fe)
    {cvA : ConstantVal .anon} {jv : Expr .anon} {hint : ReducibilityHint} {c : Key .anon}
    (hg : divModEnvGuardF (fe.push (.defnInfo cvA jv hint)) c = true) :
    (fe.find? natName).isSome = true := by
  have hNatInd : natIndOk ((fe.push (.defnInfo cvA jv hint)).find? natName) = true := by
    unfold divModEnvGuardF natOpGuardF natLitSupportedF at hg
    simp only [Bool.and_eq_true] at hg
    exact hg.1.1.1.1.1.1.1.1
  rw [find?_push_of_bounded hb (.defnInfo cvA jv hint) natName] at hNatInd
  dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hNatInd
  by_cases heq : cvA.name = natName
  · simp only [heq, ↓reduceIte] at hNatInd
    exact nomatch hNatInd
  · simp only [heq, ↓reduceIte] at hNatInd
    cases hf : fe.find? natName with
    | none => rw [hf] at hNatInd; exact nomatch hNatInd
    | some _ => rfl

private theorem checkConstantValC_ext {fe₁ fe₂ : FEnv .anon}
    (hClosed : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt .verified fe₁ fe₂ checkFuel)
    {cv : ConstantVal .anon} {s s' : CState .anon} {cvA : ConstantVal .anon} {jty : Expr .anon}
    (hFresh₂ : (fe₂.find? cv.name).isSome = false)
    (hTyFP : constsResolveFP fe₁ cv.type = true)
    (hs : StateClosed fe₁ s)
    (hRun : checkConstantValC .verified fe₁ cv s = .ok ((cvA, jty), s')) :
    checkConstantValC .verified fe₂ cv s = .ok ((cvA, jty), s') ∧
    cvA = ⟨cv.name, cv.levelParams, jty⟩ ∧
    constsResolveFP fe₁ jty = true ∧
    StateClosed fe₁ s' := by
  unfold checkConstantValC at hRun ⊢
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.map] at hRun ⊢
  cases hf1 : (fe₁.find? cv.name).isSome with
  | true => rw [hf1] at hRun; exact nomatch hRun
  | false =>
    simp only [hf1, hFresh₂, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
    cases hResB : reservedBasisNames.contains cv.name with
    | true => rw [hResB] at hRun; exact nomatch hRun
    | false =>
      simp only [hResB, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
      cases hProj : cv.name.isProjFnShape with
      | true => rw [hProj] at hRun; exact nomatch hRun
      | false =>
        simp only [hProj, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
        cases hNd : LevelParam.nodup cv.levelParams with
        | false => rw [hNd] at hRun; exact nomatch hRun
        | true =>
          simp only [hNd, ↓reduceIte] at hRun ⊢
          cases hBv : Expr.looseBVarsBounded 0 cv.type with
          | false => rw [hBv] at hRun; exact nomatch hRun
          | true =>
            simp only [hBv, ↓reduceIte] at hRun ⊢
            cases hFv : Expr.hasFvar cv.type with
            | true => rw [hFv] at hRun; exact nomatch hRun
            | false =>
              simp only [hFv, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
              dsimp only [StateT.bind, StateT.pure, Except.bind, Except.pure] at hRun ⊢
              obtain ⟨hAnnEq, hAnnCl⟩ := hKnot.annotate 0 cv.type s hTyFP hs
              rw [← hAnnEq]
              cases hAnn : (coreKnotI .verified fe₁ checkFuel).annotate 0 cv.type s with
              | error e => rw [hAnn] at hRun; exact nomatch hRun
              | ok p =>
                obtain ⟨jty₀, s₁⟩ := p
                rw [hAnn] at hRun; dsimp only [bind, Except.bind] at hRun ⊢
                obtain ⟨hjtyFP, hs₁⟩ := hAnnCl jty₀ s₁ hAnn
                cases hLp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
                    Expr.allLevelParamsDefinedC cv.levelParams jty₀) with
                | false => rw [hLp] at hRun; exact nomatch hRun
                | true =>
                  simp only [hLp, ↓reduceIte] at hRun ⊢
                  have hCR1 : constsResolveFC fe₁ jty₀ = true := by
                    rw [constsResolveFC_eq_FP]; exact hjtyFP
                  have hCR2 : constsResolveFC fe₂ jty₀ = true := by
                    rw [constsResolveFC_eq_FP]; exact hClosed.constsResolveFP_mono hjtyFP
                  simp only [hCR1, hCR2, ↓reduceIte] at hRun ⊢
                  dsimp only [StateT.bind, bind, Except.bind] at hRun ⊢
                  obtain ⟨hInfEq, hInfCl⟩ := hKnot.infer 0 jty₀ s₁ hjtyFP hs₁
                  rw [← hInfEq]
                  cases hInf : (coreKnotI .verified fe₁ checkFuel).infer 0 jty₀ s₁ with
                  | error e => rw [hInf] at hRun; exact nomatch hRun
                  | ok q =>
                    obtain ⟨jsty, s₂⟩ := q
                    rw [hInf] at hRun; dsimp only [bind, Except.bind, StateT.bind] at hRun ⊢
                    obtain ⟨hjstyFP, hs₂⟩ := hInfCl jsty s₂ hInf
                    obtain ⟨hSortEq, hSortCl⟩ := ensureSortI_ext hKnot hjstyFP hs₂
                    unfold opSIxC at hRun ⊢
                    rw [← hSortEq]
                    cases hSort : ensureSortI (coreKnotI .verified fe₁ checkFuel) 0 jsty s₂ with
                    | error e => rw [hSort] at hRun; exact nomatch hRun
                    | ok r =>
                      obtain ⟨u, s₃⟩ := r
                      rw [hSort] at hRun; dsimp only [bind, Except.bind, StateT.pure, pure, Except.pure] at hRun ⊢
                      obtain ⟨hPair, rfl⟩ := Prod.mk.inj (Except.ok.inj hRun)
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
                      exact ⟨rfl, rfl, hjtyFP, hSortCl u s₃ hSort⟩

private theorem checkDefnValC_ext {fe₁ fe₂ : FEnv .anon}
    (hClosed : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt .verified fe₁ fe₂ checkFuel)
    {cvA : ConstantVal .anon} {jty value : Expr .anon} {hint : ReducibilityHint}
    {s s' : CState .anon} {fe₁' : FEnv .anon}
    (hjtyFP : constsResolveFP fe₁ jty = true)
    (hValFP : constsResolveFP fe₁ value = true)
    (hs : StateClosed fe₁ s)
    (hRun : checkDefnValC .verified fe₁ cvA jty value hint s = .ok (fe₁', s')) :
    ∃ jv,
      fe₁' = fe₁.push (.defnInfo cvA jv hint) ∧
      checkDefnValC .verified fe₂ cvA jty value hint s = .ok (fe₂.push (.defnInfo cvA jv hint), s') ∧
      constsResolveFP fe₁ jv = true ∧
      StateClosed fe₁ s' := by
  unfold checkDefnValC at hRun ⊢
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.map] at hRun ⊢
  cases hBv : Expr.looseBVarsBounded 0 value with
  | false => rw [hBv] at hRun; exact nomatch hRun
  | true =>
    simp only [hBv, ↓reduceIte] at hRun ⊢
    cases hFv : value.hasFvar with
    | true => rw [hFv] at hRun; exact nomatch hRun
    | false =>
      simp only [hFv, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
      dsimp only [StateT.bind, StateT.pure, Except.bind, Except.pure] at hRun ⊢
      obtain ⟨hAnnEq, hAnnCl⟩ := hKnot.annotate 0 value s hValFP hs
      rw [← hAnnEq]
      cases hAnn : (coreKnotI .verified fe₁ checkFuel).annotate 0 value s with
      | error e => rw [hAnn] at hRun; exact nomatch hRun
      | ok p =>
        obtain ⟨jv, s₁⟩ := p
        rw [hAnn] at hRun; dsimp only [bind, Except.bind] at hRun ⊢
        obtain ⟨hjvFP, hs₁⟩ := hAnnCl jv s₁ hAnn
        cases hLp : (Expr.allLevelParamsDefinedC cvA.levelParams value &&
            Expr.allLevelParamsDefinedC cvA.levelParams jv) with
        | false => rw [hLp] at hRun; exact nomatch hRun
        | true =>
          simp only [hLp, ↓reduceIte] at hRun ⊢
          have hCR1 : constsResolveFC fe₁ jv = true := by
            rw [constsResolveFC_eq_FP]; exact hjvFP
          have hCR2 : constsResolveFC fe₂ jv = true := by
            rw [constsResolveFC_eq_FP]; exact hClosed.constsResolveFP_mono hjvFP
          simp only [hCR1, hCR2, ↓reduceIte] at hRun ⊢
          dsimp only [StateT.bind, bind, Except.bind] at hRun ⊢
          obtain ⟨hInfEq, hInfCl⟩ := hKnot.infer 0 jv s₁ hjvFP hs₁
          rw [← hInfEq]
          cases hInf : (coreKnotI .verified fe₁ checkFuel).infer 0 jv s₁ with
          | error e => rw [hInf] at hRun; exact nomatch hRun
          | ok q =>
            obtain ⟨jvt, s₂⟩ := q
            rw [hInf] at hRun; dsimp only [bind, Except.bind, StateT.bind] at hRun ⊢
            obtain ⟨hjvtFP, hs₂⟩ := hInfCl jvt s₂ hInf
            obtain ⟨hDefEq, hDefCl⟩ := hKnot.defeq 0 jvt jty s₂ hjvtFP hjtyFP hs₂
            rw [← hDefEq]
            cases hDef : (coreKnotI .verified fe₁ checkFuel).defeq 0 jvt jty s₂ with
            | error e => rw [hDef] at hRun; exact nomatch hRun
            | ok r =>
              obtain ⟨b, s₃⟩ := r
              rw [hDef] at hRun; dsimp only [bind, Except.bind] at hRun ⊢
              cases b with
              | false => exact nomatch hRun
              | true =>
                simp only [↓reduceIte, StateT.pure, pure, Except.pure] at hRun ⊢
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hRun)
                exact ⟨jv, rfl, rfl, hjvFP, hDefCl true s₃ hDef⟩

private theorem checkDivModCertsF_ext {fe₁ fe₂ : FEnv .anon}
    (hClosed : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt .verified fe₁ fe₂ checkFuel)
    (hNat : (fe₁.find? natName).isSome = true)
    (c : Key .anon) (annVal : Expr .anon) :
    ∀ (stmts : List (List (Expr .anon) × Expr .anon)) (proofs : List (Expr .anon))
      (s s' : CState .anon),
      StateClosed fe₁ s →
      checkDivModCertsF (sharedOpsC .verified fe₁) fe₁ c annVal stmts proofs s = .ok (true, s') →
      checkDivModCertsF (sharedOpsC .verified fe₂) fe₂ c annVal stmts proofs s = .ok (true, s')
  | [], [], _, _, _, hRun => hRun
  | (hyps, eqE) :: srest, proof :: prest, s, s', hs, hRun => by
    unfold checkDivModCertsF at hRun ⊢
    dsimp only [sharedOpsC, opE, opB, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure] at hRun ⊢
    cases hg : divModCertGuardF fe₁ c annVal hyps eqE proof with
    | false =>
      rw [hg] at hRun
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure] at hRun
      exact nomatch hRun
    | true =>
      have hg2 := divModCertGuardF_mono hClosed.ext hg
      simp only [hg, hg2, ↓reduceIte] at hRun ⊢
      dsimp only [StateT.bind, StateT.pure] at hRun ⊢
      have hGuardParts :
          constsResolveFP fe₁ (Expr.substConstAll c annVal proof) = true ∧
          (∀ h ∈ hyps.map (Expr.substConst0 c annVal), constsResolveFP fe₁ h = true) ∧
          constsResolveFP fe₁ (Expr.substConst0 c annVal eqE) = true := by
        unfold divModCertGuardF at hg
        simp only [Bool.and_eq_true] at hg
        refine ⟨?_, fun h hh => ?_, ?_⟩
        · rw [constsResolveFP_spec]; exact hg.1.1.2
        · rw [constsResolveFP_spec]; exact List.all_eq_true.mp hg.1.2 h hh
        · rw [constsResolveFP_spec]; exact hg.2
      have hAppFP : constsResolveFP fe₁
          (divModCertApplied (Expr.substConstAll c annVal proof)
            (hyps.map (Expr.substConst0 c annVal))) = true :=
        constsResolveFP_divModCertApplied hNat hGuardParts.1 hGuardParts.2.1
      obtain ⟨hAnnEq, hAnnCl⟩ := hKnot.annotate 4 _ s hAppFP hs
      rw [← hAnnEq]
      cases hAnn : (coreKnotI .verified fe₁ checkFuel).annotate 4 _ s with
      | error e => rw [hAnn] at hRun; exact nomatch hRun
      | ok p1 =>
        obtain ⟨appliedA, s₁⟩ := p1
        rw [hAnn] at hRun; dsimp only [bind, Except.bind, StateT.bind] at hRun ⊢
        obtain ⟨hAppAFP, hs₁⟩ := hAnnCl appliedA s₁ hAnn
        obtain ⟨hInfEq, hInfCl⟩ := hKnot.infer 4 appliedA s₁ hAppAFP hs₁
        rw [← hInfEq]
        cases hInf : (coreKnotI .verified fe₁ checkFuel).infer 4 appliedA s₁ with
        | error e => rw [hInf] at hRun; exact nomatch hRun
        | ok p2 =>
          obtain ⟨tp, s₂⟩ := p2
          rw [hInf] at hRun; dsimp only [bind, Except.bind, StateT.bind] at hRun ⊢
          obtain ⟨htpFP, hs₂⟩ := hInfCl tp s₂ hInf
          obtain ⟨hDefEq, hDefCl⟩ := hKnot.defeq 4 tp (Expr.substConst0 c annVal eqE) s₂
            htpFP hGuardParts.2.2 hs₂
          rw [← hDefEq]
          cases hDef : (coreKnotI .verified fe₁ checkFuel).defeq 4 tp (Expr.substConst0 c annVal eqE) s₂ with
          | error e => rw [hDef] at hRun; exact nomatch hRun
          | ok p3 =>
            obtain ⟨b, s₃⟩ := p3
            rw [hDef] at hRun; dsimp only [bind, Except.bind] at hRun ⊢
            have hs₃ := hDefCl b s₃ hDef
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, StateT.pure] at hRun
              exact nomatch hRun
            | true =>
              simp only [↓reduceIte] at hRun ⊢
              exact checkDivModCertsF_ext hClosed hKnot hNat c annVal srest prest s₃ s' hs₃ hRun
  | [], _ :: _, _, _, _, hRun => by simp [checkDivModCertsF, pure, StateT.pure, Except.pure] at hRun
  | _ :: _, [], _, _, _, hRun => by simp [checkDivModCertsF, pure, StateT.pure, Except.pure] at hRun

private theorem sharedOpsC_orElse_eq (fe : FEnv .anon)
    (x : CheckCM .anon Bool) (k : Option (CheckError .anon) → CheckCM .anon Unit) (s : CState .anon) :
    (sharedOpsC .verified fe).orElse x k s =
      match x s with
      | .ok (true, s') => .ok ((), s')
      | .ok (false, s') => k none s'
      | .error e => k (some e) s := by
  unfold sharedOpsC
  dsimp only
  cases x s with
  | error e => rfl
  | ok p =>
    rcases p with ⟨b, s'⟩
    cases b <;> rfl

private theorem checkDivModEvidenceF_ext {fe₁ fe₂ : FEnv .anon}
    (hClosed : ClosedExt fe₁ fe₂) (hKnot : KnotExtAt .verified fe₁ fe₂ checkFuel)
    (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    {ev : Evidences .anon} {cvA : ConstantVal .anon} {jv : Expr .anon} {hint : ReducibilityHint}
    {s s' : CState .anon}
    (hs : StateClosed fe₁ s)
    (hEvLoc : ∀ proofs, evidenceProofs ev cvA.name = some proofs →
      evidenceLocal fe₂.find? cvA.name jv proofs = true)
    (hRun : checkDivModEvidenceF (sharedOpsC .verified fe₁) ev fe₁
      (fe₁.push (.defnInfo cvA jv hint)) cvA.name s = .ok ((), s')) :
    checkDivModEvidenceF (sharedOpsC .verified fe₂) ev fe₂
      (fe₂.push (.defnInfo cvA jv hint)) cvA.name s = .ok ((), s') := by
  unfold checkDivModEvidenceF at hRun ⊢
  cases hg : divModEnvGuardF (fe₁.push (.defnInfo cvA jv hint)) cvA.name with
  | false => rw [hg] at hRun; exact nomatch hRun
  | true =>
    have hExtPush := FEnvExt.push_of_bounded hClosed.ext hb₁ hb₂ (.defnInfo cvA jv hint)
    have hg2 := divModEnvGuardF_mono hExtPush hg
    have hNat := natName_isSome_of_divModEnvGuard hb₁ hg
    simp only [hg, hg2, ↓reduceIte] at hRun ⊢
    rw [find?_push_of_bounded hb₁ (.defnInfo cvA jv hint) cvA.name] at hRun
    rw [find?_push_of_bounded hb₂ (.defnInfo cvA jv hint) cvA.name]
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte] at hRun ⊢
    cases hPrf : evidenceProofs ev cvA.name with
    | none => rw [hPrf] at hRun; exact nomatch hRun
    | some proofs =>
      rw [hPrf] at hRun; dsimp only at hRun ⊢
      cases hcg : divModCertsGuardF proofs fe₁ cvA.name jv with
      | false =>
        rw [hcg] at hRun
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRun
        exact nomatch hRun
      | true =>
        cases hel1 : evidenceLocal fe₁.find? cvA.name jv proofs with
        | false =>
          rw [hcg, hel1] at hRun
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hRun
          exact nomatch hRun
        | true =>
          have hcg2 := divModCertsGuardF_mono hClosed.ext hcg
          have hel2 := hEvLoc proofs hPrf
          simp only [hcg, hel1, hcg2, hel2, Bool.and_self, ↓reduceIte] at hRun ⊢
          rw [sharedOpsC_orElse_eq] at hRun ⊢
          cases hCert : checkDivModCertsF (sharedOpsC .verified fe₁) fe₁ cvA.name jv
              (divModCertStmts cvA.name) proofs s with
          | error e => rw [hCert] at hRun; exact nomatch hRun
          | ok p =>
            obtain ⟨b, s₁⟩ := p
            rw [hCert] at hRun
            cases b with
            | false => exact nomatch hRun
            | true =>
              have hCert2 := checkDivModCertsF_ext hClosed hKnot hNat cvA.name jv
                (divModCertStmts cvA.name) proofs s s₁ hs hCert
              rw [hCert2]
              exact hRun

private theorem checkDeclC_divMod_ext {fe₁ fe₂ : FEnv .anon}
    (hClosed : ClosedExt fe₁ fe₂) (hb₁ : IdxBounded fe₁) (hb₂ : IdxBounded fe₂)
    {ev : Evidences .anon} {cv : ConstantVal .anon} {value : Expr .anon} {hint : ReducibilityHint}
    {core : CoreConfig} {fe₁' : FEnv .anon} {s' : CState .anon}
    (hNatOp : natOpNames.contains cv.name = false)
    (hDivMod : natDivModNames.contains cv.name = true)
    (hFresh₂ : (fe₂.find? cv.name).isSome = false)
    (hTyFP : constsResolveFP fe₁ cv.type = true)
    (hValFP : constsResolveFP fe₁ value = true)
    (hRun : Cached.checkDeclC .verified ev fe₁ (.defnDecl cv value hint) { core } = .ok (fe₁', s')) :
    ∃ cvA jv,
      cvA.name = cv.name ∧
      fe₁' = fe₁.push (.defnInfo cvA jv hint) ∧
      ((∀ proofs, evidenceProofs ev cv.name = some proofs →
          evidenceLocal fe₂.find? cv.name jv proofs = true) →
        Cached.checkDeclC .verified ev fe₂ (.defnDecl cv value hint) { core } =
          .ok (fe₂.push (.defnInfo cvA jv hint), s')) := by
  have hKnot := coreKnotI_ext (mode := .verified) hClosed checkFuel
  unfold Cached.checkDeclC at hRun ⊢
  dsimp only [bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.map] at hRun ⊢
  cases hCT : cv.name.isCompilerTrust with
  | true => rw [hCT] at hRun; exact nomatch hRun
  | false =>
    simp only [hCT, Bool.false_eq_true, ↓reduceIte] at hRun ⊢
    dsimp only [StateT.bind, StateT.pure, Except.bind, Except.pure] at hRun ⊢
    cases hCV : checkConstantValC .verified fe₁ cv { core } with
    | error e => rw [hCV] at hRun; exact nomatch hRun
    | ok p =>
      obtain ⟨⟨cvA, jty⟩, s₁⟩ := p
      rw [hCV] at hRun; dsimp only [bind, Except.bind] at hRun ⊢
      obtain ⟨hCV2, hcvAEq, hjtyFP, hs₁⟩ :=
        checkConstantValC_ext hClosed hKnot hFresh₂ hTyFP (StateClosed.empty_core fe₁ core) hCV
      have hNm : cvA.name = cv.name := by rw [hcvAEq]
      simp only [hNm, hNatOp, hDivMod, Bool.false_or, ↓reduceIte, Bool.false_eq_true] at hRun ⊢
      dsimp only [StateT.bind, bind, Except.bind] at hRun ⊢
      cases hDV : checkDefnValC .verified fe₁ cvA jty value hint s₁ with
      | error e => rw [hDV] at hRun; exact nomatch hRun
      | ok q =>
        obtain ⟨fe₁2, s₂⟩ := q
        rw [hDV] at hRun; dsimp only [bind, Except.bind, StateT.bind] at hRun ⊢
        obtain ⟨jv, rfl, hDV2, _, hs₂⟩ :=
          checkDefnValC_ext hClosed hKnot hjtyFP hValFP hs₁ hDV
        cases hEv : checkDivModEvidenceF (sharedOpsC .verified fe₁) ev fe₁
            (fe₁.push (.defnInfo cvA jv hint)) cv.name s₂ with
        | error e => rw [hEv] at hRun; exact nomatch hRun
        | ok r =>
          obtain ⟨⟨⟩, s₃⟩ := r
          rw [hEv] at hRun; dsimp only [bind, Except.bind, StateT.pure, pure, Except.pure] at hRun ⊢
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hRun)
          refine ⟨cvA, jv, hNm, rfl, fun hEvLoc => ?_⟩
          rw [hCV2]; dsimp only [bind, Except.bind]
          simp only [hNm, hNatOp, hDivMod, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
          dsimp only [StateT.bind, bind, Except.bind]
          rw [hDV2]; dsimp only [bind, Except.bind, StateT.bind]
          have hEv2 := checkDivModEvidenceF_ext hClosed hKnot hb₁ hb₂ hs₂
            (by rw [hNm]; exact hEvLoc) (by rw [hNm]; exact hEv)
          rw [hNm] at hEv2
          rw [hEv2]; rfl

private theorem annotDeclStep_divMod_of_check {ev : Evidences .anon}
    {fe : FEnv .anon} {pos : Nat} {pend : Array (PendingCheck .anon)}
    {cv cvA : ConstantVal .anon} {value jv : Expr .anon} {hint : ReducibilityHint}
    {core : CoreConfig} {s s₁ : CState .anon}
    (hanc : (Declaration.defnDecl cv value hint).anchorMismatch? = none)
    (hDivMod : natDivModNames.contains cv.name = true)
    (hCore : s.core = core)
    (hCheck : Cached.checkDeclC .verified ev fe (.defnDecl cv value hint) { core } =
      .ok (fe.push (.defnInfo cvA jv hint), s₁)) :
    annotDeclStep .verified ev (pos, fe, pend) (.defnDecl cv value hint) s =
      .ok ((pos + 1, fe.push (.defnInfo cvA jv hint), pend), s₁) := by
  unfold annotDeclStep
  rw [hanc]
  dsimp only
  unfold annotStepC
  simp only [hDivMod, Bool.or_true, ↓reduceIte]
  unfold checkDeclStepC
  dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  rw [reset_eq_mk hCore, hCheck]

private def tryKnotThm (ev : Evidences .anon) (feSnap : FEnv .anon) (core : CoreConfig)
    (cv : ConstantVal .anon) (value : Expr .anon)
    (hanc : (Declaration.thmDecl cv value).anchorMismatch? = none) :
    PreAnnotEntry ev feSnap core (.thmDecl cv value) :=
  if (feSnap.find? cv.name).isSome == false then
    if hTyRes : constsResolveFC feSnap cv.type = true then
      match hRun : annotConstantValCAnon feSnap cv { core } with
      | .error _ => .fallback
      | .ok ((cvA, jty), s₁) =>
        if hCore₁ : s₁.core = core then
          .knotThm cvA value fun ev fe pos pend s hClosed hFresh hCore => by
            have hRun' : annotConstantValC .verified feSnap cv { core } = .ok ((cvA, jty), s₁) := hRun
            have hName : cvA.name = cv.name :=
              (annotConstantValC_fresh .verified feSnap cv { core } (cvA, jty) s₁ hRun').1
            have hFresh' : (fe.find? cv.name).isSome = false := by rw [← hName]; exact hFresh
            have hTyFP : constsResolveFP feSnap cv.type = true := by
              rwa [← constsResolveFC_eq_FP]
            exact ⟨s₁, hCore₁, annotDeclStep_thm_of_ext hClosed
              (coreKnotI_ext hClosed checkFuel) ev pos pend hanc hFresh' hTyFP hRun' hCore⟩
        else .fallback
    else .fallback
  else .fallback

private def tryKnotDefn (ev : Evidences .anon) (feSnap : FEnv .anon) (core : CoreConfig)
    (cv : ConstantVal .anon) (value : Expr .anon) (hint : ReducibilityHint)
    (hanc : (Declaration.defnDecl cv value hint).anchorMismatch? = none)
    (hNat : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = false) :
    PreAnnotEntry ev feSnap core (.defnDecl cv value hint) :=
  if (feSnap.find? cv.name).isSome == false then
    if hTyRes : constsResolveFC feSnap cv.type = true then
      if hValRes : constsResolveFC feSnap value = true then
        match hRun : annotValueCAnon feSnap cv value { core } with
        | .error _ => .fallback
        | .ok ((cvA, jty, jv), s₁) =>
          if hCore₁ : s₁.core = core then
            .knotDefn cvA jv hint fun ev fe pos pend s hClosed hFresh hCore => by
              have hRun' : annotValueC .verified feSnap cv value { core } = .ok ((cvA, jty, jv), s₁) := hRun
              have hName : cvA.name = cv.name := annotValueC_name_eq hRun'
              have hFresh' : (fe.find? cv.name).isSome = false := by rw [← hName]; exact hFresh
              have hTyFP : constsResolveFP feSnap cv.type = true := by
                rwa [← constsResolveFC_eq_FP]
              have hValFP : constsResolveFP feSnap value = true := by
                rwa [← constsResolveFC_eq_FP]
              exact ⟨s₁, hCore₁, annotDeclStep_defn_of_ext hClosed
                (coreKnotI_ext hClosed checkFuel) ev pos pend hanc hNat hFresh' hTyFP hValFP hRun' hCore⟩
          else .fallback
      else .fallback
    else .fallback
  else .fallback

private def tryKnotOpaq (ev : Evidences .anon) (feSnap : FEnv .anon) (core : CoreConfig)
    (cv : ConstantVal .anon) (value : Expr .anon)
    (hanc : (Declaration.opaqueDecl cv value).anchorMismatch? = none)
    (hCt : cv.name.isCompilerTrustOpaque = false) :
    PreAnnotEntry ev feSnap core (.opaqueDecl cv value) :=
  if (feSnap.find? cv.name).isSome == false then
    if hTyRes : constsResolveFC feSnap cv.type = true then
      if hValRes : constsResolveFC feSnap value = true then
        match hRun : annotValueCAnon feSnap cv value { core } with
        | .error _ => .fallback
        | .ok ((cvA, jty, jv), s₁) =>
          if hCore₁ : s₁.core = core then
            .knotOpaq cvA jv fun ev fe pos pend s hClosed hFresh hCore => by
              have hRun' : annotValueC .verified feSnap cv value { core } = .ok ((cvA, jty, jv), s₁) := hRun
              have hName : cvA.name = cv.name := annotValueC_name_eq hRun'
              have hFresh' : (fe.find? cv.name).isSome = false := by rw [← hName]; exact hFresh
              have hTyFP : constsResolveFP feSnap cv.type = true := by
                rwa [← constsResolveFC_eq_FP]
              have hValFP : constsResolveFP feSnap value = true := by
                rwa [← constsResolveFC_eq_FP]
              exact ⟨s₁, hCore₁, annotDeclStep_opaque_of_ext hClosed
                (coreKnotI_ext hClosed checkFuel) ev pos pend hanc hCt hFresh' hTyFP hValFP hRun' hCore⟩
          else .fallback
      else .fallback
    else .fallback
  else .fallback

private def tryBlockInd (ev : Evidences .anon) (feSnap : FEnv .anon) (core : CoreConfig)
    (block : List (ConstantInfo .anon)) (nP : Nat)
    (hanc : (Declaration.indDecl block nP).anchorMismatch? = none) :
    PreAnnotEntry ev feSnap core (.indDecl block nP) :=
  if hBasis : basisPinHit block = none then
    if hParams : indParamsOk nP block = true then
      match hParts : blockParts? nP block with
      | none => .fallback
      | some p₀ =>
        if hShape : indShapeOk feSnap.find? block = true then
          if hInputs : blockInputsClosed feSnap p₀ = true then
            if hStrLit : blockStrLitSafe feSnap p₀ = true then
              match hov : feSnap.overlay with
              | none =>
                let feOv := feSnap.withEmptyOverlay 32
                match hRun : checkBlockSAnon feOv block p₀ { core } with
                | .error _ => .fallback
                | .ok (feOv', s₁) =>
                  if hCore₁ : s₁.core = core then
                    let addedRev := newConstsC feOv feOv'
                    let added := addedRev.reverse
                    let ctorNames := indCtorNames block
                    .blockInd added ctorNames fun ev fe pos pend s hClosed hb₁ hb₂ hName₁ hNoOrphan₂ hFresh₂ hCtorFresh₂ hCore => by
                      have hRunOv : checkBlockS .verified (feSnap.withEmptyOverlay 32) block p₀ { core } =
                          .ok (feOv', s₁) := hRun
                      obtain ⟨fe₁', hRunFlat, _, hNewEq⟩ :=
                        (checkBlockS_of_withOverlay hov block p₀ { core } 32).2 feOv' s₁ hRunOv
                      have hAddedEq : added = (newConstsC feSnap fe₁').reverse := by
                        show addedRev.reverse = _
                        rw [hNewEq]
                      have hFreshRev : ∀ c ∈ newConstsC feSnap fe₁', fe.find? c.name = none := by
                        intro c hc
                        apply hFresh₂ c
                        rw [hAddedEq]
                        exact List.mem_reverse.mpr hc
                      have hStep := annotDeclStep_ind_of_ext (ev := ev) (pos := pos) (pend := pend) (s := s)
                        hClosed hb₁ hb₂ hName₁ hNoOrphan₂ hanc hShape hBasis hParams hParts
                        hInputs hStrLit hFreshRev hCtorFresh₂ (by rw [reset_eq_mk hCore]; exact hRunFlat)
                      rw [← hAddedEq] at hStep
                      exact ⟨s₁, hCore₁, hStep⟩
                  else .fallback
              | some _ =>
                match hRun : checkBlockSAnon feSnap block p₀ { core } with
                | .error _ => .fallback
                | .ok (fe₁', s₁) =>
                  if hCore₁ : s₁.core = core then
                    let addedRev := newConstsC feSnap fe₁'
                    let added := addedRev.reverse
                    let ctorNames := indCtorNames block
                    .blockInd added ctorNames fun ev fe pos pend s hClosed hb₁ hb₂ hName₁ hNoOrphan₂ hFresh₂ hCtorFresh₂ hCore => by
                      have hRun' : checkBlockS .verified feSnap block p₀ { core } = .ok (fe₁', s₁) := hRun
                      have hFreshRev : ∀ c ∈ newConstsC feSnap fe₁', fe.find? c.name = none := by
                        intro c hc
                        exact hFresh₂ c (List.mem_reverse.mpr hc)
                      have hStep := annotDeclStep_ind_of_ext (ev := ev) (pos := pos) (pend := pend) (s := s)
                        hClosed hb₁ hb₂ hName₁ hNoOrphan₂ hanc hShape hBasis hParams hParts
                        hInputs hStrLit hFreshRev hCtorFresh₂ (by rw [reset_eq_mk hCore]; exact hRun')
                      exact ⟨s₁, hCore₁, hStep⟩
                  else .fallback
            else .fallback
          else .fallback
        else .fallback
    else .fallback
  else .fallback

private def tryKnotDivMod (ev : Evidences .anon) (feSnap : FEnv .anon) (core : CoreConfig)
    (cv : ConstantVal .anon) (value : Expr .anon) (hint : ReducibilityHint)
    (hanc : (Declaration.defnDecl cv value hint).anchorMismatch? = none)
    (hNatOp : natOpNames.contains cv.name = false)
    (hDivMod : natDivModNames.contains cv.name = true) :
    PreAnnotEntry ev feSnap core (.defnDecl cv value hint) :=
  if hSnapFresh : (feSnap.find? cv.name).isSome = false then
    if hTyRes : constsResolveFC feSnap cv.type = true then
      if hValRes : constsResolveFC feSnap value = true then
        match hPrf : evidenceProofs ev cv.name with
        | none => .fallback
        | some proofs =>
          match hov : feSnap.overlay with
          | none =>
            let feRun := feSnap.withEmptyOverlay 8
            match hRun : checkDeclCAnon ev feRun (.defnDecl cv value hint) { core } with
            | .error _ => .fallback
            | .ok (feRun', s₁) =>
              match hHead : feRun'.env.consts with
              | .defnInfo cvA jv _ :: _ =>
                if hCore₁ : s₁.core = core then
                  .knotDivMod cvA jv hint proofs fun fe pos pend s hClosed hb₁ hb₂ hFresh hEvLoc hCore => by
                    have hFindEq : feRun.find? = feSnap.find? := FEnv.find?_withEmptyOverlay hov 8
                    have hClosedRun : ClosedExt feRun fe := ClosedExt.of_find?_eq_left hFindEq hClosed
                    have hbRun : IdxBounded feRun := fun k c ci hk =>
                      hb₁ k c ci (by rw [FEnv.mergedIdxGet?_withEmptyOverlay hov 8 k] at hk; exact hk)
                    have hTyFP : constsResolveFP feRun cv.type = true := by
                      rw [constsResolveFP_spec, constsResolveF_congr hFindEq, ← constsResolveFP_spec,
                        ← constsResolveFC_eq_FP]
                      exact hTyRes
                    have hValFP : constsResolveFP feRun value = true := by
                      rw [constsResolveFP_spec, constsResolveF_congr hFindEq, ← constsResolveFP_spec,
                        ← constsResolveFC_eq_FP]
                      exact hValRes
                    have hRun' : Cached.checkDeclC .verified ev feRun (.defnDecl cv value hint) { core } =
                        .ok (feRun', s₁) := hRun
                    have hFreshRun : (fe.find? cv.name).isSome = false := by
                      obtain ⟨cvA₀, jv₀, hNm₀, hFeEq₀, _⟩ :=
                        checkDeclC_divMod_ext (ClosedExt.refl hClosedRun.closed₁) hbRun hbRun
                          hNatOp hDivMod (by rw [hFindEq]; exact hSnapFresh) hTyFP hValFP hRun'
                      rw [hFeEq₀] at hHead
                      simp only [FEnv.push] at hHead
                      obtain ⟨hCiEq, _⟩ := List.cons.inj hHead
                      obtain ⟨rfl, rfl, _⟩ := ConstantInfo.defnInfo.inj hCiEq
                      rw [← hNm₀]; exact hFresh
                    obtain ⟨cvA₀, jv₀, hNm₀, hFeEq₀, hExtCheck⟩ :=
                      checkDeclC_divMod_ext hClosedRun hbRun hb₂ hNatOp hDivMod hFreshRun hTyFP hValFP hRun'
                    rw [hFeEq₀] at hHead
                    simp only [FEnv.push] at hHead
                    obtain ⟨hCiEq, _⟩ := List.cons.inj hHead
                    obtain ⟨rfl, rfl, _⟩ := ConstantInfo.defnInfo.inj hCiEq
                    have hCheck := hExtCheck fun p hp => by
                      rw [hPrf] at hp
                      obtain rfl := Option.some.inj hp
                      rw [← hNm₀]; exact hEvLoc
                    exact ⟨s₁, hCore₁, annotDeclStep_divMod_of_check hanc hDivMod hCore hCheck⟩
                else .fallback
              | _ => .fallback
          | some _ =>
            match hRun : checkDeclCAnon ev feSnap (.defnDecl cv value hint) { core } with
            | .error _ => .fallback
            | .ok (feSnap', s₁) =>
              match hHead : feSnap'.env.consts with
              | .defnInfo cvA jv _ :: _ =>
                if hCore₁ : s₁.core = core then
                  .knotDivMod cvA jv hint proofs fun fe pos pend s hClosed hb₁ hb₂ hFresh hEvLoc hCore => by
                    have hTyFP : constsResolveFP feSnap cv.type = true := by
                      rwa [← constsResolveFC_eq_FP]
                    have hValFP : constsResolveFP feSnap value = true := by
                      rwa [← constsResolveFC_eq_FP]
                    have hRun' : Cached.checkDeclC .verified ev feSnap (.defnDecl cv value hint) { core } =
                        .ok (feSnap', s₁) := hRun
                    have hFreshRun : (fe.find? cv.name).isSome = false := by
                      obtain ⟨cvA₀, jv₀, hNm₀, hFeEq₀, _⟩ :=
                        checkDeclC_divMod_ext (ClosedExt.refl hClosed.closed₁) hb₁ hb₁
                          hNatOp hDivMod hSnapFresh hTyFP hValFP hRun'
                      rw [hFeEq₀] at hHead
                      simp only [FEnv.push] at hHead
                      obtain ⟨hCiEq, _⟩ := List.cons.inj hHead
                      obtain ⟨rfl, rfl, _⟩ := ConstantInfo.defnInfo.inj hCiEq
                      rw [← hNm₀]; exact hFresh
                    obtain ⟨cvA₀, jv₀, hNm₀, hFeEq₀, hExtCheck⟩ :=
                      checkDeclC_divMod_ext hClosed hb₁ hb₂ hNatOp hDivMod hFreshRun hTyFP hValFP hRun'
                    rw [hFeEq₀] at hHead
                    simp only [FEnv.push] at hHead
                    obtain ⟨hCiEq, _⟩ := List.cons.inj hHead
                    obtain ⟨rfl, rfl, _⟩ := ConstantInfo.defnInfo.inj hCiEq
                    have hCheck := hExtCheck fun p hp => by
                      rw [hPrf] at hp
                      obtain rfl := Option.some.inj hp
                      rw [← hNm₀]; exact hEvLoc
                    exact ⟨s₁, hCore₁, annotDeclStep_divMod_of_check hanc hDivMod hCore hCheck⟩
                else .fallback
              | _ => .fallback
      else .fallback
    else .fallback
  else .fallback

private def preAnnotOne (ev : Evidences .anon) (feSnap : FEnv .anon) (wh : WinHints) (core : CoreConfig)
    (natOk strOk : Bool)
    (hNat : natOk = natLitSupportedF feSnap) (hStr : strOk = strLitSupportedF feSnap)
    (pd : Declaration .anon) :
    PreAnnotEntry ev feSnap core pd :=
  match hanc : pd.anchorMismatch? with
  | some _ => .fallback
  | none =>
    match hpd : pd with
    | .thmDecl cv value =>
      if hResB : reservedBasisNames.contains cv.name = false then
        if hProj : cv.name.isProjFnShape = false then
          if hNodup : LevelParam.nodup cv.levelParams = true then
            if hBvar : Expr.looseBVarsBounded 0 cv.type = true then
              if hFvar : Expr.hasFvar cv.type = false then
                if hLp : Expr.allLevelParamsDefinedC cv.levelParams cv.type = true then
                  match hAnn : annotPure feSnap wh cv.levelParams natOk strOk checkFuel 0 cv.type {} none [] with
                  | none => tryKnotThm ev feSnap core cv value hanc
                  | some (jty, mp₁, miss₁, chks₁) =>
                    let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                    .thm cvA value chks₁ fun ev fe pos pend s hExt hFresh hChks hCore => by
                      have hLpP : cv.type.allLevelParamsDefined cv.levelParams = true := by
                        rwa [← Expr.allLevelParamsDefinedC_spec]
                      obtain ⟨_, _, hLpJ, hResJ⟩ := annotPure_inv hNat hStr checkFuel 0 cv.type
                        {} none [] jty mp₁ miss₁ chks₁ hAnn (MissInv.none_nil [])
                        (AnnotMapInv.empty feSnap cv.levelParams [])
                        (fun fe₂ _ _ => fvarsRes_of_hasFvar_false fe₂ cv.type hFvar) hLpP
                      refine ⟨{ core := core, annotC := mp₁ }, rfl, ?_⟩
                      rw [annotDeclStep_state_irrel, reset_eq_mk hCore]
                      unfold annotDeclStep
                      rw [hanc]
                      dsimp only
                      unfold annotStepC
                      dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                        CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                      rw [annotConstantValC_of_pure (cv := cv) hExt hNat hStr hFresh hResB hProj hNodup
                        hBvar hFvar rfl hAnn hChks hLp hLpJ (hResJ fe hExt hChks)]
                else .fallback
              else .fallback
            else .fallback
          else .fallback
        else .fallback
      else .fallback
    | .defnDecl cv value hint =>
      if hNatOp : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = false then
        if hResB : reservedBasisNames.contains cv.name = false then
          if hProj : cv.name.isProjFnShape = false then
            if hNodup : LevelParam.nodup cv.levelParams = true then
              if hBvar : Expr.looseBVarsBounded 0 cv.type = true then
                if hFvar : Expr.hasFvar cv.type = false then
                  if hLp : Expr.allLevelParamsDefinedC cv.levelParams cv.type = true then
                    match hAnn : annotPure feSnap wh cv.levelParams natOk strOk checkFuel 0 cv.type {} none [] with
                    | none => tryKnotDefn ev feSnap core cv value hint hanc hNatOp
                    | some (jty, mp₁, miss₁, chks₁) =>
                      let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                      if hVBvar : Expr.looseBVarsBounded 0 value = true then
                        if hVFvar : value.hasFvar = false then
                          if hVLp : Expr.allLevelParamsDefinedC cvA.levelParams value = true then
                            match hVAnn : annotPure feSnap wh cvA.levelParams natOk strOk checkFuel 0 value mp₁ miss₁ chks₁ with
                            | none => tryKnotDefn ev feSnap core cv value hint hanc hNatOp
                            | some (jv, mp₂, miss₂, chks₂) =>
                              .defn cvA jv hint chks₂ fun ev fe pos pend s hExt hFresh hChks hCore => by
                                have hLpP : cv.type.allLevelParamsDefined cv.levelParams = true := by
                                  rwa [← Expr.allLevelParamsDefinedC_spec]
                                have hVLpP : value.allLevelParamsDefined cvA.levelParams = true := by
                                  rwa [← Expr.allLevelParamsDefinedC_spec]
                                obtain ⟨hMiss₁, hMp₁, hLpJ, hResJ⟩ := annotPure_inv hNat hStr checkFuel 0 cv.type
                                  {} none [] jty mp₁ miss₁ chks₁ hAnn (MissInv.none_nil [])
                                  (AnnotMapInv.empty feSnap cv.levelParams [])
                                  (fun fe₂ _ _ => fvarsRes_of_hasFvar_false fe₂ cv.type hFvar) hLpP
                                obtain ⟨_, _, hLpJV, hResJV⟩ := annotPure_inv hNat hStr checkFuel 0 value
                                  mp₁ miss₁ chks₁ jv mp₂ miss₂ chks₂ hVAnn hMiss₁ hMp₁
                                  (fun fe₂ _ _ => fvarsRes_of_hasFvar_false fe₂ value hVFvar) hVLpP
                                have hChks1 : checksHold fe chks₁ = true :=
                                  annotPure_chks checkFuel 0 value mp₁ miss₁ chks₁ jv mp₂ miss₂ chks₂ hVAnn fe hChks
                                refine ⟨{ core := core, annotC := {} }, rfl, ?_⟩
                                rw [annotDeclStep_state_irrel, reset_eq_mk hCore]
                                unfold annotDeclStep
                                rw [hanc]
                                dsimp only
                                unfold annotStepC
                                simp only [hNatOp, Bool.false_eq_true, ↓reduceIte]
                                unfold annotValueC
                                dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                                  CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                                rw [annotConstantValC_of_pure (cv := cv) hExt hNat hStr hFresh hResB hProj hNodup
                                  hBvar hFvar rfl hAnn hChks1 hLp hLpJ (hResJ fe hExt hChks1)]
                                dsimp only [Except.bind]
                                rw [annotValC_of_pure hExt hNat hStr hVBvar hVFvar rfl hVAnn hChks hVLp hLpJV
                                  (hResJV fe hExt hChks)]
                          else .fallback
                        else .fallback
                      else .fallback
                  else .fallback
                else .fallback
              else .fallback
            else .fallback
          else .fallback
        else .fallback
      else if hNotNat : natOpNames.contains cv.name = false then
        have hDivMod : natDivModNames.contains cv.name = true := by
          cases hd : natDivModNames.contains cv.name
          · exfalso; exact hNatOp (by rw [hNotNat, hd]; rfl)
          · rfl
        tryKnotDivMod ev feSnap core cv value hint hanc hNotNat hDivMod
      else .fallback
    | .opaqueDecl cv value =>
      if hCt : cv.name.isCompilerTrustOpaque = false then
        if hResB : reservedBasisNames.contains cv.name = false then
          if hProj : cv.name.isProjFnShape = false then
            if hNodup : LevelParam.nodup cv.levelParams = true then
              if hBvar : Expr.looseBVarsBounded 0 cv.type = true then
                if hFvar : Expr.hasFvar cv.type = false then
                  if hLp : Expr.allLevelParamsDefinedC cv.levelParams cv.type = true then
                    match hAnn : annotPure feSnap wh cv.levelParams natOk strOk checkFuel 0 cv.type {} none [] with
                    | none => tryKnotOpaq ev feSnap core cv value hanc hCt
                    | some (jty, mp₁, miss₁, chks₁) =>
                      let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                      if hVBvar : Expr.looseBVarsBounded 0 value = true then
                        if hVFvar : value.hasFvar = false then
                          if hVLp : Expr.allLevelParamsDefinedC cvA.levelParams value = true then
                            match hVAnn : annotPure feSnap wh cvA.levelParams natOk strOk checkFuel 0 value mp₁ miss₁ chks₁ with
                            | none => tryKnotOpaq ev feSnap core cv value hanc hCt
                            | some (jv, mp₂, miss₂, chks₂) =>
                              .opaq cvA jv chks₂ fun ev fe pos pend s hExt hFresh hChks hCore => by
                                have hLpP : cv.type.allLevelParamsDefined cv.levelParams = true := by
                                  rwa [← Expr.allLevelParamsDefinedC_spec]
                                have hVLpP : value.allLevelParamsDefined cvA.levelParams = true := by
                                  rwa [← Expr.allLevelParamsDefinedC_spec]
                                obtain ⟨hMiss₁, hMp₁, hLpJ, hResJ⟩ := annotPure_inv hNat hStr checkFuel 0 cv.type
                                  {} none [] jty mp₁ miss₁ chks₁ hAnn (MissInv.none_nil [])
                                  (AnnotMapInv.empty feSnap cv.levelParams [])
                                  (fun fe₂ _ _ => fvarsRes_of_hasFvar_false fe₂ cv.type hFvar) hLpP
                                obtain ⟨_, _, hLpJV, hResJV⟩ := annotPure_inv hNat hStr checkFuel 0 value
                                  mp₁ miss₁ chks₁ jv mp₂ miss₂ chks₂ hVAnn hMiss₁ hMp₁
                                  (fun fe₂ _ _ => fvarsRes_of_hasFvar_false fe₂ value hVFvar) hVLpP
                                have hChks1 : checksHold fe chks₁ = true :=
                                  annotPure_chks checkFuel 0 value mp₁ miss₁ chks₁ jv mp₂ miss₂ chks₂ hVAnn fe hChks
                                refine ⟨{ core := core, annotC := {} }, rfl, ?_⟩
                                rw [annotDeclStep_state_irrel, reset_eq_mk hCore]
                                unfold annotDeclStep
                                rw [hanc]
                                dsimp only
                                unfold annotStepC
                                simp only [hCt, Bool.false_eq_true, ↓reduceIte]
                                unfold annotValueC
                                dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                                  CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                                rw [annotConstantValC_of_pure (cv := cv) hExt hNat hStr hFresh hResB hProj hNodup
                                  hBvar hFvar rfl hAnn hChks1 hLp hLpJ (hResJ fe hExt hChks1)]
                                dsimp only [Except.bind]
                                rw [annotValC_of_pure hExt hNat hStr hVBvar hVFvar rfl hVAnn hChks hVLp hLpJV
                                  (hResJV fe hExt hChks)]
                          else .fallback
                        else .fallback
                      else .fallback
                  else .fallback
                else .fallback
              else .fallback
            else .fallback
          else .fallback
        else .fallback
      else .fallback
    | .indDecl block nP => tryBlockInd ev feSnap core block nP hanc
    | _ => .fallback

/-! ## Wave-Parallel Phase A Driver (`installParIO`) -/

/-- Monomorphic fallback Phase-A step for `.anon`. -/
@[noinline] def annotDeclStepAnon (ev : Evidences .anon)
    (p : Nat × FEnv .anon × Array (PendingCheck .anon))
    (pd : Declaration .anon) (s : CState .anon) :
    Except (CheckError .anon × Nat)
      ((Nat × FEnv .anon × Array (PendingCheck .anon)) × CState .anon) :=
  annotDeclStep .verified (md := .anon) ev p pd s

private structure WaveSlot where
  act : IO Unit
  done : IO.Promise Unit

private def workerLoop (slotRef : IO.Ref (IO.Promise (Option WaveSlot))) : Nat → IO Unit
  | 0 => pure ()
  | fuel + 1 => do
    let p ← slotRef.get
    match p.result!.get with
    | none => pure ()
    | some slot =>
      let next ← IO.Promise.new
      slotRef.set next
      slot.act
      slot.done.resolve ()
      workerLoop slotRef fuel

private structure WorkerPool where
  slots : Array (IO.Ref (IO.Promise (Option WaveSlot)))
  tasks : Array (Task (Except IO.Error Unit))

private def WorkerPool.start (n maxWaves : Nat) : IO WorkerPool := do
  let fuel := maxWaves + 2
  let mut slots := Array.emptyWithCapacity n
  let mut tasks := Array.emptyWithCapacity n
  for _ in [0:n] do
    let p ← IO.Promise.new
    let r ← IO.mkRef p
    let t ← IO.asTask (prio := .dedicated) (workerLoop r fuel)
    slots := slots.push r
    tasks := tasks.push t
  return { slots, tasks }

private def WorkerPool.dispatchN (pool : WorkerPool) (activeW : Nat) (mkAct : Nat → IO Unit) : IO Unit := do
  let n := Nat.min activeW pool.slots.size
  let mut dones : Array (IO.Promise Unit) := Array.emptyWithCapacity n
  for h : w in [0:n] do
    have hw : w < pool.slots.size := Nat.lt_of_lt_of_le h.2.1 (Nat.min_le_right _ _)
    let p ← pool.slots[w].get
    let done ← IO.Promise.new
    p.resolve (some ⟨mkAct w, done⟩)
    dones := dones.push done
  for d in dones do
    let _ ← IO.wait d.result!

private def WorkerPool.shutdown (pool : WorkerPool) : IO Unit := do
  for r in pool.slots do
    let p ← r.get
    p.resolve none
  for t in pool.tasks do
    let _ ← IO.ofExcept (← IO.wait t)

private def drainIdxBucket (ev : Evidences .anon) (feView : FEnv .anon) (wh : WinHints) (core : CoreConfig)
    (natOk strOk : Bool)
    (hNat : natOk = natLitSupportedF feView) (hStr : strOk = strLitSupportedF feView)
    (ds : Array (Declaration .anon)) (idxs : Array Nat) (chunk : Nat)
    (nextRef : IO.Ref Nat) (persist : Bool) :
    Nat → Array (Σ i : Fin ds.size, PreAnnotEntry ev feView core ds[i]) →
    IO (Array (Σ i : Fin ds.size, PreAnnotEntry ev feView core ds[i]))
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let (lo, hi) ← nextRef.modifyGet fun cur =>
      if cur ≥ idxs.size then ((idxs.size, idxs.size), idxs.size)
      else
        let hi := Nat.min idxs.size (cur + chunk)
        ((cur, hi), hi)
    if lo < hi then
      let mut acc := acc
      for j in [lo:hi] do
        if hj : j < idxs.size then
          let k := idxs[j]
          if hds : k < ds.size then
            let entry : PreAnnotEntry ev feView core ds[k] :=
              preAnnotOne ev feView wh core natOk strOk hNat hStr ds[k]
            match entry with
            | .fallback => pure ()
            | e =>
              -- Every `cvA`/`jv`/`chks`/`added` inside `e` only references
              -- thread-private freshly allocated nodes plus already-persistent
              -- `ds`/`feView` subterms, so marking `e` persistent here in
              -- parallel is data-race free and eliminates both `lean_mark_mt`
              -- on handoff and post-Phase-A serial `markPersistent`.
              if persist then
                markPersistentAny e
              acc := acc.push ⟨⟨k, hds⟩, e⟩
      drainIdxBucket ev feView wh core natOk strOk hNat hStr ds idxs chunk nextRef persist fuel acc
    else
      pure acc

private structure PhaseAState (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (i : Nat) where
  pos : Nat
  fe : FEnv .anon
  pend : Array (PendingCheck .anon)
  hRun : ∃ s, s.core = core ∧
    InstallRun .verified ev (ds.toList.take i)
      (0, mkFEnv Env.empty, #[]) { core } (pos, fe, pend) s
  hChain : PushChain Env.empty fe

private structure WaveStats where
  markPFeNs : Nat := 0
  ovMarkNs : Nat := 0
  whNs : Nat := 0
  parNs : Nat := 0
  commitNs : Nat := 0
  flattens : Nat := 0
  thmHits : Nat := 0
  defnHits : Nat := 0
  opaqHits : Nat := 0
  knotThmHits : Nat := 0
  knotDefnHits : Nat := 0
  knotOpaqHits : Nat := 0
  divModHits : Nat := 0
  indHits : Nat := 0
  fbThmN : Nat := 0
  fbThmNs : Nat := 0
  fbDefnN : Nat := 0
  fbDefnNs : Nat := 0
  fbOtherN : Nat := 0
  fbOtherNs : Nat := 0
  indN : Nat := 0
  indNs : Nat := 0
  windows : Nat := 0
  inlineWaves : Nat := 0
  inlineDecls : Nat := 0
  inlineNs : Nat := 0
  fbHasLet : Nat := 0
  fbHasProj : Nat := 0
  fbHasBoth : Nat := 0
  fbPwSameWin : Nat := 0
  fbPwOther : Nat := 0
  fbChkN : Nat := 0
  fbLetNs : Nat := 0
  fbProjNs : Nat := 0
  fbBothNs : Nat := 0
  fbSwNs : Nat := 0
  fbPwOthNs : Nat := 0
  fbChkNs : Nat := 0

private def exprHasLetProj : Expr .anon → Bool × Bool
  | .app f a =>
    let (l1, p1) := exprHasLetProj f
    let (l2, p2) := exprHasLetProj a
    (l1 || l2, p1 || p2)
  | .lam t b _ | .forallE t b _ =>
    let (l1, p1) := exprHasLetProj t
    let (l2, p2) := exprHasLetProj b
    (l1 || l2, p1 || p2)
  | .letE t v b _ =>
    let (_, p1) := exprHasLetProj t
    let (_, p2) := exprHasLetProj v
    let (_, p3) := exprHasLetProj b
    (true, p1 || p2 || p3)
  | .proj _ _ s =>
    let (l1, _) := exprHasLetProj s
    (l1, true)
  | .fvar _ t => exprHasLetProj t
  | _ => (false, false)

private def recordFbReason (feSnap : FEnv .anon) (st : WaveStats) (dt : Nat) (pd : Declaration .anon) : WaveStats :=
  let (hasL, hasP) :=
    match pd with
    | .thmDecl cv _ => exprHasLetProj cv.type
    | .defnDecl cv v _ | .opaqueDecl cv v =>
      let (l1, p1) := exprHasLetProj cv.type
      let (l2, p2) := exprHasLetProj v
      (l1 || l2, p1 || p2)
    | _ => (false, false)
  match hasL, hasP with
  | true, true => { st with fbHasBoth := st.fbHasBoth + 1, fbBothNs := st.fbBothNs + dt }
  | true, false => { st with fbHasLet := st.fbHasLet + 1, fbLetNs := st.fbLetNs + dt }
  | false, true => { st with fbHasProj := st.fbHasProj + 1, fbProjNs := st.fbProjNs + dt }
  | false, false =>
    let allInSnap :=
      match pd with
      | .thmDecl cv _ => constsResolveFC feSnap cv.type
      | .defnDecl cv v _ | .opaqueDecl cv v =>
        constsResolveFC feSnap cv.type && constsResolveFC feSnap v
      | _ => true
    if !allInSnap then { st with fbPwSameWin := st.fbPwSameWin + 1, fbSwNs := st.fbSwNs + dt }
    else { st with fbPwOther := st.fbPwOther + 1, fbPwOthNs := st.fbPwOthNs + dt }

private def WinSeg (ev : Evidences .anon) (core : CoreConfig)
    (posSnap : Nat) (feSnap : FEnv .anon) (pendSnap : Array (PendingCheck .anon))
    (pos : Nat) (fe : FEnv .anon) (pend : Array (PendingCheck .anon)) : Prop :=
  ∃ dsSeg s₀ s₁, s₁.core = core ∧
    InstallRun .verified ev dsSeg (posSnap, feSnap, pendSnap) s₀ (pos, fe, pend) s₁

private theorem WinSeg.refl {ev : Evidences .anon} {core : CoreConfig}
    (pos : Nat) (fe : FEnv .anon) (pend : Array (PendingCheck .anon)) :
    WinSeg ev core pos fe pend pos fe pend :=
  ⟨[], { core }, { core }, rfl, .nil _ _⟩

private theorem WinSeg.snoc {ev : Evidences .anon} {core : CoreConfig}
    {posSnap pos pos' : Nat} {feSnap fe fe' : FEnv .anon}
    {pendSnap pend pend' : Array (PendingCheck .anon)} {pd : Declaration .anon}
    (hSeg : WinSeg ev core posSnap feSnap pendSnap pos fe pend)
    (hStep : ∃ s₁, s₁.core = core ∧
      annotDeclStep .verified ev (pos, fe, pend) pd { core } = .ok ((pos', fe', pend'), s₁)) :
    WinSeg ev core posSnap feSnap pendSnap pos' fe' pend' := by
  rcases hSeg with ⟨dsSeg, s₀, s₁, hs₁, hR⟩
  rcases hStep with ⟨s₂, hs₂, hst⟩
  have hst' : annotDeclStep .verified ev (pos, fe, pend) pd s₁ = .ok ((pos', fe', pend'), s₂) := by
    rw [annotDeclStep_state_irrel, reset_eq_mk hs₁]; exact hst
  exact ⟨dsSeg ++ [pd], s₀, s₂, hs₂, InstallRun.snoc .verified hR hst'⟩

private theorem installRun_snoc_core {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} {k pos pos' : Nat} {fe fe' : FEnv .anon}
    {pend pend' : Array (PendingCheck .anon)} (hds : k < ds.size)
    (hRun : ∃ s, s.core = core ∧
      InstallRun .verified ev (ds.toList.take k)
        (0, mkFEnv Env.empty, #[]) { core } (pos, fe, pend) s)
    (hStep : ∃ s₁, s₁.core = core ∧
      annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
        .ok ((pos', fe', pend'), s₁)) :
    ∃ s₁, s₁.core = core ∧
      InstallRun .verified ev (ds.toList.take (k + 1))
        (0, mkFEnv Env.empty, #[]) { core } (pos', fe', pend') s₁ := by
  have htake : ds.toList.take (k + 1) = ds.toList.take k ++ [ds[k]] := by
    have hk' : k < ds.toList.length := by simpa using hds
    simpa using List.take_succ_eq_append_getElem hk'
  rcases hRun with ⟨s₀, hs₀, hR⟩
  rcases hStep with ⟨s₁, hs₁, hst⟩
  have hst₀ : annotDeclStep .verified ev (pos, fe, pend) ds[k] s₀ =
      .ok ((pos', fe', pend'), s₁) := by
    rw [annotDeclStep_state_irrel, reset_eq_mk hs₀]; exact hst
  exact ⟨s₁, hs₁, htake ▸ InstallRun.snoc .verified hR hst₀⟩

private theorem litGuards_of_ok {feSnap fe : FEnv .anon} {natLitSnap strLitSnap : Bool}
    (hExtSnap : FEnvExt feSnap fe)
    (hNatSnap : natLitSnap = natLitSupportedF feSnap)
    (hStrSnap : strLitSnap = strLitSupportedF feSnap)
    (hOk : ((natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
            (strLitSnap || (strLitSupportedF fe == strLitSnap))) = true) :
    natLitSupportedF fe = natLitSupportedF feSnap ∧
    strLitSupportedF fe = strLitSupportedF feSnap := by
  obtain ⟨hN, hS⟩ := Bool.and_eq_true _ _ |>.mp hOk
  refine ⟨?_, ?_⟩
  · rcases Bool.or_eq_true _ _ |>.mp hN with hT | hEq
    · exact Ix.Kernel.Cached.natLitSupportedF_eq_of_true hExtSnap (hNatSnap ▸ hT)
    · rw [← hNatSnap]; exact beq_iff_eq.mp hEq
  · rcases Bool.or_eq_true _ _ |>.mp hS with hT | hEq
    · exact Ix.Kernel.Cached.strLitSupportedF_eq_of_true hExtSnap (hStrSnap ▸ hT)
    · rw [← hStrSnap]; exact beq_iff_eq.mp hEq

private theorem closedExt_of_seg {ev : Evidences .anon} {core : CoreConfig}
    {posSnap pos : Nat} {feSnap feView fe : FEnv .anon}
    {pendSnap pend : Array (PendingCheck .anon)}
    (hSnap : PushChain Env.empty feSnap)
    (hView : feView.find? = feSnap.find?)
    (hInvSnap : EnvClosedInv feSnap)
    (hSeg : WinSeg ev core posSnap feSnap pendSnap pos fe pend)
    (hNat : natLitSupportedF fe = natLitSupportedF feSnap)
    (hStr : strLitSupportedF fe = strLitSupportedF feSnap) :
    ClosedExt feView fe := by
  rcases hSeg with ⟨dsSeg, s₀, s₁, _, hRSeg⟩
  exact ClosedExt.of_find?_eq_left hView
    (ClosedExt.of_installRun_litGuards hSnap hInvSnap hRSeg hNat hStr)

private structure FallbackOut (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (base : Env .anon) (i : Nat)
    (pos : Nat) (fe : FEnv .anon) (pend : Array (PendingCheck .anon)) (hlt : i < ds.size) where
  state : PhaseAState ev ds core (i + 1)
  hBase : PushChain base state.fe
  hStep : ∃ s₁, s₁.core = core ∧
    annotDeclStep .verified ev (pos, fe, pend) ds[i] { core } =
      .ok ((state.pos, state.fe, state.pend), s₁)

private def commitStepFallback {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} {i : Nat} {base : Env .anon} (hlt : i < ds.size)
    (st : PhaseAState ev ds core i) (hBase : PushChain base st.fe) :
    Except (CheckError .anon × Nat)
      (FallbackOut ev ds core base i st.pos st.fe st.pend hlt) :=
  let pd := ds[i]
  let p := (st.pos, st.fe, st.pend)
  match hstep : annotDeclStepAnon ev p pd { core } with
  | .error err => .error err
  | .ok (p₁, s₁) =>
    if hc : s₁.core = core then
      have hStep' : annotDeclStep .verified ev p pd { core } = .ok (p₁, s₁) :=
        by simpa [annotDeclStepAnon] using hstep
      have hStepEx : ∃ s', s'.core = core ∧
          annotDeclStep .verified ev (st.pos, st.fe, st.pend) ds[i] { core } =
            .ok ((p₁.1, p₁.2.1, p₁.2.2), s') := ⟨s₁, hc, hStep'⟩
      have hRun' : ∃ s', s'.core = core ∧
          InstallRun .verified ev (ds.toList.take (i + 1))
            (0, mkFEnv Env.empty, #[]) { core } p₁ s' :=
        installRun_snoc_core hlt st.hRun hStepEx
      have hChain' : PushChain Env.empty p₁.2.1 := by
        obtain ⟨fe', pend', hp1, hsc⟩ := annotDeclStep_ok hStep'
        have hpush := annotStepC_push .verified st.pos st.hChain st.pend pd { core }
          (fe', pend') s₁ hsc
        rw [hp1]; exact hpush.1
      have hBase' : PushChain base p₁.2.1 := by
        obtain ⟨fe', pend', hp1, hsc⟩ := annotDeclStep_ok hStep'
        have hpush := annotStepC_push .verified st.pos hBase st.pend pd { core }
          (fe', pend') s₁ hsc
        rw [hp1]; exact hpush.1
      .ok ⟨⟨p₁.1, p₁.2.1, p₁.2.2, hRun', hChain'⟩, hBase', hStepEx⟩
    else
      .error (.internal "phase A: core config mutated", st.pos)

private def IdxEquiv (fe₁ fe₂ : FEnv .anon) : Prop :=
  fe₁.visibleBelow = fe₂.visibleBelow ∧
  ∀ n, fe₁.mergedIdxGet? n = fe₂.mergedIdxGet? n

private theorem IdxEquiv.find? {fe₁ fe₂ : FEnv .anon} (h : IdxEquiv fe₁ fe₂) :
    fe₁.find? = fe₂.find? := by
  funext n
  rw [FEnv.find?_eq_mergedIdxGet?, FEnv.find?_eq_mergedIdxGet?, h.1, h.2 n]

private theorem IdxEquiv.idxBounded {fe₁ fe₂ : FEnv .anon} (h : IdxEquiv fe₁ fe₂)
    (hb : IdxBounded fe₁) : IdxBounded fe₂ := by
  intro k c ci hk
  rw [← h.1]
  exact hb k c ci (by rw [h.2 k]; exact hk)

private theorem IdxEquiv.withEmptyOverlay {fe : FEnv .anon} (hov : fe.overlay = none)
    (cap : Nat) :
    IdxEquiv fe { fe with env := Env.empty, overlay := some (Std.HashMap.emptyWithCapacity cap) } := by
  refine ⟨rfl, fun n => ?_⟩
  exact (FEnv.mergedIdxGet?_withEmptyOverlay hov cap n).symm

private theorem IdxEquiv.push {fe₁ fe₂ : FEnv .anon} (h : IdxEquiv fe₁ fe₂)
    (ci : ConstantInfo .anon) :
    IdxEquiv (fe₁.push ci) (fe₂.push ci) := by
  refine ⟨by simp [FEnv.push, h.1], fun n => ?_⟩
  rw [FEnv.mergedIdxGet?_push, FEnv.mergedIdxGet?_push, h.1, h.2 n]

private theorem IdxEquiv.pushAll {fe₁ fe₂ : FEnv .anon} :
    ∀ (L : List (ConstantInfo .anon)),
      IdxEquiv fe₁ fe₂ → IdxEquiv (FEnv.pushAll L fe₁) (FEnv.pushAll L fe₂)
  | [], h => h
  | ci :: rest, h => IdxEquiv.pushAll rest (h.push ci)

private theorem IdxEquiv.setEnvEmpty {fe₁ fe₂ : FEnv .anon} (h : IdxEquiv fe₁ fe₂) :
    IdxEquiv fe₁ { fe₂ with env := Env.empty } := h

private theorem pushAll_mkFEnv' : ∀ (L : List (ConstantInfo .anon)) (env : Env .anon),
    FEnv.pushAll L (mkFEnv env) = mkFEnv ⟨L.reverse ++ env.consts⟩
  | [], _ => rfl
  | ci :: rest, env => by
    show FEnv.pushAll rest (mkFEnv ⟨ci :: env.consts⟩) = _
    rw [pushAll_mkFEnv' rest ⟨ci :: env.consts⟩, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem fe_eq_pushAll_newConstsC {fe fe' : FEnv .anon}
    (hFe : PushChain Env.empty fe) (hStep : PushChain fe.env fe') :
    fe' = FEnv.pushAll (newConstsC fe fe').reverse fe := by
  have hnc := newConstsC_of_pushChain hFe hStep
  generalize newConstsC fe fe' = L at hnc ⊢
  have henv : fe'.env = ⟨L ++ fe.env.consts⟩ := by
    cases h : fe'.env with
    | mk cs => rw [h] at hnc; exact congrArg Env.mk hnc
  rw [hStep.canon, hFe.canon, pushAll_mkFEnv', List.reverse_reverse, henv]

private def OvInv (feOv : FEnv .anon) (visOv : Nat) (feCur : FEnv .anon) : Prop :=
  ∃ feOvFlat : FEnv .anon,
    PushChain Env.empty feOvFlat ∧
    PushChain feOvFlat.env feCur ∧
    feOvFlat.visibleBelow = visOv ∧
    IdxEquiv feOvFlat feOv

private theorem OvInv.advance {ev : Evidences .anon} {core : CoreConfig}
    {feOv fe fe' : FEnv .anon} {visOv pos pos' : Nat}
    {pend pend' : Array (PendingCheck .anon)} {pd : Declaration .anon}
    (hOv : OvInv feOv visOv fe)
    (hStepCore : ∃ s₁, s₁.core = core ∧
      annotDeclStep .verified ev (pos, fe, pend) pd { core } = .ok ((pos', fe', pend'), s₁)) :
    OvInv feOv visOv fe' := by
  rcases hOv with ⟨feOvFlat, hFlat, hStepFlat, hVis, hEq⟩
  obtain ⟨s₁, _, hst⟩ := hStepCore
  obtain ⟨fe₁, pend₁, hp1, hsc⟩ := annotDeclStep_ok hst
  have hpush := annotStepC_push .verified pos hStepFlat pend pd { core } (fe₁, pend₁) s₁ hsc
  have hfeEq : fe' = fe₁ := congrArg (·.2.1) hp1
  exact ⟨feOvFlat, hFlat, hfeEq ▸ hpush.1, hVis, hEq⟩

private theorem OvInv.of_pushChain {feOv fe fe' : FEnv .anon} {visOv : Nat}
    (hOv : OvInv feOv visOv fe) (hStep : PushChain fe.env fe') :
    OvInv feOv visOv fe' := by
  rcases hOv with ⟨feOvFlat, hFlat, hStepFlat, hVis, hEq⟩
  exact ⟨feOvFlat, hFlat, hStepFlat.trans hStep, hVis, hEq⟩

private theorem OvInv.catchUp {feOv fe : FEnv .anon} {visOv : Nat}
    (hOv : OvInv feOv visOv fe) :
    IdxEquiv fe { pushAllAnon (newConstsCAt visOv fe).reverse feOv with env := Env.empty } := by
  rcases hOv with ⟨feOvFlat, hFlat, hStepFlat, hVis, hEq⟩
  have hNc : newConstsCAt visOv fe = newConstsC feOvFlat fe := by
    unfold newConstsCAt newConstsC; rw [hVis]
  have hFeEq : fe = FEnv.pushAll (newConstsC feOvFlat fe).reverse feOvFlat :=
    fe_eq_pushAll_newConstsC hFlat hStepFlat
  have hPushEq : pushAllAnon (newConstsCAt visOv fe).reverse feOv =
      FEnv.pushAll (newConstsC feOvFlat fe).reverse feOv := by
    rw [hNc, pushAllAnon_eq]
  rw [hPushEq]
  exact (hFeEq ▸ IdxEquiv.pushAll _ hEq).setEnvEmpty

private def LayerReach (ev : Evidences .anon) (core : CoreConfig)
    (feView : FEnv .anon) (natLitSnap strLitSnap : Bool)
    (pos : Nat) (fe : FEnv .anon) (pend : Array (PendingCheck .anon)) : Prop :=
  ∃ (posSnap : Nat) (feSnap : FEnv .anon) (pendSnap : Array (PendingCheck .anon)),
    PushChain Env.empty feSnap ∧
    feView.find? = feSnap.find? ∧
    IdxBounded feView ∧
    EnvClosedInv feSnap ∧
    natLitSnap = natLitSupportedF feSnap ∧
    strLitSnap = strLitSupportedF feSnap ∧
    PushChain feSnap.env fe ∧
    WinSeg ev core posSnap feSnap pendSnap pos fe pend

private theorem LayerReach.atState {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} {k : Nat} (st : PhaseAState ev ds core k)
    {feView : FEnv .anon} (hEq : IdxEquiv st.fe feView) :
    LayerReach ev core feView (natLitSupportedF st.fe) (strLitSupportedF st.fe)
      st.pos st.fe st.pend := by
  have hbFe : IdxBounded st.fe := st.hChain.canon ▸ IdxBounded.of_mkFEnv st.fe.env
  have hInv : EnvClosedInv st.fe := by
    rcases st.hRun with ⟨s₀, _, hR⟩
    exact installRun_empty_envClosedInv hR
  exact ⟨st.pos, st.fe, st.pend, st.hChain, hEq.find?.symm, hEq.idxBounded hbFe,
    hInv, rfl, rfl, PushChain.self st.hChain.canon, WinSeg.refl st.pos st.fe st.pend⟩

private theorem LayerReach.step {ev : Evidences .anon} {core : CoreConfig}
    {feView : FEnv .anon} {natLitSnap strLitSnap : Bool}
    {pos pos' : Nat} {fe fe' : FEnv .anon} {pend pend' : Array (PendingCheck .anon)}
    {pd : Declaration .anon}
    (h : LayerReach ev core feView natLitSnap strLitSnap pos fe pend)
    (hStepCore : ∃ s₁, s₁.core = core ∧
      annotDeclStep .verified ev (pos, fe, pend) pd { core } =
        .ok ((pos', fe', pend'), s₁)) :
    LayerReach ev core feView natLitSnap strLitSnap pos' fe' pend' := by
  rcases h with ⟨posSnap, feSnap, pendSnap, hSnap, hView, hbView, hInv, hNat, hStr, hStep, hSeg⟩
  have hStep' : PushChain feSnap.env fe' := by
    obtain ⟨s₁, _, hst⟩ := hStepCore
    obtain ⟨fe₁, pend₁, hp1, hsc⟩ := annotDeclStep_ok hst
    have hpush := annotStepC_push .verified pos hStep pend pd { core } (fe₁, pend₁) s₁ hsc
    have hfeEq : fe' = fe₁ := congrArg (·.2.1) hp1
    exact hfeEq ▸ hpush.1
  exact ⟨posSnap, feSnap, pendSnap, hSnap, hView, hbView, hInv, hNat, hStr, hStep', hSeg.snoc hStepCore⟩

private theorem LayerReach.fenvExt {ev : Evidences .anon} {core : CoreConfig}
    {feView : FEnv .anon} {natLitSnap strLitSnap : Bool}
    {pos : Nat} {fe : FEnv .anon} {pend : Array (PendingCheck .anon)}
    (h : LayerReach ev core feView natLitSnap strLitSnap pos fe pend) :
    FEnvExt feView fe := by
  rcases h with ⟨_, feSnap, _, hSnap, hView, _, _, _, _, hStep, _⟩
  have hExtSnap := FEnvExt.of_pushChain hSnap hStep
  exact fun n ci hn => hExtSnap n ci (hView ▸ hn)

private theorem LayerReach.closedExt_of_ok {ev : Evidences .anon} {core : CoreConfig}
    {feView : FEnv .anon} {natLitSnap strLitSnap : Bool}
    {pos : Nat} {fe : FEnv .anon} {pend : Array (PendingCheck .anon)}
    (h : LayerReach ev core feView natLitSnap strLitSnap pos fe pend)
    (hOk : ((natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
            (strLitSnap || (strLitSupportedF fe == strLitSnap))) = true) :
    ClosedExt feView fe ∧ IdxBounded feView ∧
    (∀ k' ci, feView.find? k' = some ci → ci.name = k') := by
  rcases h with ⟨posSnap, feSnap, pendSnap, hSnap, hView, hbView, hInv, hNat, hStr, hStep, hSeg⟩
  have hExtSnap := FEnvExt.of_pushChain hSnap hStep
  have ⟨hNatEq, hStrEq⟩ := litGuards_of_ok hExtSnap hNat hStr hOk
  have hClosed := closedExt_of_seg hSnap hView hInv hSeg hNatEq hStrEq
  have hName₁ : ∀ k' ci, feView.find? k' = some ci → ci.name = k' := by
    intro k' ci hk'
    rw [hView, hSnap.find?] at hk'
    unfold Env.find? at hk'
    have hbeq := List.find?_some hk'
    exact eq_of_beq hbeq
  exact ⟨hClosed, hbView, hName₁⟩

private structure CommitOut (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (feOv : FEnv .anon) (visOv hi : Nat) where
  state : PhaseAState ev ds core hi
  hOv : OvInv feOv visOv state.fe
  stats : WaveStats

private def commitWindow {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} (feView : FEnv .anon) (natLitSnap strLitSnap : Bool)
    (lo hi : Nat) (hHi : hi ≤ ds.size)
    (entries : { a : Array (Option (Σ i : Fin ds.size, PreAnnotEntry ev feView core ds[i])) // a.size = hi - lo })
    (phaseLog : Bool) (feOv : FEnv .anon) (visOv : Nat) :
    (k : Nat) → (hk : lo ≤ k) → (hkh : k ≤ hi) →
    (st : PhaseAState ev ds core k) →
    (hReach : LayerReach ev core feView natLitSnap strLitSnap st.pos st.fe st.pend) →
    (hOv : OvInv feOv visOv st.fe) →
    (stats : WaveStats) →
    IO (Except (CheckError .anon × Nat) (CommitOut ev ds core feOv visOv hi))
  | k, hk, hkh, ⟨pos, fe, pend, hRun, hChain⟩, hReach, hOv, stats => do
    if hlt : k < hi then
      have hds : k < ds.size := Nat.lt_of_lt_of_le hlt hHi
      let item? := entries.1[k - lo]'(by rw [entries.2]; omega)
      match item? with
      | some ⟨idx, .thm cvA value chks hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hChks : checksHold fe chks = true then
            let vis := fe.visibleBelow
            have hPFSpec := pushIfFreshAnon_spec hChain.canon (.thmInfo cvA value)
            match hPF : pushIfFreshAnon fe (.thmInfo cvA value) with
            | (false, fe') =>
              have hPF1 : (pushIfFreshAnon fe (.thmInfo cvA value)).1 = false := by rw [hPF]
              have hFresh : (fe.find? cvA.name).isSome = false := by
                have := hPFSpec.1; rw [hPF1] at this; exact this.symm
              have hFe'Eq : fe' = fe.push (.thmInfo cvA value) := by
                have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
              let pend' := pend.push ⟨⟨.thm, cvA, value⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hReach.fenvExt hFresh hChks rfl
                exact ⟨s₁, hs₁, hFe'Eq ▸ hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
              let stats' := if phaseLog then { stats with thmHits := stats.thmHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
            | (true, feSame) =>
              have hPF1 : (pushIfFreshAnon fe (.thmInfo cvA value)).1 = true := by rw [hPF]
              have hFeSame : feSame = fe := by
                have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
              let stSame : PhaseAState ev ds core k := ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds stSame stSame.hChain with
              | .error err => return .error err
              | .ok out =>
                have hStep' : ∃ s₁, s₁.core = core ∧
                    annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                      .ok ((out.state.pos, out.state.fe, out.state.pend), s₁) := hFeSame ▸ out.hStep
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbThmN := stats.fbThmN + 1, fbThmNs := stats.fbThmNs + dt }
                  else pure stats
                commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                  (k + 1) (by omega) hlt out.state (hReach.step hStep') (hOv.advance hStep') stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
            | .error err => return .error err
            | .ok out =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with
                    fbThmN := stats.fbThmN + 1, fbThmNs := stats.fbThmNs + dt,
                    fbChkN := stats.fbChkN + 1, fbChkNs := stats.fbChkNs + dt }
                else pure stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
          | .error err => return .error err
          | .ok out =>
            commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
              (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats
      | some ⟨idx, .defn cvA jv hint chks hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hChks : checksHold fe chks = true then
            let vis := fe.visibleBelow
            have hPFSpec := pushIfFreshAnon_spec hChain.canon (.defnInfo cvA jv hint)
            match hPF : pushIfFreshAnon fe (.defnInfo cvA jv hint) with
            | (false, fe') =>
              have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = false := by rw [hPF]
              have hFresh : (fe.find? cvA.name).isSome = false := by
                have := hPFSpec.1; rw [hPF1] at this; exact this.symm
              have hFe'Eq : fe' = fe.push (.defnInfo cvA jv hint) := by
                have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
              let pend' := pend.push ⟨⟨.defn, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hReach.fenvExt hFresh hChks rfl
                exact ⟨s₁, hs₁, hFe'Eq ▸ hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
              let stats' := if phaseLog then { stats with defnHits := stats.defnHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
            | (true, feSame) =>
              have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = true := by rw [hPF]
              have hFeSame : feSame = fe := by
                have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
              let stSame : PhaseAState ev ds core k := ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds stSame stSame.hChain with
              | .error err => return .error err
              | .ok out =>
                have hStep' : ∃ s₁, s₁.core = core ∧
                    annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                      .ok ((out.state.pos, out.state.fe, out.state.pend), s₁) := hFeSame ▸ out.hStep
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt }
                  else pure stats
                commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                  (k + 1) (by omega) hlt out.state (hReach.step hStep') (hOv.advance hStep') stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
            | .error err => return .error err
            | .ok out =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with
                    fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt,
                    fbChkN := stats.fbChkN + 1, fbChkNs := stats.fbChkNs + dt }
                else pure stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
          | .error err => return .error err
          | .ok out =>
            commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
              (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats
      | some ⟨idx, .opaq cvA jv chks hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hChks : checksHold fe chks = true then
            let vis := fe.visibleBelow
            have hPFSpec := pushIfFreshAnon_spec hChain.canon (.axiomInfo cvA)
            match hPF : pushIfFreshAnon fe (.axiomInfo cvA) with
            | (false, fe') =>
              have hPF1 : (pushIfFreshAnon fe (.axiomInfo cvA)).1 = false := by rw [hPF]
              have hFresh : (fe.find? cvA.name).isSome = false := by
                have := hPFSpec.1; rw [hPF1] at this; exact this.symm
              have hFe'Eq : fe' = fe.push (.axiomInfo cvA) := by
                have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
              let pend' := pend.push ⟨⟨.opaque, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hReach.fenvExt hFresh hChks rfl
                exact ⟨s₁, hs₁, hFe'Eq ▸ hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
              let stats' := if phaseLog then { stats with opaqHits := stats.opaqHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
            | (true, feSame) =>
              have hPF1 : (pushIfFreshAnon fe (.axiomInfo cvA)).1 = true := by rw [hPF]
              have hFeSame : feSame = fe := by
                have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
              let stSame : PhaseAState ev ds core k := ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds stSame stSame.hChain with
              | .error err => return .error err
              | .ok out =>
                have hStep' : ∃ s₁, s₁.core = core ∧
                    annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                      .ok ((out.state.pos, out.state.fe, out.state.pend), s₁) := hFeSame ▸ out.hStep
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbOtherN := stats.fbOtherN + 1, fbOtherNs := stats.fbOtherNs + dt }
                  else pure stats
                commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                  (k + 1) (by omega) hlt out.state (hReach.step hStep') (hOv.advance hStep') stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
            | .error err => return .error err
            | .ok out =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with
                    fbOtherN := stats.fbOtherN + 1, fbOtherNs := stats.fbOtherNs + dt,
                    fbChkN := stats.fbChkN + 1, fbChkNs := stats.fbChkNs + dt }
                else pure stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
          | .error err => return .error err
          | .ok out =>
            commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
              (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats
      | some ⟨idx, .knotThm cvA value hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          let okLit : Bool :=
            (natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
            (strLitSnap || (strLitSupportedF fe == strLitSnap))
          if hLit : okLit = true then
            have ⟨hClosed, _, _⟩ := hReach.closedExt_of_ok hLit
            let vis := fe.visibleBelow
            have hPFSpec := pushIfFreshAnon_spec hChain.canon (.thmInfo cvA value)
            match hPF : pushIfFreshAnon fe (.thmInfo cvA value) with
            | (false, fe') =>
              have hPF1 : (pushIfFreshAnon fe (.thmInfo cvA value)).1 = false := by rw [hPF]
              have hFresh : (fe.find? cvA.name).isSome = false := by
                have := hPFSpec.1; rw [hPF1] at this; exact this.symm
              have hFe'Eq : fe' = fe.push (.thmInfo cvA value) := by
                have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
              let pend' := pend.push ⟨⟨.thm, cvA, value⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hClosed hFresh rfl
                exact ⟨s₁, hs₁, hFe'Eq ▸ hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
              let stats' := if phaseLog then { stats with knotThmHits := stats.knotThmHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
            | (true, feSame) =>
              have hPF1 : (pushIfFreshAnon fe (.thmInfo cvA value)).1 = true := by rw [hPF]
              have hFeSame : feSame = fe := by
                have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
              let stSame : PhaseAState ev ds core k := ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds stSame stSame.hChain with
              | .error err => return .error err
              | .ok out =>
                have hStep' : ∃ s₁, s₁.core = core ∧
                    annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                      .ok ((out.state.pos, out.state.fe, out.state.pend), s₁) := hFeSame ▸ out.hStep
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbThmN := stats.fbThmN + 1, fbThmNs := stats.fbThmNs + dt }
                  else pure stats
                commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                  (k + 1) (by omega) hlt out.state (hReach.step hStep') (hOv.advance hStep') stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
            | .error err => return .error err
            | .ok out =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with fbThmN := stats.fbThmN + 1, fbThmNs := stats.fbThmNs + dt }
                else pure stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
          | .error err => return .error err
          | .ok out =>
            commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
              (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats
      | some ⟨idx, .knotDefn cvA jv hint hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          let okLit : Bool :=
            (natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
            (strLitSnap || (strLitSupportedF fe == strLitSnap))
          if hLit : okLit = true then
            have ⟨hClosed, _, _⟩ := hReach.closedExt_of_ok hLit
            let vis := fe.visibleBelow
            have hPFSpec := pushIfFreshAnon_spec hChain.canon (.defnInfo cvA jv hint)
            match hPF : pushIfFreshAnon fe (.defnInfo cvA jv hint) with
            | (false, fe') =>
              have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = false := by rw [hPF]
              have hFresh : (fe.find? cvA.name).isSome = false := by
                have := hPFSpec.1; rw [hPF1] at this; exact this.symm
              have hFe'Eq : fe' = fe.push (.defnInfo cvA jv hint) := by
                have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
              let pend' := pend.push ⟨⟨.defn, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hClosed hFresh rfl
                exact ⟨s₁, hs₁, hFe'Eq ▸ hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
              let stats' := if phaseLog then { stats with knotDefnHits := stats.knotDefnHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
            | (true, feSame) =>
              have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = true := by rw [hPF]
              have hFeSame : feSame = fe := by
                have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
              let stSame : PhaseAState ev ds core k := ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds stSame stSame.hChain with
              | .error err => return .error err
              | .ok out =>
                have hStep' : ∃ s₁, s₁.core = core ∧
                    annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                      .ok ((out.state.pos, out.state.fe, out.state.pend), s₁) := hFeSame ▸ out.hStep
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt }
                  else pure stats
                commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                  (k + 1) (by omega) hlt out.state (hReach.step hStep') (hOv.advance hStep') stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
            | .error err => return .error err
            | .ok out =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt }
                else pure stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
          | .error err => return .error err
          | .ok out =>
            commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
              (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats
      | some ⟨idx, .knotOpaq cvA jv hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          let okLit : Bool :=
            (natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
            (strLitSnap || (strLitSupportedF fe == strLitSnap))
          if hLit : okLit = true then
            have ⟨hClosed, _, _⟩ := hReach.closedExt_of_ok hLit
            let vis := fe.visibleBelow
            have hPFSpec := pushIfFreshAnon_spec hChain.canon (.axiomInfo cvA)
            match hPF : pushIfFreshAnon fe (.axiomInfo cvA) with
            | (false, fe') =>
              have hPF1 : (pushIfFreshAnon fe (.axiomInfo cvA)).1 = false := by rw [hPF]
              have hFresh : (fe.find? cvA.name).isSome = false := by
                have := hPFSpec.1; rw [hPF1] at this; exact this.symm
              have hFe'Eq : fe' = fe.push (.axiomInfo cvA) := by
                have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
              let pend' := pend.push ⟨⟨.opaque, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hClosed hFresh rfl
                exact ⟨s₁, hs₁, hFe'Eq ▸ hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
              let stats' := if phaseLog then { stats with knotOpaqHits := stats.knotOpaqHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
            | (true, feSame) =>
              have hPF1 : (pushIfFreshAnon fe (.axiomInfo cvA)).1 = true := by rw [hPF]
              have hFeSame : feSame = fe := by
                have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
              let stSame : PhaseAState ev ds core k := ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds stSame stSame.hChain with
              | .error err => return .error err
              | .ok out =>
                have hStep' : ∃ s₁, s₁.core = core ∧
                    annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                      .ok ((out.state.pos, out.state.fe, out.state.pend), s₁) := hFeSame ▸ out.hStep
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbOtherN := stats.fbOtherN + 1, fbOtherNs := stats.fbOtherNs + dt }
                  else pure stats
                commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                  (k + 1) (by omega) hlt out.state (hReach.step hStep') (hOv.advance hStep') stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
            | .error err => return .error err
            | .ok out =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with fbOtherN := stats.fbOtherN + 1, fbOtherNs := stats.fbOtherNs + dt }
                else pure stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
          | .error err => return .error err
          | .ok out =>
            commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
              (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats
      | some ⟨idx, .blockInd added ctorNames hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          let okLit : Bool :=
            (natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
            (strLitSnap || (strLitSupportedF fe == strLitSnap))
          let okFresh : Bool :=
            if okLit then
              added.all (fun c => (fe.find? c.name).isNone) &&
              ctorNames.all (fun c => (fe.find? c).isNone)
            else false
          if hOk : okLit = true ∧ okFresh = true then
            have ⟨hClosed, hbView, hName₁⟩ := hReach.closedExt_of_ok hOk.1
            have hFrBoth : added.all (fun c => (fe.find? c.name).isNone) = true ∧
                ctorNames.all (fun c => (fe.find? c).isNone) = true := by
              have h2 := hOk.2
              simp only [okFresh, hOk.1, ↓reduceIte, Bool.and_eq_true] at h2
              exact h2
            have hFresh₂ : ∀ c ∈ added, fe.find? c.name = none := fun c hc =>
              Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hFrBoth.1 c hc)
            have hCtorFresh₂ : ∀ c ∈ ctorNames, fe.find? c = none := fun c hc =>
              Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hFrBoth.2 c hc)
            have hb₂ : IdxBounded fe := hChain.canon ▸ IdxBounded.of_mkFEnv fe.env
            have hNoOrphan₂ : NoOrphanProjAux fe := by
              rcases hRun with ⟨s₀, _, hR⟩
              exact NoOrphanProjAux.installRun_empty hR
            let fe' := pushAllAnon added fe
            have hFe'Eq : fe' = FEnv.pushAll added fe := pushAllAnon_eq added fe
            have hStepCore : ∃ s₁, s₁.core = core ∧
                annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                  .ok ((pos + 1, fe', pend), s₁) := by
              obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core }
                hClosed hbView hb₂ hName₁ hNoOrphan₂ hFresh₂ hCtorFresh₂ rfl
              exact ⟨s₁, hs₁, hFe'Eq ▸ hPdEq ▸ hst⟩
            have hRun' := installRun_snoc_core hds hRun hStepCore
            have hChain' : PushChain Env.empty fe' := by
              obtain ⟨s₁, _, hst⟩ := hStepCore
              obtain ⟨fe₁, pend₁, hp1, hsc⟩ := annotDeclStep_ok hst
              have hpush := annotStepC_push .verified pos hChain pend ds[k] { core } (fe₁, pend₁) s₁ hsc
              have hfeEq : fe' = fe₁ := congrArg (·.2.1) hp1
              exact hfeEq ▸ hpush.1
            let st' : PhaseAState ev ds core (k + 1) :=
              ⟨pos + 1, fe', pend, hRun', hChain'⟩
            let stats' := if phaseLog then { stats with indHits := stats.indHits + 1 } else stats
            commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
              (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
            | .error err => return .error err
            | .ok out =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with indN := stats.indN + 1, indNs := stats.indNs + dt }
                else pure stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
          | .error err => return .error err
          | .ok out =>
            commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
              (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats
      | some ⟨idx, .knotDivMod cvA jv hint proofs hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          let okLit : Bool :=
            (natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
            (strLitSnap || (strLitSupportedF fe == strLitSnap))
          if hLit : okLit = true then
            if hEvLoc : evidenceLocal fe.find? cvA.name jv proofs = true then
              have ⟨hClosed, hbView, _⟩ := hReach.closedExt_of_ok hLit
              have hb₂ : IdxBounded fe := hChain.canon ▸ IdxBounded.of_mkFEnv fe.env
              have hPFSpec := pushIfFreshAnon_spec hChain.canon (.defnInfo cvA jv hint)
              match hPF : pushIfFreshAnon fe (.defnInfo cvA jv hint) with
              | (false, fe') =>
                have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = false := by rw [hPF]
                have hFresh : (fe.find? cvA.name).isSome = false := by
                  have := hPFSpec.1; rw [hPF1] at this; exact this.symm
                have hFe'Eq : fe' = fe.push (.defnInfo cvA jv hint) := by
                  have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
                have hNone : fe.find? cvA.name = none :=
                  Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
                have hStepCore : ∃ s₁, s₁.core = core ∧
                    annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                      .ok ((pos + 1, fe', pend), s₁) := by
                  obtain ⟨s₁, hs₁, hst⟩ := hProof fe pos pend { core } hClosed hbView hb₂ hFresh hEvLoc rfl
                  exact ⟨s₁, hs₁, hFe'Eq ▸ hPdEq ▸ hst⟩
                have hRun' := installRun_snoc_core hds hRun hStepCore
                let st' : PhaseAState ev ds core (k + 1) :=
                  ⟨pos + 1, fe', pend, hRun', hFe'Eq ▸ hChain.push hNone⟩
                let stats' := if phaseLog then { stats with divModHits := stats.divModHits + 1 } else stats
                commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                  (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
              | (true, feSame) =>
                have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = true := by rw [hPF]
                have hFeSame : feSame = fe := by
                  have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
                let stSame : PhaseAState ev ds core k := ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
                let t0 ← if phaseLog then IO.monoNanosNow else pure 0
                match commitStepFallback hds stSame stSame.hChain with
                | .error err => return .error err
                | .ok out =>
                  have hStep' : ∃ s₁, s₁.core = core ∧
                      annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                        .ok ((out.state.pos, out.state.fe, out.state.pend), s₁) := hFeSame ▸ out.hStep
                  let stats' ← if phaseLog then do
                      let dt := (← IO.monoNanosNow) - t0
                      pure { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt }
                    else pure stats
                  commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                    (k + 1) (by omega) hlt out.state (hReach.step hStep') (hOv.advance hStep') stats'
            else
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
              | .error err => return .error err
              | .ok out =>
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt }
                  else pure stats
                commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                  (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
            | .error err => return .error err
            | .ok out =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt }
                else pure stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
          | .error err => return .error err
          | .ok out =>
            commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
              (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats
      | _ =>
        let t0 ← if phaseLog then IO.monoNanosNow else pure 0
        match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hChain with
        | .error err => return .error err
        | .ok out =>
          let stats' ← if phaseLog then do
              let dt := (← IO.monoNanosNow) - t0
              match ds[k] with
              | .indDecl .. => pure { stats with indN := stats.indN + 1, indNs := stats.indNs + dt }
              | .thmDecl .. =>
                pure (recordFbReason feView { stats with fbThmN := stats.fbThmN + 1, fbThmNs := stats.fbThmNs + dt } dt ds[k])
              | .defnDecl .. =>
                pure (recordFbReason feView { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt } dt ds[k])
              | _ => pure { stats with fbOtherN := stats.fbOtherN + 1, fbOtherNs := stats.fbOtherNs + dt }
            else pure stats
          commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
            (k + 1) (by omega) hlt out.state (hReach.step out.hStep) (hOv.advance out.hStep) stats'
    else
      have hEq : k = hi := by omega
      return .ok (hEq ▸ CommitOut.mk ⟨pos, fe, pend, hRun, hChain⟩ hOv stats)
termination_by k => hi - k

/-- Result of Phase A carrying the kernel-verified `InstalledEnv` plus erased
canonical index and name-uniqueness proofs. -/
structure InstalledPar (ev : Evidences .anon) (ds : List (Declaration .anon))
    (core : CoreConfig) where
  installed : InstalledEnv .verified ev ds core
  hCanon : installed.fe = mkFEnv installed.fe.env
  hNodup : (installed.fe.env.consts.map (·.name)).Nodup

/-! ## Fast Single-Threaded Structural Annotator (`annotPureSeq`) -/

private def annotPureSeqPisWith (fe : @& FEnv .anon) (lps : @& List LevelParam)
    (go : Nat → Expr .anon → AnnotMp → Option (Expr .anon × AnnotMp)) (d : Nat) :
    Nat → Expr .anon → Nat → Array (Expr .anon) → AnnotStkFast .anon →
    AnnotMp → Option (Expr .anon × AnnotMp)
  | 0, t, k, fvs, stk, mp =>
    let to := instRevFast t fvs
    match go (d + k) to mp with
    | none => none
    | some (leaf', mp₁) =>
      match typeSortPWF fe leaf' with
      | some pw =>
        if pw.paramsDefined lps then
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPureFast reuseForallE d (some pw) stk (k - 1) cur, mp₁)
        else none
      | none => none
  | pfuel + 1, t, k, fvs, stk, mp =>
    match t with
    | .forallE ty body mb =>
      let tyo := instRevFast ty fvs
      match go (d + k) tyo mp with
      | none => none
      | some (ty', mp₁) =>
        let fv := Expr.fvar (d + k) ty'
        annotPureSeqPisWith fe lps go d pfuel body (k + 1) (fvs.push fv)
          (.cons t ty' mb stk) mp₁
    | _ =>
      let to := instRevFast t fvs
      match go (d + k) to mp with
      | none => none
      | some (leaf', mp₁) =>
        match typeSortPWF fe leaf' with
        | some pw =>
          if pw.paramsDefined lps then
            let cur := Expr.abstractRangeC leaf' d k
            some (annotateBindersOutPureFast reuseForallE d (some pw) stk (k - 1) cur, mp₁)
          else none
        | none => none

private def annotPureSeqLamsWith (fe : @& FEnv .anon) (lps : @& List LevelParam)
    (go : Nat → Expr .anon → AnnotMp → Option (Expr .anon × AnnotMp)) (d : Nat) :
    Nat → Expr .anon → Nat → Array (Expr .anon) → AnnotStkFast .anon →
    AnnotMp → Option (Expr .anon × AnnotMp)
  | 0, t, k, fvs, stk, mp =>
    let to := instRevFast t fvs
    match go (d + k) to mp with
    | none => none
    | some (leaf', mp₁) =>
      match proofPWF fe leaf' with
      | some pw =>
        if pw.paramsDefined lps then
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPureFast reuseLam d (some pw) stk (k - 1) cur, mp₁)
        else none
      | none => none
  | pfuel + 1, t, k, fvs, stk, mp =>
    match t with
    | .lam ty body mb =>
      let tyo := instRevFast ty fvs
      match go (d + k) tyo mp with
      | none => none
      | some (ty', mp₁) =>
        let fv := Expr.fvar (d + k) ty'
        annotPureSeqLamsWith fe lps go d pfuel body (k + 1) (fvs.push fv)
          (.cons t ty' mb stk) mp₁
    | _ =>
      let to := instRevFast t fvs
      match go (d + k) to mp with
      | none => none
      | some (leaf', mp₁) =>
        match proofPWF fe leaf' with
        | some pw =>
          if pw.paramsDefined lps then
            let cur := Expr.abstractRangeC leaf' d k
            some (annotateBindersOutPureFast reuseLam d (some pw) stk (k - 1) cur, mp₁)
          else none
        | none => none

/-- Direct self-recursive 1T structural annotator against live `fe`: threads a
bare `Std.HashMap (Expr .anon) (Expr .anon)` (zero `CState`/`CoreFnsI`/`Except`
allocations), reuses unchanged DAG nodes in place, fuses `(fe.find? n).isSome`
into `.const`/`.proj`, and checks `pw.paramsDefined lps` inline so hits skip
both `constsResolveFC` and the second `allLevelParamsDefinedC` walk. -/
private def annotPureSeq (fe : @& FEnv .anon) (lps : @& List LevelParam)
    (natOk strOk : Bool) :
    Nat → Nat → Expr .anon → AnnotMp → Option (Expr .anon × AnnotMp)
  | 0, _, _, _ => none
  | fuel + 1, d, e, mp =>
    match e with
    | .bvar _ | .sort _ => some (e, mp)
    | .const n _ => if (fe.find? n).isSome then some (e, mp) else none
    | .fvar idx _ => if idx < d then some (e, mp) else none
    | .lit (.natVal _) => if natOk then some (e, mp) else none
    | .lit (.strVal _) => if strOk then some (e, mp) else none
    | _ =>
      match mp[e]? with
      | some r => some (r, mp)
      | none =>
        let bodyRes : Option (Expr .anon × AnnotMp) :=
          match h2 : e with
          | .app f a =>
            match annotPureSeq fe lps natOk strOk fuel d f mp with
            | none => none
            | some (f', mp₁) =>
              match annotPureSeq fe lps natOk strOk fuel d a mp₁ with
              | none => none
              | some (a', mp₂) => some (reuseAppWith e f a f' a' h2, mp₂)
          | .forallE ty body mb =>
            match annotPureSeq fe lps natOk strOk fuel d ty mp with
            | none => none
            | some (ty', mp₁) =>
              let fv := Expr.fvar d ty'
              let pfuel := peelFuelTo true mp₁ peelFuel body 0
              annotPureSeqPisWith fe lps (annotPureSeq fe lps natOk strOk fuel) d pfuel
                body 1 #[fv] (.cons e ty' mb .nil) mp₁
          | .lam ty body mb =>
            if e.bvarB = 0 then
              match annotPureSeq fe lps natOk strOk fuel d ty mp with
              | none => none
              | some (ty', mp₁) =>
                let fv := Expr.fvar d ty'
                let pfuel := peelFuelTo false mp₁ peelFuel body 0
                annotPureSeqLamsWith fe lps (annotPureSeq fe lps natOk strOk fuel) d pfuel
                  body 1 #[fv] (.cons e ty' mb .nil) mp₁
            else
              match annotPureSeq fe lps natOk strOk fuel d ty mp with
              | none => none
              | some (ty', mp₁) =>
                let fv := Expr.fvar d ty'
                let ob := Expr.instantiate1C body fv 0
                match annotPureSeq fe lps natOk strOk fuel (d + 1) ob mp₁ with
                | none => none
                | some (body', mp₂) =>
                  let bAbs := Expr.abstract1C body' d
                  if !pwWritten mb.pw then
                    match proofPWF fe body' with
                    | some pw =>
                      if pw.paramsDefined lps then
                        some (reuseLam e ty' bAbs (mb.withPw pw), mp₂)
                      else none
                    | none => none
                  else
                    some (reuseLam e ty' bAbs (mb.withPw mb.pw), mp₂)
          | .proj sn i pe =>
            match fuel with
            | 0 => none
            | _ + 1 =>
              match annotPureSeq fe lps natOk strOk fuel d pe mp with
              | none => none
              | some (e', mp₁) =>
                match e' with
                | .fvar idx ty =>
                  if idx < d then
                    if isStuckIndTy fe sn ty then
                      match fe.findProj? sn i with
                      | some entry =>
                        if (Expr.getAppArgsC ty).length == entry.numParams then
                          some (reuseProjWith e sn i pe e' h2, mp₁)
                        else none
                      | none => none
                    else none
                  else none
                | _ => none
          | _ => none
        match bodyRes with
        | none => none
        | some (r, mp₁) => some (r, mp₁.insert e r)

private theorem annotPureSeqPisWith_eq_core {fe : FEnv .anon} {lps : List LevelParam}
    {r : CoreFnsI .anon} {go : Nat → Expr .anon → AnnotMp → Option (Expr .anon × AnnotMp)}
    (hgo : ∀ d e mp res mp' (s : CState .anon),
      go d e mp = some (res, mp') → s.annotC = mp →
      r.annotate d e s = .ok (res, { s with annotC := mp' }))
    {d : Nat} :
    ∀ pfuel t k fvs stk mp res mp' (s : CState .anon),
      annotPureSeqPisWith fe lps go d pfuel t k fvs stk mp = some (res, mp') →
      s.annotC = mp →
      annotatePisI r fe d pfuel t k fvs stk.toList s = .ok (res, { s with annotC := mp' })
  | 0, t, k, fvs, stk, mp, res, mp', s, h, hMp => by
    unfold annotPureSeqPisWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) mp with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : typeSortPWF fe leaf' with
      | none => simp [hpw] at h
      | some pw =>
        rw [hpw] at h; rw [typeSortPWF_eq] at hpw; dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ s hg hMp]
          dsimp only [Except.bind]
          rw [hpw]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          rw [annotateBindersOutPureFast_eq reuseForallE_eq']
          exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
        · cases h
  | pfuel + 1, t, k, fvs, stk, mp, res, mp', s, h, hMp => by
    unfold annotPureSeqPisWith at h
    cases t with
    | forallE ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) mp with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁⟩ := p
        rw [hg] at h; dsimp only at h
        unfold annotatePisI
        dsimp only [instListRevM, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ s hg hMp]
        dsimp only [Except.bind]
        have hRec := annotPureSeqPisWith_eq_core hgo pfuel body (k + 1) _
          (.cons (Expr.forallE ty body mb) ty' mb stk) mp₁ res mp'
          { s with annotC := mp₁ } h rfl
        rw [cstate_with_annotC_with] at hRec
        exact hRec
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) mp with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : typeSortPWF fe leaf' with
        | none => rw [hpw] at h; cases h
        | some pw =>
          rw [hpw] at h; rw [typeSortPWF_eq] at hpw; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
            dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
              Except.pure, Except.bind]
            rw [hgo _ _ _ _ _ s hg hMp]
            dsimp only [Except.bind]
            rw [hpw]
            dsimp only [pure, StateT.pure, Except.pure, Except.bind]
            rw [annotateBindersOutPureFast_eq reuseForallE_eq']
            exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
          · cases h

private theorem annotPureSeqLamsWith_eq_core {fe : FEnv .anon} {lps : List LevelParam}
    {r : CoreFnsI .anon} {go : Nat → Expr .anon → AnnotMp → Option (Expr .anon × AnnotMp)}
    (hgo : ∀ d e mp res mp' (s : CState .anon),
      go d e mp = some (res, mp') → s.annotC = mp →
      r.annotate d e s = .ok (res, { s with annotC := mp' }))
    {d : Nat} :
    ∀ pfuel t k fvs stk mp res mp' (s : CState .anon),
      annotPureSeqLamsWith fe lps go d pfuel t k fvs stk mp = some (res, mp') →
      s.annotC = mp →
      annotateLamsI r fe d pfuel t k fvs stk.toList s = .ok (res, { s with annotC := mp' })
  | 0, t, k, fvs, stk, mp, res, mp', s, h, hMp => by
    unfold annotPureSeqLamsWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) mp with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : proofPWF fe leaf' with
      | none => simp [hpw] at h
      | some pw =>
        rw [hpw] at h; rw [proofPWF_eq] at hpw; dsimp only at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ s hg hMp]
          dsimp only [Except.bind]
          rw [hpw]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          rw [annotateBindersOutPureFast_eq reuseLam_eq']
          exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
        · cases h
  | pfuel + 1, t, k, fvs, stk, mp, res, mp', s, h, hMp => by
    unfold annotPureSeqLamsWith at h
    cases t with
    | lam ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) mp with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁⟩ := p
        rw [hg] at h; dsimp only at h
        unfold annotateLamsI
        dsimp only [instListRevM, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ s hg hMp]
        dsimp only [Except.bind]
        have hRec := annotPureSeqLamsWith_eq_core hgo pfuel body (k + 1) _
          (.cons (Expr.lam ty body mb) ty' mb stk) mp₁ res mp'
          { s with annotC := mp₁ } h rfl
        rw [cstate_with_annotC_with] at hRec
        exact hRec
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) mp with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : proofPWF fe leaf' with
        | none => rw [hpw] at h; cases h
        | some pw =>
          rw [hpw] at h; rw [proofPWF_eq] at hpw; dsimp only at h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
            dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
              Except.pure, Except.bind]
            rw [hgo _ _ _ _ _ s hg hMp]
            dsimp only [Except.bind]
            rw [hpw]
            dsimp only [pure, StateT.pure, Except.pure, Except.bind]
            rw [annotateBindersOutPureFast_eq reuseLam_eq']
            exact annotateBindersOutI_eq_pure _ d (some pw) stk.toList (k - 1) _ { s with annotC := mp₁ }
          · cases h

private theorem annotPureSeq_eq_coreKnotI {fe : FEnv .anon} {lps : List LevelParam}
    {natOk strOk : Bool} (hNat : natOk = natLitSupportedF fe) (hStr : strOk = strLitSupportedF fe) :
    ∀ fuel d e mp res mp' (s : CState .anon),
      annotPureSeq fe lps natOk strOk fuel d e mp = some (res, mp') →
      s.annotC = mp →
      (coreKnotI .verified fe fuel).annotate d e s = .ok (res, { s with annotC := mp' })
  | 0, _, _, _, _, _, _, h, _ => nomatch h
  | fuel + 1, d, e, mp, res, mp', s, h, hMp => by
    have ih := annotPureSeq_eq_coreKnotI (fe := fe) (lps := lps) (natOk := natOk) (strOk := strOk) hNat hStr fuel
    unfold annotPureSeq at h
    show memoAnnotI fe (fun d e => annotateBodyI (coreKnotI .verified fe fuel) fe d e) d e s =
      .ok (res, { s with annotC := mp' })
    cases e with
    | bvar _ | sort _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [← hMp, cstate_with_annotC_self s]; rfl
    | const n _ =>
      dsimp only at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      · cases h
    | fvar idx ty =>
      dsimp only at h; unfold memoAnnotI
      by_cases hlt : idx < d
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]
        simp [hlt, pure, StateT.pure, Except.pure]
      · simp [hlt] at h
    | lit l =>
      cases l with
      | natVal _ =>
        dsimp only at h; unfold memoAnnotI
        by_cases hn : natOk = true
        · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [← hMp, cstate_with_annotC_self s]
          have hn1 : natLitSupportedF fe = true := by rwa [← hNat]
          simp [hn1, pure, StateT.pure, Except.pure]
        · simp [hn] at h
      | strVal _ =>
        dsimp only at h; unfold memoAnnotI
        by_cases hs : strOk = true
        · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [← hMp, cstate_with_annotC_self s]
          have hs1 : strLitSupportedF fe = true := by rwa [← hStr]
          simp [hs1, pure, StateT.pure, Except.pure]
        · simp [hs] at h
    | app f a =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.app f a]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hf : annotPureSeq fe lps natOk strOk fuel d f mp with
        | none => simp [hf] at h
        | some pf =>
          obtain ⟨f', mp₁⟩ := pf
          rw [hf] at h; dsimp only at h
          cases ha : annotPureSeq fe lps natOk strOk fuel d a mp₁ with
          | none => simp [ha] at h
          | some pa =>
            obtain ⟨a', mp₂⟩ := pa
            rw [ha] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            unfold annotateBodyI
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
            rw [ih _ _ _ _ _ s hf hMp]
            dsimp only [Except.bind]
            rw [ih _ _ _ _ _ { s with annotC := mp₁ } ha rfl]
            dsimp only [Except.bind]
            rw [reuseAppWith_eq', cstate_with_annotC_with, cstate_with_annotC_with]; rfl
    | forallE ty body mb =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.forallE ty body mb]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hty : annotPureSeq fe lps natOk strOk fuel d ty mp with
        | none => simp [hty] at h
        | some pty =>
          obtain ⟨ty', mp₁⟩ := pty
          rw [hty] at h; dsimp only at h
          cases hpi : annotPureSeqPisWith fe lps (annotPureSeq fe lps natOk strOk fuel) d
              (peelFuelTo true mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
              (.cons (Expr.forallE ty body mb) ty' mb .nil) mp₁ with
          | none => simp [hpi] at h
          | some ppi =>
            obtain ⟨r₀, mp₂⟩ := ppi
            rw [hpi] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            unfold annotateBodyI
            dsimp only [withChain, peelFuelToM, bind, StateT.bind, get, getThe,
              MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
            rw [ih _ _ _ _ _ s hty hMp]
            dsimp only [Except.bind]
            have hPiEq := annotPureSeqPisWith_eq_core ih _ _ _ _ _ _ _ _ { s with annotC := mp₁ } hpi rfl
            dsimp only [AnnotStkFast.toList] at hPiEq
            rw [hPiEq]; dsimp only [Except.bind]
            rw [cstate_with_annotC_with, cstate_with_annotC_with]; rfl
    | lam ty body mb =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.lam ty body mb]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        by_cases hbb : (Expr.lam ty body mb).bvarB = 0
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPureSeq fe lps natOk strOk fuel d ty mp with
          | none => simp [hty] at h
          | some pty =>
            obtain ⟨ty', mp₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hlm : annotPureSeqLamsWith fe lps (annotPureSeq fe lps natOk strOk fuel) d
                (peelFuelTo false mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
                (.cons (Expr.lam ty body mb) ty' mb .nil) mp₁ with
            | none => simp [hlm] at h
            | some plm =>
              obtain ⟨r₀, mp₂⟩ := plm
              rw [hlm] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              unfold annotateBodyI
              dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                Except.pure, Except.bind]
              simp only [hbb, ↓reduceIte]
              dsimp only [peelFuelToM, get, getThe, MonadStateOf.get, StateT.get,
                bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
              rw [ih _ _ _ _ _ s hty hMp]
              dsimp only [Except.bind]
              have hLmEq := annotPureSeqLamsWith_eq_core ih _ _ _ _ _ _ _ _ { s with annotC := mp₁ } hlm rfl
              dsimp only [AnnotStkFast.toList] at hLmEq
              rw [hLmEq]; dsimp only [Except.bind]
              rw [cstate_with_annotC_with, cstate_with_annotC_with]; rfl
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPureSeq fe lps natOk strOk fuel d ty mp with
          | none => simp [hty] at h
          | some pty =>
            obtain ⟨ty', mp₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hb : annotPureSeq fe lps natOk strOk fuel (d + 1)
                (Expr.instantiate1C body (Expr.fvar d ty') 0) mp₁ with
            | none => simp [hb] at h
            | some pb =>
              obtain ⟨body', mp₂⟩ := pb
              rw [hb] at h; dsimp only at h
              by_cases hpwW : (!pwWritten mb.pw) = true
              · simp only [hpwW, ↓reduceIte] at h
                cases hpw : proofPWF fe body' with
                | none => simp [hpw] at h
                | some pw =>
                  rw [hpw] at h; rw [proofPWF_eq] at hpw; dsimp only at h
                  by_cases hPwOk : pw.paramsDefined lps = true
                  · simp only [hPwOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    unfold annotateBodyI
                    dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                      Except.pure, Except.bind]
                    simp only [hbb, ↓reduceIte]
                    dsimp only [inst1M, abstract1M, annotPwLamI,
                      bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                    rw [ih _ _ _ _ _ s hty hMp]
                    dsimp only [Except.bind]
                    rw [ih _ _ _ _ _ { s with annotC := mp₁ } hb rfl]
                    dsimp only [Except.bind]
                    simp only [hpwW, ↓reduceIte, hpw,
                      bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                    rw [reuseLam_eq', cstate_with_annotC_with, cstate_with_annotC_with]; rfl
                  · simp only [hPwOk, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hpwW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                unfold annotateBodyI
                dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                  Except.pure, Except.bind]
                simp only [hbb, ↓reduceIte]
                dsimp only [inst1M, abstract1M,
                  bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                rw [ih _ _ _ _ _ s hty hMp]
                dsimp only [Except.bind]
                rw [ih _ _ _ _ _ { s with annotC := mp₁ } hb rfl]
                dsimp only [Except.bind]
                simp only [hpwW, Bool.false_eq_true, ↓reduceIte,
                  bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                rw [reuseLam_eq', cstate_with_annotC_with, cstate_with_annotC_with]; rfl
    | letE ty v b n =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.letE ty v b n]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none => rw [hmem] at h; simp at h
    | proj sn i sub =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      rw [hMp]
      cases hmem : mp[Expr.proj sn i sub]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [← hMp, cstate_with_annotC_self s]; rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases fuel with
        | zero => simp at h
        | succ fuel' =>
          dsimp only at h
          cases hsub : annotPureSeq fe lps natOk strOk (fuel' + 1) d sub mp with
          | none => simp [hsub] at h
          | some psub =>
            obtain ⟨e', mp₁⟩ := psub
            rw [hsub] at h; dsimp only at h
            cases e' with
            | fvar idx ty =>
              dsimp only at h
              by_cases hlt : idx < d
              · simp only [hlt, ↓reduceIte] at h
                by_cases hst : isStuckIndTy fe sn ty = true
                · simp only [hst, ↓reduceIte] at h
                  cases hfp : fe.findProj? sn i with
                  | none => simp [hfp] at h
                  | some entry =>
                    rw [hfp] at h; dsimp only at h
                    by_cases hnp : ((Expr.getAppArgsC ty).length == entry.numParams) = true
                    · simp only [hnp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      obtain ⟨hstuck, us, hfn⟩ := isStuckIndTy_spec (FEnvExt.refl fe) hst
                      have hnp' : (Expr.getAppArgsC ty).length = entry.numParams := eq_of_beq hnp
                      unfold annotateBodyI
                      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                      rw [ih _ _ _ _ _ s hsub hMp]
                      dsimp only [Except.bind]
                      have hinf : (coreKnotI .verified fe (fuel' + 1)).inferIO d (Expr.fvar idx ty)
                          { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ }) := by
                        show memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
                          (inferBodyIOI .verified (coreKnotI .verified fe fuel') fe) d (Expr.fvar idx ty)
                          { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ })
                        simp [memoInferI, hlt, pure, StateT.pure, Except.pure]
                      have hwh : (coreKnotI .verified fe (fuel' + 1)).whnf d ty
                          { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ }) := by
                        show memoWhnfI fe (whnfBodyI (coreKnotI .verified fe fuel') fe) d ty
                          { s with annotC := mp₁ } = .ok (ty, { s with annotC := mp₁ })
                        simp [memoWhnfI, hstuck, pure, StateT.pure, Except.pure]
                      rw [hinf]; dsimp only [Except.bind]
                      rw [hwh]; dsimp only [Except.bind]
                      rw [hfn]
                      dsimp only [StateT.pure, StateT.bind, pure, bind, Except.pure, Except.bind]
                      rw [hfp]
                      dsimp only [StateT.pure, StateT.bind, StateT.modifyGet, pure, bind,
                        Except.pure, Except.bind]
                      simp only [hnp', ↓reduceIte]
                      rw [reuseProjWith_eq', cstate_with_annotC_with]; rfl
                    · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h; cases h
            | _ => simp at h

private def AnnotMapSeqInv (fe : FEnv .anon) (lps : List LevelParam) (mp : AnnotMp) : Prop :=
  ∀ (k v : Expr .anon), mp.Mem k v →
    v.allLevelParamsDefined lps = true ∧ constsResolveFP fe v = true

private theorem AnnotMapSeqInv.empty (fe : FEnv .anon) (lps : List LevelParam) :
    AnnotMapSeqInv fe lps {} :=
  fun _ _ h => absurd h FlatExprMap.not_mem_empty

private theorem AnnotMapSeqInv.insert {fe : FEnv .anon} {lps : List LevelParam}
    {mp : AnnotMp} {e r : Expr .anon} (h : AnnotMapSeqInv fe lps mp)
    (hLp : r.allLevelParamsDefined lps = true) (hr : constsResolveFP fe r = true) :
    AnnotMapSeqInv fe lps (mp.insert e r) := by
  intro k v hkv
  rcases FlatExprMap.mem_insert hkv with ⟨_, rfl⟩ | hOld
  · exact ⟨hLp, hr⟩
  · exact h k v hOld

private theorem annotPureSeqPisWith_inv {fe : FEnv .anon} {lps : List LevelParam}
    {go : Nat → Expr .anon → AnnotMp → Option (Expr .anon × AnnotMp)}
    (hgoI : ∀ d e mp r mp', go d e mp = some (r, mp') →
      AnnotMapSeqInv fe lps mp → fvarsRes fe e = true → e.allLevelParamsDefined lps = true →
      AnnotMapSeqInv fe lps mp' ∧ r.allLevelParamsDefined lps = true ∧ constsResolveFP fe r = true)
    {d : Nat} :
    ∀ pfuel t k fvs stk mp r mp',
      annotPureSeqPisWith fe lps go d pfuel t k fvs stk mp = some (r, mp') →
      AnnotMapSeqInv fe lps mp → fvarsRes fe t = true → t.allLevelParamsDefined lps = true →
      (∀ v ∈ fvs.toList, v.allLevelParamsDefined lps = true ∧ fvarsRes fe v = true) →
      StkRes fe stk.toList → StkLP lps stk.toList →
      AnnotMapSeqInv fe lps mp' ∧ r.allLevelParamsDefined lps = true ∧ constsResolveFP fe r = true
  | 0, t, k, fvs, stk, mp, r, mp', h, hMp, hFvs, hLp, hArr, hSR, hSL => by
    unfold annotPureSeqPisWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) mp with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁⟩ := p
      rw [hg] at h; dsimp only at h
      obtain ⟨hMp₁, hLpL, hResL⟩ := hgoI _ _ _ _ _ hg hMp
        (fvarsRes_instantiateRev hFvs (fun v hv => (hArr v hv).2))
        (allLP_instantiateRev hLp (fun v hv => (hArr v hv).1))
      cases hpw : typeSortPWF fe leaf' with
      | none => simp [hpw] at h
      | some pw =>
        rw [hpw] at h; dsimp only at h
        split at h
        · next hPwOk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [annotateBindersOutPureFast_eq reuseForallE_eq']
          exact ⟨hMp₁,
            allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
              d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
            constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
              d (some pw) stk.toList (k - 1) _ hSR (constsResolveFP_abstractRangeC hResL)⟩
        · cases h
  | pfuel + 1, t, k, fvs, stk, mp, r, mp', h, hMp, hFvs, hLp, hArr, hSR, hSL => by
    unfold annotPureSeqPisWith at h
    cases t with
    | forallE ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
      simp only [fvarsRes, Bool.and_eq_true] at hFvs
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) mp with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁⟩ := p
        rw [hg] at h; dsimp only at h
        obtain ⟨hMp₁, hLpT, hResT⟩ := hgoI _ _ _ _ _ hg hMp
          (fvarsRes_instantiateRev hFvs.1 (fun v hv => (hArr v hv).2))
          (allLP_instantiateRev hLp.1.1 (fun v hv => (hArr v hv).1))
        have hArr' : ∀ v ∈ (fvs.push (Expr.fvar (d + k) ty')).toList,
            v.allLevelParamsDefined lps = true ∧ fvarsRes fe v = true := by
          intro v hv
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
          rcases hv with hOld | rfl
          · exact hArr v hOld
          · exact ⟨hLpT, hResT⟩
        exact annotPureSeqPisWith_inv hgoI pfuel body (k + 1) _
          (.cons (Expr.forallE ty body mb) ty' mb stk) mp₁ r mp' h
          hMp₁ hFvs.2 hLp.1.2 hArr' ⟨hResT, hSR⟩ ⟨hLpT, hLp.2, hSL⟩
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) mp with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁⟩ := p
        rw [hg] at h; dsimp only at h
        obtain ⟨hMp₁, hLpL, hResL⟩ := hgoI _ _ _ _ _ hg hMp
          (fvarsRes_instantiateRev hFvs (fun v hv => (hArr v hv).2))
          (allLP_instantiateRev hLp (fun v hv => (hArr v hv).1))
        cases hpw : typeSortPWF fe leaf' with
        | none => rw [hpw] at h; cases h
        | some pw =>
          rw [hpw] at h; dsimp only at h
          split at h
          · next hPwOk =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [annotateBindersOutPureFast_eq reuseForallE_eq']
            exact ⟨hMp₁,
              allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
                d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
              constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                d (some pw) stk.toList (k - 1) _ hSR (constsResolveFP_abstractRangeC hResL)⟩
          · cases h

private theorem annotPureSeqLamsWith_inv {fe : FEnv .anon} {lps : List LevelParam}
    {go : Nat → Expr .anon → AnnotMp → Option (Expr .anon × AnnotMp)}
    (hgoI : ∀ d e mp r mp', go d e mp = some (r, mp') →
      AnnotMapSeqInv fe lps mp → fvarsRes fe e = true → e.allLevelParamsDefined lps = true →
      AnnotMapSeqInv fe lps mp' ∧ r.allLevelParamsDefined lps = true ∧ constsResolveFP fe r = true)
    {d : Nat} :
    ∀ pfuel t k fvs stk mp r mp',
      annotPureSeqLamsWith fe lps go d pfuel t k fvs stk mp = some (r, mp') →
      AnnotMapSeqInv fe lps mp → fvarsRes fe t = true → t.allLevelParamsDefined lps = true →
      (∀ v ∈ fvs.toList, v.allLevelParamsDefined lps = true ∧ fvarsRes fe v = true) →
      StkRes fe stk.toList → StkLP lps stk.toList →
      AnnotMapSeqInv fe lps mp' ∧ r.allLevelParamsDefined lps = true ∧ constsResolveFP fe r = true
  | 0, t, k, fvs, stk, mp, r, mp', h, hMp, hFvs, hLp, hArr, hSR, hSL => by
    unfold annotPureSeqLamsWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) mp with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', mp₁⟩ := p
      rw [hg] at h; dsimp only at h
      obtain ⟨hMp₁, hLpL, hResL⟩ := hgoI _ _ _ _ _ hg hMp
        (fvarsRes_instantiateRev hFvs (fun v hv => (hArr v hv).2))
        (allLP_instantiateRev hLp (fun v hv => (hArr v hv).1))
      cases hpw : proofPWF fe leaf' with
      | none => simp [hpw] at h
      | some pw =>
        rw [hpw] at h; dsimp only at h
        split at h
        · next hPwOk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [annotateBindersOutPureFast_eq reuseLam_eq']
          exact ⟨hMp₁,
            allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
              d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
            constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
              d (some pw) stk.toList (k - 1) _ hSR (constsResolveFP_abstractRangeC hResL)⟩
        · cases h
  | pfuel + 1, t, k, fvs, stk, mp, r, mp', h, hMp, hFvs, hLp, hArr, hSR, hSL => by
    unfold annotPureSeqLamsWith at h
    cases t with
    | lam ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
      simp only [fvarsRes, Bool.and_eq_true] at hFvs
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) mp with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', mp₁⟩ := p
        rw [hg] at h; dsimp only at h
        obtain ⟨hMp₁, hLpT, hResT⟩ := hgoI _ _ _ _ _ hg hMp
          (fvarsRes_instantiateRev hFvs.1 (fun v hv => (hArr v hv).2))
          (allLP_instantiateRev hLp.1.1 (fun v hv => (hArr v hv).1))
        have hArr' : ∀ v ∈ (fvs.push (Expr.fvar (d + k) ty')).toList,
            v.allLevelParamsDefined lps = true ∧ fvarsRes fe v = true := by
          intro v hv
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
          rcases hv with hOld | rfl
          · exact hArr v hOld
          · exact ⟨hLpT, hResT⟩
        exact annotPureSeqLamsWith_inv hgoI pfuel body (k + 1) _
          (.cons (Expr.lam ty body mb) ty' mb stk) mp₁ r mp' h
          hMp₁ hFvs.2 hLp.1.2 hArr' ⟨hResT, hSR⟩ ⟨hLpT, hLp.2, hSL⟩
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) mp with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', mp₁⟩ := p
        rw [hg] at h; dsimp only at h
        obtain ⟨hMp₁, hLpL, hResL⟩ := hgoI _ _ _ _ _ hg hMp
          (fvarsRes_instantiateRev hFvs (fun v hv => (hArr v hv).2))
          (allLP_instantiateRev hLp (fun v hv => (hArr v hv).1))
        cases hpw : proofPWF fe leaf' with
        | none => rw [hpw] at h; cases h
        | some pw =>
          rw [hpw] at h; dsimp only at h
          split at h
          · next hPwOk =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [annotateBindersOutPureFast_eq reuseLam_eq']
            exact ⟨hMp₁,
              allLP_annotateBindersOutPure (fun ty b mb h1 h2 h3 => by simp [Expr.allLevelParamsDefined, h1, h2, h3])
                d pw stk.toList (k - 1) _ hPwOk hSL (allLP_abstractRangeC hLpL),
              constsResolveFP_annotateBindersOutPure (fun ty b mb h1 h2 => by simp [constsResolveFP, h1, h2])
                d (some pw) stk.toList (k - 1) _ hSR (constsResolveFP_abstractRangeC hResL)⟩
          · cases h

private theorem annotPureSeq_inv {fe : FEnv .anon} {lps : List LevelParam}
    {natOk strOk : Bool} (hNat : natOk = natLitSupportedF fe) (hStr : strOk = strLitSupportedF fe) :
    ∀ fuel d e mp r mp',
      annotPureSeq fe lps natOk strOk fuel d e mp = some (r, mp') →
      AnnotMapSeqInv fe lps mp → fvarsRes fe e = true → e.allLevelParamsDefined lps = true →
      AnnotMapSeqInv fe lps mp' ∧ r.allLevelParamsDefined lps = true ∧ constsResolveFP fe r = true
  | 0, _, _, _, _, _, h, _, _, _ => nomatch h
  | fuel + 1, d, e, mp, r, mp', h, hMp, hFvs, hLp => by
    have ih := annotPureSeq_inv (fe := fe) (lps := lps) (natOk := natOk) (strOk := strOk) hNat hStr fuel
    unfold annotPureSeq at h
    cases e with
    | bvar _ | sort _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨hMp, hLp, rfl⟩
    | const n _ =>
      dsimp only at h
      cases hf : (fe.find? n).isSome with
      | true =>
        simp only [hf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨hMp, hLp, hf⟩
      | false => simp [hf] at h
    | fvar idx ty =>
      dsimp only at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨hMp, hLp, hFvs⟩
      · cases h
    | lit l =>
      cases l with
      | natVal n =>
        dsimp only at h
        cases hn : natOk with
        | true =>
          simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hn1 : natLitSupportedF fe = true := by rwa [← hNat]
          exact ⟨hMp, hLp, natLitSupportedF_imp_constsResolve hn1 n⟩
        | false => simp [hn] at h
      | strVal s =>
        dsimp only at h
        cases hs : strOk with
        | true =>
          simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hs1 : strLitSupportedF fe = true := by rwa [← hStr]
          exact ⟨hMp, hLp, strLitSupportedF_imp_constsResolve hs1 s⟩
        | false => simp [hs] at h
    | app f a =>
      dsimp only at h
      cases hmem : mp[Expr.app f a]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMp, hLpH, hResH⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
        simp only [fvarsRes, Bool.and_eq_true] at hFvs
        cases hf : annotPureSeq fe lps natOk strOk fuel d f mp with
        | none => rw [hf] at h; cases h
        | some pf =>
          obtain ⟨f', mp₁⟩ := pf
          rw [hf] at h; dsimp only at h
          obtain ⟨hMp₁, hLpF, hResF⟩ := ih _ _ _ _ _ hf hMp hFvs.1 hLp.1
          cases ha : annotPureSeq fe lps natOk strOk fuel d a mp₁ with
          | none => rw [ha] at h; cases h
          | some pa =>
            obtain ⟨a', mp₂⟩ := pa
            rw [ha] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hMp₂, hLpA, hResA⟩ := ih _ _ _ _ _ ha hMp₁ hFvs.2 hLp.2
            rw [reuseAppWith_eq']
            have hLpR : (Expr.app f' a').allLevelParamsDefined lps = true := by
              simp [Expr.allLevelParamsDefined, hLpF, hLpA]
            have hResR : constsResolveFP fe (Expr.app f' a') = true := by
              simp [constsResolveFP, hResF, hResA]
            exact ⟨hMp₂.insert hLpR hResR, hLpR, hResR⟩
    | forallE ty body mb =>
      dsimp only at h
      cases hmem : mp[Expr.forallE ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMp, hLpH, hResH⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
        simp only [fvarsRes, Bool.and_eq_true] at hFvs
        cases hty : annotPureSeq fe lps natOk strOk fuel d ty mp with
        | none => rw [hty] at h; cases h
        | some pty =>
          obtain ⟨ty', mp₁⟩ := pty
          rw [hty] at h; dsimp only at h
          obtain ⟨hMp₁, hLpT, hResT⟩ := ih _ _ _ _ _ hty hMp hFvs.1 hLp.1.1
          cases hpi : annotPureSeqPisWith fe lps (annotPureSeq fe lps natOk strOk fuel) d
              (peelFuelTo true mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
              (.cons (Expr.forallE ty body mb) ty' mb .nil) mp₁ with
          | none => rw [hpi] at h; cases h
          | some ppi =>
            obtain ⟨res, mp₂⟩ := ppi
            rw [hpi] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hArr0 : ∀ v ∈ (#[Expr.fvar d ty'] : Array (Expr .anon)).toList,
                v.allLevelParamsDefined lps = true ∧ fvarsRes fe v = true := by
              intro v hv; simp only [List.mem_singleton] at hv; subst hv
              exact ⟨hLpT, hResT⟩
            obtain ⟨hMp₂, hLpR, hResR⟩ := annotPureSeqPisWith_inv ih _ _ _ _ _ _ _ _ hpi
              hMp₁ hFvs.2 hLp.1.2 hArr0 ⟨hResT, trivial⟩ ⟨hLpT, hLp.2, trivial⟩
            exact ⟨hMp₂.insert hLpR hResR, hLpR, hResR⟩
    | lam ty body mb =>
      dsimp only at h
      cases hmem : mp[Expr.lam ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMp, hLpH, hResH⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hLp
        simp only [fvarsRes, Bool.and_eq_true] at hFvs
        by_cases hbb : (Expr.lam ty body mb).bvarB = 0
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPureSeq fe lps natOk strOk fuel d ty mp with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', mp₁⟩ := pty
            rw [hty] at h; dsimp only at h
            obtain ⟨hMp₁, hLpT, hResT⟩ := ih _ _ _ _ _ hty hMp hFvs.1 hLp.1.1
            cases hlm : annotPureSeqLamsWith fe lps (annotPureSeq fe lps natOk strOk fuel) d
                (peelFuelTo false mp₁ peelFuel body 0) body 1 #[Expr.fvar d ty']
                (.cons (Expr.lam ty body mb) ty' mb .nil) mp₁ with
            | none => rw [hlm] at h; cases h
            | some plm =>
              obtain ⟨res, mp₂⟩ := plm
              rw [hlm] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hArr0 : ∀ v ∈ (#[Expr.fvar d ty'] : Array (Expr .anon)).toList,
                  v.allLevelParamsDefined lps = true ∧ fvarsRes fe v = true := by
                intro v hv; simp only [List.mem_singleton] at hv; subst hv
                exact ⟨hLpT, hResT⟩
              obtain ⟨hMp₂, hLpR, hResR⟩ := annotPureSeqLamsWith_inv ih _ _ _ _ _ _ _ _ hlm
                hMp₁ hFvs.2 hLp.1.2 hArr0 ⟨hResT, trivial⟩ ⟨hLpT, hLp.2, trivial⟩
              exact ⟨hMp₂.insert hLpR hResR, hLpR, hResR⟩
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPureSeq fe lps natOk strOk fuel d ty mp with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', mp₁⟩ := pty
            rw [hty] at h; dsimp only at h
            obtain ⟨hMp₁, hLpT, hResT⟩ := ih _ _ _ _ _ hty hMp hFvs.1 hLp.1.1
            cases hb : annotPureSeq fe lps natOk strOk fuel (d + 1)
                (Expr.instantiate1C body (Expr.fvar d ty') 0) mp₁ with
            | none => rw [hb] at h; cases h
            | some pb =>
              obtain ⟨body', mp₂⟩ := pb
              rw [hb] at h; dsimp only at h
              obtain ⟨hMp₂, hLpB, hResB⟩ := ih _ _ _ _ _ hb hMp₁
                (fvarsRes_instantiate1C hFvs.2 hResT) (allLP_instantiate1C hLp.1.2 hLpT)
              by_cases hpwW : (!pwWritten mb.pw) = true
              · simp only [hpwW, ↓reduceIte] at h
                cases hpw : proofPWF fe body' with
                | none => rw [hpw] at h; cases h
                | some pw =>
                  rw [hpw] at h; dsimp only at h
                  by_cases hPwOk : pw.paramsDefined lps = true
                  · simp only [hPwOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    rw [reuseLam_eq']
                    have hLpR : (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw pw)).allLevelParamsDefined lps = true := by
                      simp [Expr.allLevelParamsDefined, hLpT, allLP_abstract1C hLpB, BinderMeta.withPw_eq, hPwOk]
                    have hResR : constsResolveFP fe (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw pw)) = true := by
                      simp [constsResolveFP, hResT, constsResolveFP_abstract1C hResB]
                    exact ⟨hMp₂.insert hLpR hResR, hLpR, hResR⟩
                  · simp only [hPwOk, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hpwW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                rw [reuseLam_eq']
                have hLpR : (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw mb.pw)).allLevelParamsDefined lps = true := by
                  simp [Expr.allLevelParamsDefined, hLpT, allLP_abstract1C hLpB, BinderMeta.withPw_eq, hLp.2]
                have hResR : constsResolveFP fe (Expr.lam ty' (Expr.abstract1C body' d) (mb.withPw mb.pw)) = true := by
                  simp [constsResolveFP, hResT, constsResolveFP_abstract1C hResB]
                exact ⟨hMp₂.insert hLpR hResR, hLpR, hResR⟩
    | letE ty v b n =>
      dsimp only at h
      cases hmem : mp[Expr.letE ty v b n]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMp, hLpH, hResH⟩
      | none => rw [hmem] at h; cases h
    | proj sn i sub =>
      dsimp only at h
      cases hmem : mp[Expr.proj sn i sub]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hLpH, hResH⟩ := hMp _ _ (FlatExprMap.mem_of_get? hmem)
        exact ⟨hMp, hLpH, hResH⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        cases fuel with
        | zero => simp at h
        | succ fuel' =>
          dsimp only at h
          cases hsub : annotPureSeq fe lps natOk strOk (fuel' + 1) d sub mp with
          | none => rw [hsub] at h; cases h
          | some psub =>
            obtain ⟨e', mp₁⟩ := psub
            rw [hsub] at h; dsimp only at h
            obtain ⟨hMp₁, hLpE, hResE⟩ := ih _ _ _ _ _ hsub hMp hFvs hLp
            cases e' with
            | fvar idx ty =>
              dsimp only at h
              by_cases hlt : idx < d
              · simp only [hlt, ↓reduceIte] at h
                by_cases hst : isStuckIndTy fe sn ty = true
                · simp only [hst, ↓reduceIte] at h
                  cases hfp : fe.findProj? sn i with
                  | none => rw [hfp] at h; cases h
                  | some entry =>
                    rw [hfp] at h; dsimp only at h
                    by_cases hnp : ((Expr.getAppArgsC ty).length == entry.numParams) = true
                    · simp only [hnp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      rw [reuseProjWith_eq']
                      have hTy : constsResolveFP fe ty = true := by
                        simpa [constsResolveFP] using hResE
                      have hResR : constsResolveFP fe (Expr.proj sn i (Expr.fvar idx ty)) = true := by
                        simp [constsResolveFP, isStuckIndTy_find?_isSome hst, hTy]
                      exact ⟨hMp₁.insert hLpE hResR, hLpE, hResR⟩
                    · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hst, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h; cases h
            | _ => cases h

private theorem annotConstantValC_of_pureSeq {fe : FEnv .anon} {natOk strOk : Bool}
    (hNat : natOk = natLitSupportedF fe) (hStr : strOk = strLitSupportedF fe)
    {cv : ConstantVal .anon} {s : CState .anon} {mp mp₁ : AnnotMp} {jty : Expr .anon}
    (hFresh : (fe.find? cv.name).isSome = false)
    (hResB : reservedBasisNames.contains cv.name = false)
    (hProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hBvar : Expr.looseBVarsBounded 0 cv.type = true)
    (hFvar : Expr.hasFvar cv.type = false)
    (hMp : s.annotC = mp)
    (hAnn : annotPureSeq fe cv.levelParams natOk strOk checkFuel 0 cv.type mp = some (jty, mp₁))
    (hLpTy : Expr.allLevelParamsDefinedC cv.levelParams cv.type = true)
    (hLpJ : jty.allLevelParamsDefined cv.levelParams = true)
    (hCR : constsResolveFP fe jty = true) :
    annotConstantValC .verified fe cv s =
      .ok ((⟨cv.name, cv.levelParams, jty⟩, jty), { s with annotC := mp₁ }) := by
  have hLpJ' : Expr.allLevelParamsDefinedC cv.levelParams jty = true := by
    rwa [Expr.allLevelParamsDefinedC_spec]
  have hCR' : constsResolveFC fe jty = true := by
    unfold constsResolveFC; rwa [Expr.resBool_eq]
  unfold annotConstantValC
  simp only [hFresh, hResB, hProj, hNodup, hBvar, hFvar, Bool.false_eq_true, ↓reduceIte,
    bind, StateT.bind, pure, Except.bind]
  rw [annotPureSeq_eq_coreKnotI hNat hStr checkFuel 0 cv.type mp jty mp₁ s hAnn hMp]
  dsimp only [Except.bind]
  simp only [hLpTy, hLpJ', hCR', Bool.and_self, ↓reduceIte, pure, StateT.pure, Except.pure]

private theorem annotValC_of_pureSeq {fe : FEnv .anon} {natOk strOk : Bool}
    (hNat : natOk = natLitSupportedF fe) (hStr : strOk = strLitSupportedF fe)
    {cvA : ConstantVal .anon} {value jv : Expr .anon} {s₁ : CState .anon} {mp₁ mp₂ : AnnotMp}
    (hBvar : Expr.looseBVarsBounded 0 value = true)
    (hFvar : value.hasFvar = false)
    (hMp : s₁.annotC = mp₁)
    (hAnn : annotPureSeq fe cvA.levelParams natOk strOk checkFuel 0 value mp₁ = some (jv, mp₂))
    (hLpV : Expr.allLevelParamsDefinedC cvA.levelParams value = true)
    (hLpJ : jv.allLevelParamsDefined cvA.levelParams = true)
    (hCR : constsResolveFP fe jv = true) :
    annotValC .verified fe cvA value s₁ = .ok (jv, { s₁ with annotC := {} }) := by
  have hLpJ' : Expr.allLevelParamsDefinedC cvA.levelParams jv = true := by
    rwa [Expr.allLevelParamsDefinedC_spec]
  have hCR' : constsResolveFC fe jv = true := by
    unfold constsResolveFC; rwa [Expr.resBool_eq]
  unfold annotValC
  simp only [hBvar, hFvar, hLpV, Bool.false_eq_true, ↓reduceIte,
    bind, StateT.bind, pure, Except.bind]
  rw [annotPureSeq_eq_coreKnotI hNat hStr checkFuel 0 value mp₁ jv mp₂ s₁ hAnn hMp]
  dsimp only [modify, MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind]
  simp only [hLpJ', hCR', ↓reduceIte, pure, StateT.pure, Except.pure]

@[noinline] private def annotValCAnon (fe : @& FEnv .anon) (cvA : ConstantVal .anon)
    (value : Expr .anon) (s : CState .anon) :
    Except (CheckError .anon) (Expr .anon × CState .anon) :=
  annotValC .verified (md := .anon) fe cvA value s

private theorem nextNatOk_eq {fe fe' : FEnv .anon} (hExt : FEnvExt fe fe')
    {natOk : Bool} (hNat : natOk = natLitSupportedF fe) :
    (if natOk then true else natLitSupportedF fe') = natLitSupportedF fe' := by
  cases natOk with
  | true => exact (natLitSupportedF_mono' hExt hNat.symm).symm
  | false => rfl

private theorem nextStrOk_eq {fe fe' : FEnv .anon} (hExt : FEnvExt fe fe')
    {strOk : Bool} (hStr : strOk = strLitSupportedF fe) :
    (if strOk then true else strLitSupportedF fe') = strLitSupportedF fe' := by
  cases strOk with
  | true => exact (strLitSupportedF_mono' hExt hStr.symm).symm
  | false => rfl

private theorem fenvExt_of_push {fe : FEnv .anon} {ci : ConstantInfo .anon}
    (hChain : PushChain Env.empty fe) (hNone : fe.find? ci.name = none) :
    FEnvExt fe (fe.push ci) :=
  FEnvExt.of_pushChain hChain ((PushChain.self hChain.canon).push hNone)

private structure SeqStats where
  thmHit : Nat := 0
  defnHit : Nat := 0
  defnTyHit : Nat := 0
  opaqHit : Nat := 0
  fb : Nat := 0

private structure SeqRangeOut (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (base : Env .anon) (hi : Nat) where
  state : PhaseAState ev ds core hi
  hBase : PushChain base state.fe
  stats : SeqStats

private def stepSeqFallback {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} {base : Env .anon} {i : Nat} (hlt : i < ds.size)
    (st : PhaseAState ev ds core i) (hBase : PushChain base st.fe) (natOk strOk : Bool)
    (hNat : natOk = natLitSupportedF st.fe) (hStr : strOk = strLitSupportedF st.fe) :
    Except (CheckError .anon × Nat)
      (Σ st' : PhaseAState ev ds core (i + 1),
        Σ natOk' : Bool, Σ strOk' : Bool,
          PLift (PushChain base st'.fe ∧
            natOk' = natLitSupportedF st'.fe ∧ strOk' = strLitSupportedF st'.fe)) :=
  match commitStepFallback hlt st (PushChain.self st.hChain.canon) with
  | .error err => .error err
  | .ok out =>
    let fe' := out.state.fe
    let natOk' := if natOk then true else natLitSupportedF fe'
    let strOk' := if strOk then true else strLitSupportedF fe'
    have hExt : FEnvExt st.fe fe' := FEnvExt.of_pushChain st.hChain out.hBase
    .ok ⟨out.state, natOk', strOk',
      ⟨hBase.trans out.hBase, nextNatOk_eq hExt hNat, nextStrOk_eq hExt hStr⟩⟩

/-- Tail-recursive fast single-threaded installer over `ds[k..hi)`, used both for
1T Phase A (`[0, ds.size)`) and for inline execution of tiny waves (`< 32` decls)
with zero worker-pool / overlay / `markPersistent` overhead. -/
private def installSeqRange {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} (hi : Nat) (hHi : hi ≤ ds.size)
    (phaseLog : Bool) (base : Env .anon) :
    (k : Nat) → (hkh : k ≤ hi) →
    (st : PhaseAState ev ds core k) →
    (hBase : PushChain base st.fe) →
    (natOk strOk : Bool) →
    (hNat : natOk = natLitSupportedF st.fe) →
    (hStr : strOk = strLitSupportedF st.fe) →
    (stats : SeqStats) →
    Except (CheckError .anon × Nat) (SeqRangeOut ev ds core base hi)
  | k, hkh, ⟨pos, fe, pend, hRun, hChain⟩, hBase, natOk, strOk, hNat, hStr, stats =>
    if hlt : k < hi then
      have hds : k < ds.size := Nat.lt_of_lt_of_le hlt hHi
      let pd := ds[k]
      let fallback (stCur : PhaseAState ev ds core k)
          (hBaseCur : PushChain base stCur.fe)
          (hNatCur : natOk = natLitSupportedF stCur.fe)
          (hStrCur : strOk = strLitSupportedF stCur.fe) :=
        match stepSeqFallback hds stCur hBaseCur natOk strOk hNatCur hStrCur with
        | .error err => .error err
        | .ok ⟨st', natOk', strOk', ⟨hB', hN', hS'⟩⟩ =>
          let stats' := if phaseLog then { stats with fb := stats.fb + 1 } else stats
          installSeqRange hi hHi phaseLog base (k + 1) hlt st' hB' natOk' strOk' hN' hS' stats'
      match hanc : pd.anchorMismatch? with
      | some _ => fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
      | none =>
        match hpd : pd with
        | .thmDecl cv value =>
          if hResB : reservedBasisNames.contains cv.name = false then
            if hProj : cv.name.isProjFnShape = false then
              if hNodup : LevelParam.nodup cv.levelParams = true then
                if hBvar : Expr.looseBVarsBounded 0 cv.type = true then
                  if hFvar : Expr.hasFvar cv.type = false then
                    if hLp : Expr.allLevelParamsDefinedC cv.levelParams cv.type = true then
                      match hAnn : annotPureSeq fe cv.levelParams natOk strOk checkFuel 0 cv.type {} with
                      | none => fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                      | some (jty, mp₁) =>
                        let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                        let vis := fe.visibleBelow
                        have hPFSpec := pushIfFreshAnon_spec hChain.canon (.thmInfo cvA value)
                        match hPF : pushIfFreshAnon fe (.thmInfo cvA value) with
                        | (false, fe') =>
                          have hPF1 : (pushIfFreshAnon fe (.thmInfo cvA value)).1 = false := by rw [hPF]
                          have hFresh : (fe.find? cv.name).isSome = false := by
                            have := hPFSpec.1; rw [hPF1] at this; exact this.symm
                          have hFe'Eq : fe' = fe.push (.thmInfo cvA value) := by
                            have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
                          have hNone : fe.find? cv.name = none :=
                            Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
                          let pend' := pend.push ⟨⟨.thm, cvA, value⟩, pos, vis⟩
                          have hStepCore : ∃ s₁, s₁.core = core ∧
                              annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                                .ok ((pos + 1, fe', pend'), s₁) := by
                            have hLpP : cv.type.allLevelParamsDefined cv.levelParams = true := by
                              rwa [← Expr.allLevelParamsDefinedC_spec]
                            obtain ⟨_, hLpJ, hResJ⟩ := annotPureSeq_inv hNat hStr checkFuel 0 cv.type
                              {} jty mp₁ hAnn (AnnotMapSeqInv.empty fe cv.levelParams)
                              (fvarsRes_of_hasFvar_false fe cv.type hFvar) hLpP
                            refine ⟨{ core := core, annotC := mp₁ }, rfl, ?_⟩
                            change annotDeclStep .verified ev (pos, fe, pend) pd { core } = _
                            unfold annotDeclStep; rw [hpd, hanc]; dsimp only; unfold annotStepC
                            dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                              CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                            rw [annotConstantValC_of_pureSeq hNat hStr hFresh hResB hProj hNodup
                              hBvar hFvar rfl hAnn hLp hLpJ hResJ]
                            rw [hFe'Eq]
                          have hRun' := installRun_snoc_core hds hRun hStepCore
                          have hExt : FEnvExt fe fe' := hFe'Eq ▸ fenvExt_of_push hChain hNone
                          let st' : PhaseAState ev ds core (k + 1) :=
                            ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
                          let natOk' := if natOk then true else natLitSupportedF fe'
                          let strOk' := if strOk then true else strLitSupportedF fe'
                          let stats' := if phaseLog then { stats with thmHit := stats.thmHit + 1 } else stats
                          installSeqRange hi hHi phaseLog base (k + 1) hlt st'
                            (hFe'Eq ▸ hBase.push hNone : PushChain base fe') natOk' strOk'
                            (nextNatOk_eq hExt hNat) (nextStrOk_eq hExt hStr) stats'
                        | (true, feSame) =>
                          have hPF1 : (pushIfFreshAnon fe (.thmInfo cvA value)).1 = true := by rw [hPF]
                          have hFeSame : feSame = fe := by
                            have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
                          fallback ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
                            (hFeSame ▸ hBase) (hFeSame ▸ hNat) (hFeSame ▸ hStr)
                    else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                  else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
              else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
            else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
          else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
        | .defnDecl cv value hint =>
          if hNatOp : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = false then
            if hResB : reservedBasisNames.contains cv.name = false then
              if hProj : cv.name.isProjFnShape = false then
                if hNodup : LevelParam.nodup cv.levelParams = true then
                  if hBvar : Expr.looseBVarsBounded 0 cv.type = true then
                    if hFvar : Expr.hasFvar cv.type = false then
                      if hLp : Expr.allLevelParamsDefinedC cv.levelParams cv.type = true then
                        match hAnn : annotPureSeq fe cv.levelParams natOk strOk checkFuel 0 cv.type {} with
                        | none => fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                        | some (jty, mp₁) =>
                          let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                          if hVBvar : Expr.looseBVarsBounded 0 value = true then
                            if hVFvar : value.hasFvar = false then
                              if hVLp : Expr.allLevelParamsDefinedC cvA.levelParams value = true then
                                match hVAnn : annotPureSeq fe cvA.levelParams natOk strOk checkFuel 0 value mp₁ with
                                | some (jv, mp₂) =>
                                  let vis := fe.visibleBelow
                                  have hPFSpec := pushIfFreshAnon_spec hChain.canon (.defnInfo cvA jv hint)
                                  match hPF : pushIfFreshAnon fe (.defnInfo cvA jv hint) with
                                  | (false, fe') =>
                                    have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = false := by rw [hPF]
                                    have hFresh : (fe.find? cv.name).isSome = false := by
                                      have := hPFSpec.1; rw [hPF1] at this; exact this.symm
                                    have hFe'Eq : fe' = fe.push (.defnInfo cvA jv hint) := by
                                      have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
                                    have hNone : fe.find? cv.name = none :=
                                      Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
                                    let pend' := pend.push ⟨⟨.defn, cvA, jv⟩, pos, vis⟩
                                    have hStepCore : ∃ s₁, s₁.core = core ∧
                                        annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                                          .ok ((pos + 1, fe', pend'), s₁) := by
                                      have hLpP : cv.type.allLevelParamsDefined cv.levelParams = true := by
                                        rwa [← Expr.allLevelParamsDefinedC_spec]
                                      have hVLpP : value.allLevelParamsDefined cvA.levelParams = true := by
                                        rwa [← Expr.allLevelParamsDefinedC_spec]
                                      obtain ⟨hMp₁, hLpJ, hResJ⟩ := annotPureSeq_inv hNat hStr checkFuel 0 cv.type
                                        {} jty mp₁ hAnn (AnnotMapSeqInv.empty fe cv.levelParams)
                                        (fvarsRes_of_hasFvar_false fe cv.type hFvar) hLpP
                                      obtain ⟨_, hLpJV, hResJV⟩ := annotPureSeq_inv hNat hStr checkFuel 0 value
                                        mp₁ jv mp₂ hVAnn hMp₁
                                        (fvarsRes_of_hasFvar_false fe value hVFvar) hVLpP
                                      refine ⟨{ core := core, annotC := {} }, rfl, ?_⟩
                                      change annotDeclStep .verified ev (pos, fe, pend) pd { core } = _
                                      unfold annotDeclStep; rw [hpd, hanc]; dsimp only; unfold annotStepC
                                      simp only [hNatOp, Bool.false_eq_true, ↓reduceIte]
                                      unfold annotValueC
                                      dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                                        CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                                      rw [annotConstantValC_of_pureSeq hNat hStr hFresh hResB hProj hNodup
                                        hBvar hFvar rfl hAnn hLp hLpJ hResJ]
                                      dsimp only [Except.bind]
                                      rw [annotValC_of_pureSeq hNat hStr hVBvar hVFvar rfl hVAnn hVLp hLpJV hResJV]
                                      rw [hFe'Eq]
                                    have hRun' := installRun_snoc_core hds hRun hStepCore
                                    have hExt : FEnvExt fe fe' := hFe'Eq ▸ fenvExt_of_push hChain hNone
                                    let st' : PhaseAState ev ds core (k + 1) :=
                                      ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
                                    let natOk' := if natOk then true else natLitSupportedF fe'
                                    let strOk' := if strOk then true else strLitSupportedF fe'
                                    let stats' := if phaseLog then { stats with defnHit := stats.defnHit + 1 } else stats
                                    installSeqRange hi hHi phaseLog base (k + 1) hlt st'
                                      (hFe'Eq ▸ hBase.push hNone : PushChain base fe') natOk' strOk'
                                      (nextNatOk_eq hExt hNat) (nextStrOk_eq hExt hStr) stats'
                                  | (true, feSame) =>
                                    have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = true := by rw [hPF]
                                    have hFeSame : feSame = fe := by
                                      have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
                                    fallback ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
                                      (hFeSame ▸ hBase) (hFeSame ▸ hNat) (hFeSame ▸ hStr)
                                | none =>
                                  match hValRun : annotValCAnon fe cvA value { core := core, annotC := mp₁ } with
                                  | .error _ => fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                                  | .ok (jv, s₂) =>
                                    if hCore₂ : s₂.core = core then
                                      let vis := fe.visibleBelow
                                      have hPFSpec := pushIfFreshAnon_spec hChain.canon (.defnInfo cvA jv hint)
                                      match hPF : pushIfFreshAnon fe (.defnInfo cvA jv hint) with
                                      | (false, fe') =>
                                        have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = false := by rw [hPF]
                                        have hFresh : (fe.find? cv.name).isSome = false := by
                                          have := hPFSpec.1; rw [hPF1] at this; exact this.symm
                                        have hFe'Eq : fe' = fe.push (.defnInfo cvA jv hint) := by
                                          have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
                                        have hNone : fe.find? cv.name = none :=
                                          Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
                                        let pend' := pend.push ⟨⟨.defn, cvA, jv⟩, pos, vis⟩
                                        have hStepCore : ∃ s₁, s₁.core = core ∧
                                            annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                                              .ok ((pos + 1, fe', pend'), s₁) := by
                                          have hLpP : cv.type.allLevelParamsDefined cv.levelParams = true := by
                                            rwa [← Expr.allLevelParamsDefinedC_spec]
                                          obtain ⟨_, hLpJ, hResJ⟩ := annotPureSeq_inv hNat hStr checkFuel 0 cv.type
                                            {} jty mp₁ hAnn (AnnotMapSeqInv.empty fe cv.levelParams)
                                            (fvarsRes_of_hasFvar_false fe cv.type hFvar) hLpP
                                          have hValRun' : annotValC .verified fe cvA value { core := core, annotC := mp₁ } =
                                              .ok (jv, s₂) := hValRun
                                          refine ⟨s₂, hCore₂, ?_⟩
                                          change annotDeclStep .verified ev (pos, fe, pend) pd { core } = _
                                          unfold annotDeclStep; rw [hpd, hanc]; dsimp only; unfold annotStepC
                                          simp only [hNatOp, Bool.false_eq_true, ↓reduceIte]
                                          unfold annotValueC
                                          dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                                            CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                                          rw [annotConstantValC_of_pureSeq hNat hStr hFresh hResB hProj hNodup
                                            hBvar hFvar rfl hAnn hLp hLpJ hResJ]
                                          dsimp only [Except.bind]
                                          rw [hValRun']
                                          rw [hFe'Eq]
                                        have hRun' := installRun_snoc_core hds hRun hStepCore
                                        have hExt : FEnvExt fe fe' := hFe'Eq ▸ fenvExt_of_push hChain hNone
                                        let st' : PhaseAState ev ds core (k + 1) :=
                                          ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
                                        let natOk' := if natOk then true else natLitSupportedF fe'
                                        let strOk' := if strOk then true else strLitSupportedF fe'
                                        let stats' := if phaseLog then { stats with defnTyHit := stats.defnTyHit + 1 } else stats
                                        installSeqRange hi hHi phaseLog base (k + 1) hlt st'
                                          (hFe'Eq ▸ hBase.push hNone : PushChain base fe') natOk' strOk'
                                          (nextNatOk_eq hExt hNat) (nextStrOk_eq hExt hStr) stats'
                                      | (true, feSame) =>
                                        have hPF1 : (pushIfFreshAnon fe (.defnInfo cvA jv hint)).1 = true := by rw [hPF]
                                        have hFeSame : feSame = fe := by
                                          have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
                                        fallback ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
                                          (hFeSame ▸ hBase) (hFeSame ▸ hNat) (hFeSame ▸ hStr)
                                    else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                              else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                            else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                          else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                      else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                    else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                  else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
              else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
            else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
          else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
        | .opaqueDecl cv value =>
          if hCt : cv.name.isCompilerTrustOpaque = false then
            if hResB : reservedBasisNames.contains cv.name = false then
              if hProj : cv.name.isProjFnShape = false then
                if hNodup : LevelParam.nodup cv.levelParams = true then
                  if hBvar : Expr.looseBVarsBounded 0 cv.type = true then
                    if hFvar : Expr.hasFvar cv.type = false then
                      if hLp : Expr.allLevelParamsDefinedC cv.levelParams cv.type = true then
                        match hAnn : annotPureSeq fe cv.levelParams natOk strOk checkFuel 0 cv.type {} with
                        | none => fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                        | some (jty, mp₁) =>
                          let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                          if hVBvar : Expr.looseBVarsBounded 0 value = true then
                            if hVFvar : value.hasFvar = false then
                              if hVLp : Expr.allLevelParamsDefinedC cvA.levelParams value = true then
                                match hVAnn : annotPureSeq fe cvA.levelParams natOk strOk checkFuel 0 value mp₁ with
                                | some (jv, mp₂) =>
                                  let vis := fe.visibleBelow
                                  have hPFSpec := pushIfFreshAnon_spec hChain.canon (.axiomInfo cvA)
                                  match hPF : pushIfFreshAnon fe (.axiomInfo cvA) with
                                  | (false, fe') =>
                                    have hPF1 : (pushIfFreshAnon fe (.axiomInfo cvA)).1 = false := by rw [hPF]
                                    have hFresh : (fe.find? cv.name).isSome = false := by
                                      have := hPFSpec.1; rw [hPF1] at this; exact this.symm
                                    have hFe'Eq : fe' = fe.push (.axiomInfo cvA) := by
                                      have := hPFSpec.2.1 hPF1; rw [hPF] at this; exact this
                                    have hNone : fe.find? cv.name = none :=
                                      Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
                                    let pend' := pend.push ⟨⟨.opaque, cvA, jv⟩, pos, vis⟩
                                    have hStepCore : ∃ s₁, s₁.core = core ∧
                                        annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                                          .ok ((pos + 1, fe', pend'), s₁) := by
                                      have hLpP : cv.type.allLevelParamsDefined cv.levelParams = true := by
                                        rwa [← Expr.allLevelParamsDefinedC_spec]
                                      have hVLpP : value.allLevelParamsDefined cvA.levelParams = true := by
                                        rwa [← Expr.allLevelParamsDefinedC_spec]
                                      obtain ⟨hMp₁, hLpJ, hResJ⟩ := annotPureSeq_inv hNat hStr checkFuel 0 cv.type
                                        {} jty mp₁ hAnn (AnnotMapSeqInv.empty fe cv.levelParams)
                                        (fvarsRes_of_hasFvar_false fe cv.type hFvar) hLpP
                                      obtain ⟨_, hLpJV, hResJV⟩ := annotPureSeq_inv hNat hStr checkFuel 0 value
                                        mp₁ jv mp₂ hVAnn hMp₁
                                        (fvarsRes_of_hasFvar_false fe value hVFvar) hVLpP
                                      refine ⟨{ core := core, annotC := {} }, rfl, ?_⟩
                                      change annotDeclStep .verified ev (pos, fe, pend) pd { core } = _
                                      unfold annotDeclStep; rw [hpd, hanc]; dsimp only; unfold annotStepC
                                      simp only [hCt, Bool.false_eq_true, ↓reduceIte]
                                      unfold annotValueC
                                      dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                                        CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                                      rw [annotConstantValC_of_pureSeq hNat hStr hFresh hResB hProj hNodup
                                        hBvar hFvar rfl hAnn hLp hLpJ hResJ]
                                      dsimp only [Except.bind]
                                      rw [annotValC_of_pureSeq hNat hStr hVBvar hVFvar rfl hVAnn hVLp hLpJV hResJV]
                                      rw [hFe'Eq]
                                    have hRun' := installRun_snoc_core hds hRun hStepCore
                                    have hExt : FEnvExt fe fe' := hFe'Eq ▸ fenvExt_of_push hChain hNone
                                    let st' : PhaseAState ev ds core (k + 1) :=
                                      ⟨pos + 1, fe', pend', hRun', hFe'Eq ▸ hChain.push hNone⟩
                                    let natOk' := if natOk then true else natLitSupportedF fe'
                                    let strOk' := if strOk then true else strLitSupportedF fe'
                                    let stats' := if phaseLog then { stats with opaqHit := stats.opaqHit + 1 } else stats
                                    installSeqRange hi hHi phaseLog base (k + 1) hlt st'
                                      (hFe'Eq ▸ hBase.push hNone : PushChain base fe') natOk' strOk'
                                      (nextNatOk_eq hExt hNat) (nextStrOk_eq hExt hStr) stats'
                                  | (true, feSame) =>
                                    have hPF1 : (pushIfFreshAnon fe (.axiomInfo cvA)).1 = true := by rw [hPF]
                                    have hFeSame : feSame = fe := by
                                      have := hPFSpec.2.2 hPF1; rw [hPF] at this; exact this
                                    fallback ⟨pos, feSame, pend, hFeSame ▸ hRun, hFeSame ▸ hChain⟩
                                      (hFeSame ▸ hBase) (hFeSame ▸ hNat) (hFeSame ▸ hStr)
                                | none => fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                              else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                            else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                          else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                      else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                    else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                  else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
                else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
              else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
            else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
          else fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
        | _ => fallback ⟨pos, fe, pend, hRun, hChain⟩ hBase hNat hStr
    else
      have hEq : k = hi := by omega
      .ok (hEq ▸ SeqRangeOut.mk ⟨pos, fe, pend, hRun, hChain⟩ hBase stats)
termination_by k => hi - k

private def installSeqLoop (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (phaseLog : Bool) (initSt : PhaseAState ev ds core 0) :
    Except (CheckError .anon × Nat) (InstalledPar ev ds.toList core × SeqStats) :=
  match installSeqRange ds.size (Nat.le_refl _) phaseLog initSt.fe.env 0 (Nat.zero_le _)
      initSt (PushChain.self initSt.hChain.canon)
      (natLitSupportedF initSt.fe) (strLitSupportedF initSt.fe) rfl rfl {} with
  | .error err => .error err
  | .ok out =>
    have hfull : ds.toList.take ds.size = ds.toList :=
      List.take_of_length_le (by simp)
    have hRun : ∃ n s, InstallRun .verified ev ds.toList
        (0, mkFEnv Env.empty, #[]) { core } (n, out.state.fe, out.state.pend) s := by
      rcases out.state.hRun with ⟨s, _, hR⟩
      exact ⟨out.state.pos, s, hfull ▸ hR⟩
    .ok (⟨⟨out.state.fe, out.state.pend, hRun⟩, out.state.hChain.canon,
          out.state.hChain.2.2 List.nodup_nil⟩, out.stats)

private structure WaveSnap {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} {i : Nat} (st : PhaseAState ev ds core i) where
  feView : FEnv .anon
  feOvNext : FEnv .anon
  visOvNext : Nat
  baseVisNext : Nat
  hEq : IdxEquiv st.fe feView
  hOvNext : OvInv feOvNext visOvNext st.fe
  flattened : Bool

/-- Advance cursor `wIdx` in `waveEnds` past any entry `≤ i`. -/
private def advanceWaveIdx (waveEnds : @& Array Nat) (i : Nat) : Nat → Nat
  | wIdx =>
    if h : wIdx < waveEnds.size then
      if waveEnds[wIdx] ≤ i then advanceWaveIdx waveEnds i (wIdx + 1)
      else wIdx
    else wIdx
termination_by wIdx => waveEnds.size - wIdx

/-- O(1) wave boundary picker: uses precomputed `hLevel` boundaries `waveEnds`
from `CheckOrder.topoLevelOrderWithWaves` when non-empty (zero `Kernel.Expr`
walk!), falling back to the adaptive macro-wave schedule (`256 / 1024 / 2048 / 8192`)
when `waveEnds` is empty. -/
private def pickWinEnd (dsSize visBelow i : Nat) (hlt : i < dsSize)
    (waveEnds : @& Array Nat) (wIdx : Nat) :
    { w : Nat // i < w ∧ w ≤ dsSize } × Nat :=
  if waveEnds.isEmpty then
    let winSize :=
      if visBelow < 1024 then 256
      else if visBelow < 4096 then 1024
      else if visBelow < 12288 then 2048
      else 8192
    have hPos : 0 < winSize := by
      dsimp only [winSize]; split
      · omega
      · split
        · omega
        · split <;> omega
    (⟨min dsSize (i + winSize), by omega, Nat.min_le_left _ _⟩, wIdx)
  else
    let wIdx' := advanceWaveIdx waveEnds i wIdx
    if h : wIdx' < waveEnds.size then
      let cand := min dsSize waveEnds[wIdx']
      if hgt : i < cand then
        (⟨cand, hgt, Nat.min_le_left _ _⟩, wIdx' + 1)
      else
        (⟨dsSize, hlt, Nat.le_refl _⟩, waveEnds.size)
    else
      (⟨dsSize, hlt, Nat.le_refl _⟩, waveEnds.size)

/-- Decide in O(min(48, hi-lo)) whether a small wave `[lo, hi)` should run
inline on the main thread via `installSeqRange` (zero `ovMark`, zero `WinHints`,
zero `pool.dispatch` barrier):
- `len ≤ 1`: always inline (1 decl cannot benefit from parallelism).
- `2 ≤ len < 16`: inline unless the wave has `≥ 2` heavy items (`.indDecl` or
  `natDivModNames`), ensuring e.g. `Nat.div`/`Nat.mod` or multiple inductives
  always run in parallel.
- `16 ≤ len < 48`: inline only when purely soft (`0` `.indDecl`/`natDivModNames`
  and `≤ 4` `.defnDecl`/`.opaqueDecl`s).
- `len ≥ 48`: always parallel. -/
private def isTinySoftWave (ds : @& Array (Declaration .anon)) (lo hi : Nat) : Bool :=
  let len := hi - lo
  if len ≤ 1 then true
  else if len ≥ 48 then false
  else Id.run do
    let mut heavy : Nat := 0
    let mut defns : Nat := 0
    for k in [lo:hi] do
      if hk : k < ds.size then
        match ds[k] with
        | .indDecl .. =>
          heavy := heavy + 1
          if heavy ≥ 2 then return false
        | .defnDecl cv _ _ =>
          if natDivModNames.contains cv.name then
            heavy := heavy + 1
            if heavy ≥ 2 then return false
          defns := defns + 1
        | .opaqueDecl .. =>
          defns := defns + 1
        | _ => pure ()
    if len < 16 then heavy == 0 || (heavy == 1 && defns ≤ 2)
    else heavy == 0 && defns ≤ 4

private def installWavesIO (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (pool : WorkerPool) (persist : Bool) (phaseLog : Bool)
    (waveEnds : Array Nat) :
    (i : Nat) → (hi : i ≤ ds.size) →
    (st : PhaseAState ev ds core i) →
    (feOv : FEnv .anon) → (visOv baseVis wIdx : Nat) →
    (hOv : OvInv feOv visOv st.fe) →
    (stats : WaveStats) →
    IO (Except (CheckError .anon × Nat) (InstalledPar ev ds.toList core × WaveStats))
  | i, hi, st, feOv, visOv, baseVis, wIdx, hOv, stats => do
    if hlt : i < ds.size then
      let (⟨winEnd, hGt, hEnd⟩, wIdxNext) :=
        pickWinEnd ds.size st.fe.visibleBelow i hlt waveEnds wIdx
      let winLen := winEnd - i
      -- Inline tiny or pure-soft small waves directly on the main thread using
      -- `installSeqRange` (ZERO overlay catch-up, ZERO `markPersistent`,
      -- ZERO `WinHints`, ZERO worker-pool barrier overhead!).
      if isTinySoftWave ds i winEnd then
        let tIn0 ← if phaseLog then IO.monoNanosNow else pure 0
        match installSeqRange winEnd hEnd false st.fe.env i (Nat.le_of_lt hGt) st
            (PushChain.self st.hChain.canon)
            (natLitSupportedF st.fe) (strLitSupportedF st.fe) rfl rfl {} with
        | .error err => return .error err
        | .ok out =>
          let tIn1 ← if phaseLog then IO.monoNanosNow else pure 0
          let stats' := if phaseLog then
            { stats with
              inlineWaves := stats.inlineWaves + 1
              inlineDecls := stats.inlineDecls + winLen
              inlineNs := stats.inlineNs + (tIn1 - tIn0) }
            else stats
          installWavesIO ev ds core pool persist phaseLog waveEnds winEnd hEnd out.state
            feOv visOv baseVis wIdxNext (hOv.of_pushChain out.hBase) stats'
      else
        let natLitSnap := natLitSupportedF st.fe
        let strLitSnap := strLitSupportedF st.fe
        let tMP0 ← if phaseLog then IO.monoNanosNow else pure 0
        -- Overlap `WinHints` construction + `markPersistentAny` (reads only already-persistent
        -- `ds`) with `snap` (`markPersistentAny feView` / overlay catch-up):
        -- - `winLen ≥ 2048`: 2-way parallel split (`buildThmsPart` + `buildSigsPart`) running
        --   concurrently with `snap` (3 cores active simultaneously!).
        -- - `64 ≤ winLen < 2048`: single background task overlapped with `snap`.
        let whSplitTasks? ← if winLen ≥ 2048 then do
            let tThms ← IO.asTask (prio := .default) do
              let (thms, thmIdxs) := WinHints.buildThmsPart ds i winEnd
              if persist then
                markPersistentAny thms
              pure (thms, thmIdxs)
            let tSigs ← IO.asTask (prio := .default) do
              let (sigs, indParams, indIdxs, defnIdxs) := WinHints.buildSigsPart ds i winEnd
              if persist then
                markPersistentAny sigs
                markPersistentAny indParams
              pure (sigs, indParams, indIdxs, defnIdxs)
            pure (Sum.inl (tThms, tSigs))
          else if winLen ≥ 64 then do
            let t ← IO.asTask (prio := .default) do
              let res := WinHints.ofWindowWithBuckets ds i winEnd
              if persist then
                markPersistentAny res.1
              pure res
            pure (Sum.inr (some t))
          else pure (Sum.inr none)
        let doFlatten := feOv.overlay.isNone ||
          st.fe.visibleBelow - baseVis ≥ 12288 ||
          st.fe.visibleBelow - visOv ≥ 6144
        let snap : WaveSnap st ←
          if doFlatten then do
            let feView : FEnv .anon := { st.fe with env := Env.empty }
            if persist then
              markPersistentAny feView
            let feOvNext : FEnv .anon :=
              { feView with overlay := some (Std.HashMap.emptyWithCapacity 2048) }
            have hEq : IdxEquiv st.fe feView := ⟨rfl, fun _ => rfl⟩
            have hovNone : st.fe.overlay = none := by rw [st.hChain.canon]; rfl
            have hOvNext : OvInv feOvNext st.fe.visibleBelow st.fe :=
              ⟨st.fe, st.hChain, PushChain.self st.hChain.canon, rfl,
                IdxEquiv.withEmptyOverlay hovNone 2048⟩
            pure ⟨feView, feOvNext, st.fe.visibleBelow, st.fe.visibleBelow, hEq, hOvNext, true⟩
          else do
            let added := (newConstsCAt visOv st.fe).reverse
            let feView : FEnv .anon := { pushAllAnon added feOv with env := Env.empty }
            have hEq : IdxEquiv st.fe feView := hOv.catchUp
            if persist then
              markPersistentAny feView
            have hOvNext : OvInv feView st.fe.visibleBelow st.fe :=
              ⟨st.fe, st.hChain, PushChain.self st.hChain.canon, rfl, hEq⟩
            pure ⟨feView, feView, st.fe.visibleBelow, baseVis, hEq, hOvNext, false⟩
        let feView := snap.feView
        let tWh0 ← if phaseLog then IO.monoNanosNow else pure 0
        let (wh, indIdxs, defnIdxs, thmIdxs) ← match whSplitTasks? with
          | Sum.inl (tThms, tSigs) => do
            let (thms, thmIdxs) ← IO.ofExcept (← IO.wait tThms)
            let (sigs, indParams, indIdxs, defnIdxs) ← IO.ofExcept (← IO.wait tSigs)
            let wh : WinHints := { thms, sigs, indParams }
            if persist then
              markPersistentAny wh
            pure (wh, indIdxs, defnIdxs, thmIdxs)
          | Sum.inr (some t) => IO.ofExcept (← IO.wait t)
          | Sum.inr none => do
            let res := WinHints.ofWindowWithBuckets ds i winEnd
            if persist then
              markPersistentAny res.1
            pure res
        let numW := pool.slots.size
        let workUnits := indIdxs.size + defnIdxs.size + (thmIdxs.size + 15) / 16
        let activeW := Nat.min numW (Nat.max 1 workUnits)
        let tPar0 ← if phaseLog then IO.monoNanosNow else pure 0
        let indRef ← IO.mkRef 0
        let defnRef ← IO.mkRef 0
        let thmRef ← IO.mkRef 0
        let mut resRefs : Array (IO.Ref (Array (Σ idx : Fin ds.size, PreAnnotEntry ev feView core ds[idx]))) :=
          Array.emptyWithCapacity activeW
        for _ in [0:activeW] do
          resRefs := resRefs.push (← IO.mkRef #[])
        let indFuel := indIdxs.size + 2
        let defnChunk := if defnIdxs.size ≤ 256 then 1 else 2
        let defnFuel := defnIdxs.size / defnChunk + 2
        let thmFuel := thmIdxs.size / 16 + 2
        have hNatView : natLitSnap = natLitSupportedF feView :=
          natLitSupportedF_congr snap.hEq.find?
        have hStrView : strLitSnap = strLitSupportedF feView :=
          strLitSupportedF_congr snap.hEq.find?
        pool.dispatchN activeW fun w => do
          if hw : w < resRefs.size then
            let acc ← drainIdxBucket ev feView wh core natLitSnap strLitSnap hNatView hStrView
              ds indIdxs 1 indRef persist indFuel #[]
            let acc ← drainIdxBucket ev feView wh core natLitSnap strLitSnap hNatView hStrView
              ds defnIdxs defnChunk defnRef persist defnFuel acc
            let acc ← drainIdxBucket ev feView wh core natLitSnap strLitSnap hNatView hStrView
              ds thmIdxs 16 thmRef persist thmFuel acc
            resRefs[w].set acc
        let mut winArr : { a : Array (Option (Σ idx : Fin ds.size, PreAnnotEntry ev feView core ds[idx])) // a.size = winLen } :=
          ⟨Array.replicate winLen none, Array.size_replicate⟩
        for r in resRefs do
          let arr ← r.modifyGet fun x => (x, #[])
          for item in arr do
            let k := item.1.val
            if hge : i ≤ k then
              if hlt' : k < winEnd then
                winArr := ⟨winArr.1.set (k - i) (some item) (by rw [winArr.2]; omega),
                           by rw [Array.size_set, winArr.2]⟩
        have hReach0 : LayerReach ev core feView natLitSnap strLitSnap st.pos st.fe st.pend :=
          LayerReach.atState st snap.hEq
        let tCom0 ← if phaseLog then IO.monoNanosNow else pure 0
        match ← commitWindow feView natLitSnap strLitSnap i winEnd hEnd winArr phaseLog
            snap.feOvNext snap.visOvNext i (Nat.le_refl _) (Nat.le_of_lt hGt)
            st hReach0 snap.hOvNext stats with
        | .error err => return .error err
        | .ok out =>
          let tCom1 ← if phaseLog then IO.monoNanosNow else pure 0
          let stats' := if phaseLog then
            let mpDt := tWh0 - tMP0
            let whDt := tPar0 - tWh0
            { out.stats with
              markPFeNs := out.stats.markPFeNs + (if snap.flattened then mpDt else 0)
              ovMarkNs := out.stats.ovMarkNs + (if snap.flattened then 0 else mpDt)
              whNs := out.stats.whNs + whDt
              flattens := out.stats.flattens + (if snap.flattened then 1 else 0)
              parNs := out.stats.parNs + (tCom0 - tPar0)
              commitNs := out.stats.commitNs + (tCom1 - tCom0)
              windows := out.stats.windows + 1 }
            else out.stats
          installWavesIO ev ds core pool persist phaseLog waveEnds winEnd hEnd out.state
            snap.feOvNext snap.visOvNext snap.baseVisNext wIdxNext out.hOv stats'
    else
      have hfull : ds.toList.take i = ds.toList :=
        List.take_of_length_le (by simp; omega)
      have hRun : ∃ n s, InstallRun .verified ev ds.toList
          (0, mkFEnv Env.empty, #[]) { core } (n, st.fe, st.pend) s := by
        rcases st.hRun with ⟨s, _, hR⟩
        exact ⟨st.pos, s, hfull ▸ hR⟩
      return .ok (⟨⟨st.fe, st.pend, hRun⟩, st.hChain.canon, st.hChain.2.2 List.nodup_nil⟩, stats)
termination_by i => ds.size - i
decreasing_by
  all_goals exact Nat.sub_lt_sub_left hlt hGt

/-- Wave-parallel Phase A installer: runs `installWavesIO` on a persistent pool of
`workers` dedicated threads (spawned once for all windows) when `workers > 1` and
`ds.size > 256`, otherwise runs tight sequential `installSeqLoop`. Optional
`waveEnds` supplies exact O(1) `hLevel` wave boundaries from
`CheckOrder.topoLevelOrderWithWaves`; when empty, uses the adaptive macro-wave
schedule (`256 / 1024 / 2048 / 8192`). -/
def installParIO (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (workers : Nat) (persist : Bool) (phaseLog : Bool := false)
    (waveEnds : Array Nat := #[]) :
    IO (Except (CheckError .anon × Nat) (InstalledPar ev ds.toList core)) := do
  let initSt : PhaseAState ev ds core 0 := {
    pos := 0
    fe := mkFEnv Env.empty
    pend := Array.emptyWithCapacity ds.size
    hRun := ⟨{ core }, rfl, .nil _ _⟩
    hChain := PushChain.refl Env.empty
  }
  let t0 ← IO.monoMsNow
  if workers ≤ 1 || ds.size ≤ 256 then
    match installSeqLoop ev ds core phaseLog initSt with
    | .error err => return .error err
    | .ok (res, s) =>
      if phaseLog then
        IO.eprintln s!"[whole-fast] phase A (seq) {(← IO.monoMsNow) - t0}ms \
({ds.size} decls, {res.installed.pend.size} pend): \
seqPureHit={s.thmHit + s.defnHit + s.opaqHit}({s.thmHit}t/{s.defnHit}d/{s.opaqHit}o) \
seqTyHit={s.defnTyHit} seqFb={s.fb}"
      return .ok res
  else
    -- Mark `ds` persistent single-threaded BEFORE starting the worker pool so
    -- workers never call `Runtime.markPersistent` concurrently on shared DAG nodes.
    if persist then
      markPersistentAny ds
      markPersistentAny ev
      markPersistentAny core
    let tMarkDs ← IO.monoMsNow
    let maxWaves := Nat.max (waveEnds.size + 4) (ds.size / 64 + 64)
    let pool ← WorkerPool.start workers maxWaves
    let tPool ← IO.monoMsNow
    have hOvInit : OvInv initSt.fe 0 initSt.fe :=
      ⟨initSt.fe, initSt.hChain, PushChain.self initSt.hChain.canon, rfl, ⟨rfl, fun _ => rfl⟩⟩
    let r ← try
      installWavesIO ev ds core pool persist phaseLog waveEnds 0 (Nat.zero_le _) initSt
        initSt.fe 0 0 0 hOvInit {}
    finally
      let tSh0 ← IO.monoMsNow
      pool.shutdown
      if phaseLog then
        IO.eprintln s!"[whole-fast] phase A pool.shutdown {(← IO.monoMsNow) - tSh0}ms"
    match r with
    | .error err => return .error err
    | .ok (res, st) =>
      if phaseLog then
        let totalMs := (← IO.monoMsNow) - t0
        IO.eprintln s!"[whole-fast] phase A (wave-par {workers}w, {st.windows} win, {st.flattens} flat, inline={st.inlineWaves}w/{st.inlineDecls}d/{st.inlineNs / 1000000}ms) {totalMs}ms \
(markP_ds={tMarkDs - t0}ms markP_fe={st.markPFeNs / 1000000}ms ovMark={st.ovMarkNs / 1000000}ms wh={st.whNs / 1000000}ms poolStart={tPool - tMarkDs}ms) \
({ds.size} decls, {res.installed.pend.size} pend): \
thmHit={st.thmHits} defnHit={st.defnHits} opaqHit={st.opaqHits} \
knotHit={st.knotThmHits + st.knotDefnHits + st.knotOpaqHits + st.divModHits}({st.knotThmHits}t/{st.knotDefnHits}d/{st.knotOpaqHits}o/{st.divModHits}dm) \
indHit={st.indHits} \
fbThm={st.fbThmN}({st.fbThmNs / 1000000}ms) fbDefn={st.fbDefnN}({st.fbDefnNs / 1000000}ms) \
fbOth={st.fbOtherN}({st.fbOtherNs / 1000000}ms) ind={st.indN}({st.indNs / 1000000}ms) \
fbWhy(let={st.fbHasLet}/{st.fbLetNs / 1000000}ms proj={st.fbHasProj}/{st.fbProjNs / 1000000}ms both={st.fbHasBoth}/{st.fbBothNs / 1000000}ms sameWin={st.fbPwSameWin}/{st.fbSwNs / 1000000}ms pwOth={st.fbPwOther}/{st.fbPwOthNs / 1000000}ms chkFb={st.fbChkN}/{st.fbChkNs / 1000000}ms) \
parWait={st.parNs / 1000000}ms commit={st.commitNs / 1000000}ms"
      return .ok res

/-! ## Two-Phase Parallel Typing Tier (`checkTierParIO`) -/

private theorem find?_restrictTo_of_pushChain {fe₀ fe₁ fe₂ : FEnv .anon}
    (hNd₀ : NodupNames fe₀.env)
    (h1 : PushChain fe₀.env fe₁) (h2 : PushChain fe₁.env fe₂) :
    (fe₂.restrictTo fe₁.visibleBelow).find? = fe₁.find? := by
  funext n
  have h12 : PushChain fe₀.env fe₂ := h1.trans h2
  have hNd₂ : NodupNames fe₂.env := h12.2.2 hNd₀
  obtain ⟨new, hnew⟩ := h2.2.1
  rw [h2.canon, mkFEnv_find?_visibleBelow fe₂.env fe₁.visibleBelow n hNd₂]
  rw [h1.canon, mkFEnv_visibleBelow fe₁.env, Env.prefixTo_of_extends hnew, mkFEnv_find?]

private theorem annotValC_congr {fe₁ fe₂ : FEnv .anon} (hfe : fe₁.find? = fe₂.find?)
    (cvA : ConstantVal .anon) (v : Expr .anon) :
    annotValC .verified fe₁ cvA v = annotValC .verified fe₂ cvA v := by
  funext s
  unfold annotValC
  rw [coreKnotI_congr hfe, constsResolveFC_congr hfe]

private theorem checkPending_congr_full {fe₁ fe₂ : FEnv .anon} (hfe : fe₁.find? = fe₂.find?)
    (vg : ValueGroup .anon) (pos : Nat) :
    checkPending .verified fe₁ ⟨vg, pos, fe₁.visibleBelow⟩ =
    checkPending .verified fe₂ ⟨vg, pos, fe₂.visibleBelow⟩ := by
  funext s
  have hfe' : (fe₁.restrictTo fe₁.visibleBelow).find? =
      (fe₂.restrictTo fe₂.visibleBelow).find? := hfe
  have hstep : ∀ (f1 f2 : FEnv .anon) (v1 v2 : Nat),
      (f1.restrictTo v1).find? = (f2.restrictTo v2).find? →
      ∀ (k1 k2 : CoreFnsI .anon), k1 = k2 →
      (flushC >>= fun _ => do
        let jsty ← k1.infer 0 vg.cvA.type
        let u ← opSIxC .verified (f1.restrictTo v1) 0 jsty
        let jv ← if vg.kind = ValueKind.thm then do
            unless Level.isZero u do
              throw (CheckError.invalid (Msg.withTerms msg!"type of theorem {vg.cvA.name} is not a proposition"
                [("type", vg.cvA.type)]))
            annotValC .verified (f1.restrictTo v1) vg.cvA vg.jv
          else pure vg.jv
        let jvt ← k1.infer 0 jv
        unless ← k1.defeq 0 jvt vg.cvA.type do
          throw (CheckError.invalid (Msg.withTerms msg!"type mismatch in {vg.kind.word} {vg.cvA.name}"
            [("has type", jvt), ("but is expected to have type", vg.cvA.type)]))) s =
      (flushC >>= fun _ => do
        let jsty ← k2.infer 0 vg.cvA.type
        let u ← opSIxC .verified (f2.restrictTo v2) 0 jsty
        let jv ← if vg.kind = ValueKind.thm then do
            unless Level.isZero u do
              throw (CheckError.invalid (Msg.withTerms msg!"type of theorem {vg.cvA.name} is not a proposition"
                [("type", vg.cvA.type)]))
            annotValC .verified (f2.restrictTo v2) vg.cvA vg.jv
          else pure vg.jv
        let jvt ← k2.infer 0 jv
        unless ← k2.defeq 0 jvt vg.cvA.type do
          throw (CheckError.invalid (Msg.withTerms msg!"type mismatch in {vg.kind.word} {vg.cvA.name}"
            [("has type", jvt), ("but is expected to have type", vg.cvA.type)]))) s := by
    intro f1 f2 v1 v2 hf k1 k2 hk
    subst hk
    simp only [opSIxC_congr hf, annotValC_congr hf]
  exact hstep fe₁ fe₂ fe₁.visibleBelow fe₂.visibleBelow hfe' _ _ (coreKnotI_congr hfe' checkFuel)

private theorem valueC_congr {fe₁ fe₂ : FEnv .anon} (hfe : fe₁.find? = fe₂.find?)
    (cvA : ConstantVal .anon) (v : Expr .anon) (core : CoreConfig) :
    valueC fe₁ cvA v core = valueC fe₂ cvA v core := by
  unfold valueC
  rw [annotValC_congr hfe cvA v]
  cases annotValC .verified fe₂ cvA v { core } with
  | error e => rfl
  | ok r =>
    dsimp only
    rw [checkPending_congr_full hfe ⟨.defn, cvA, r.1⟩ 0]

private theorem sortC_congr {fe₁ fe₂ : FEnv .anon} (hfe : fe₁.find? = fe₂.find?)
    (cvA : ConstantVal .anon) (core : CoreConfig) :
    sortC fe₁ cvA core = sortC fe₂ cvA core := by
  unfold sortC
  rw [coreKnotI_congr hfe, opSIxC_congr hfe]

private theorem annotConstantValC_fresh_name {fe : FEnv .anon} {cv cvA : ConstantVal .anon}
    {jty : Expr .anon} {s s' : CState .anon}
    (h : annotConstantValC .verified fe cv s = .ok ((cvA, jty), s')) :
    cvA.name = cv.name ∧ fe.find? cv.name = none :=
  annotConstantValC_fresh .verified fe cv s (cvA, jty) s' h

private theorem headersC_props {fe : FEnv .anon} {core : CoreConfig} :
    ∀ {ms : List (ConstantVal .anon × Expr .anon)} {hs : List (ConstantVal .anon)},
      headersC fe ms core = .ok hs →
      hs.map (·.name) = ms.map (·.1.name) ∧ ∀ cvA ∈ hs, fe.find? cvA.name = none
  | [], _, h => by
    unfold headersC at h; injection h with h; subst h
    exact ⟨rfl, fun _ hm => nomatch hm⟩
  | (cv, v) :: rest, hs, h => by
    unfold headersC at h
    cases ha : annotConstantValC .verified fe cv { core } with
    | error e => rw [ha] at h; cases h
    | ok r =>
      rw [ha] at h
      cases hr : headersC fe rest core with
      | error e => rw [hr] at h; cases h
      | ok hs' =>
        rw [hr] at h
        injection h with h; subst h
        obtain ⟨hnm, hfr⟩ := annotConstantValC_fresh_name ha
        obtain ⟨hmap, hall⟩ := headersC_props hr
        refine ⟨by simp [hnm, hmap], fun cvA hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · rw [hnm]; exact hfr
        · exact hall cvA hm'

private theorem blockShape_nodup {ms : List (ConstantVal .anon × Expr .anon)}
    (h : blockShape ms = .ok ()) : (ms.map (·.1.name)).Nodup := by
  unfold blockShape at h
  cases hm : ms.head? with
  | none => rw [hm] at h; cases h
  | some p =>
    rw [hm] at h
    dsimp only at h
    by_cases hnd : decide (ms.map (·.1.name)).Nodup = true
    · exact of_decide_eq_true hnd
    · simp [hnd, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem pushHeaders_pushChain {base : Env .anon} :
    ∀ {hs : List (ConstantVal .anon)} {fe : FEnv .anon},
      PushChain base fe →
      (hs.map (·.name)).Nodup →
      (∀ cvA ∈ hs, fe.find? cvA.name = none) →
      PushChain base (pushHeaders fe hs)
  | [], _, h, _, _ => h
  | cvA :: rest, fe, h, hnd, hfr => by
    unfold pushHeaders
    rw [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : fe.find? cvA.name = none := hfr cvA List.mem_cons_self
    refine pushHeaders_pushChain (h.push (ci := .axiomInfo cvA) hfr0) hnd.2 fun c hc => ?_
    have hne : cvA.name ≠ c.name := fun heq =>
      hnd.1 (heq ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [(h.push (ci := .axiomInfo cvA) hfr0).find? c.name]
    show Env.find? ⟨.axiomInfo cvA :: fe.env.consts⟩ c.name = none
    unfold Env.find?
    rw [List.find?_cons]
    dsimp only [ConstantInfo.name, ConstantInfo.toConstantVal]
    rw [beq_false_of_ne hne]
    exact (h.find? c.name).symm.trans (hfr c (List.mem_cons_of_mem _ hc))

private inductive TierTaskKind where
  | val (cvA : ConstantVal .anon) (v : Expr .anon)
  | sort (cvA : ConstantVal .anon)

private structure TierTask where
  vis : Nat
  kind : TierTaskKind

@[noinline] private def runTierTask (feFinal : FEnv .anon) (core : CoreConfig) (t : TierTask) :
    Except (CheckError .anon) Unit :=
  let feView := feFinal.restrictTo t.vis
  match t.kind with
  | .val cvA v => valueC feView cvA v core
  | .sort cvA => sortC feView cvA core

private def tierPushVals (vis : Nat) :
    List (ConstantVal .anon) → List (ConstantVal .anon × Expr .anon) → Array TierTask → Array TierTask
  | cvA :: hs, (_, v) :: ms, acc => tierPushVals vis hs ms (acc.push ⟨vis, .val cvA v⟩)
  | _, _, acc => acc

private theorem valuesC_of_tasks {fe' feFinal : FEnv .anon} {core : CoreConfig}
    (hfe : (feFinal.restrictTo fe'.visibleBelow).find? = fe'.find?) :
    ∀ (hs : List (ConstantVal .anon)) (ms : List (ConstantVal .anon × Expr .anon))
      (acc : Array TierTask),
      (∀ k (hk : k < (tierPushVals fe'.visibleBelow hs ms acc).size),
        acc.size ≤ k → runTierTask feFinal core (tierPushVals fe'.visibleBelow hs ms acc)[k] = .ok ()) →
      valuesC fe' hs ms core = .ok ()
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | cvA :: hs, (_, v) :: ms, acc, hall => by
    unfold valuesC
    have hSizeLe : ∀ (hs' : List (ConstantVal .anon)) (ms' : List (ConstantVal .anon × Expr .anon))
        (a : Array TierTask), a.size ≤ (tierPushVals fe'.visibleBelow hs' ms' a).size := by
      intro hs' ms'
      induction hs' generalizing ms' with
      | nil => intro a; exact Nat.le_refl _
      | cons c r ih =>
        cases ms' with
        | nil => intro a; exact Nat.le_refl _
        | cons mv mr =>
          intro a
          unfold tierPushVals
          have := ih mr (a.push ⟨fe'.visibleBelow, .val c mv.2⟩)
          simp at this; omega
    have hGetPre : ∀ (hs' : List (ConstantVal .anon)) (ms' : List (ConstantVal .anon × Expr .anon))
        (a : Array TierTask) (k : Nat) (hk : k < a.size),
        (tierPushVals fe'.visibleBelow hs' ms' a)[k]'(Nat.lt_of_lt_of_le hk (hSizeLe hs' ms' a)) = a[k] := by
      intro hs' ms'
      induction hs' generalizing ms' with
      | nil => intro _ _ _; rfl
      | cons c r ih =>
        cases ms' with
        | nil => intro _ _ _; rfl
        | cons mv mr =>
          intro a k hk
          have hk' : k < (a.push ⟨fe'.visibleBelow, .val c mv.2⟩).size := by simp; omega
          simpa [tierPushVals, Array.getElem_push_lt hk] using
            ih mr (a.push ⟨fe'.visibleBelow, .val c mv.2⟩) k hk'
    have h0lt : acc.size < (acc.push ⟨fe'.visibleBelow, .val cvA v⟩).size := by simp
    have h0le : (acc.push ⟨fe'.visibleBelow, .val cvA v⟩).size ≤
        (tierPushVals fe'.visibleBelow hs ms (acc.push ⟨fe'.visibleBelow, .val cvA v⟩)).size :=
      hSizeLe hs ms _
    have h0 := hall acc.size (Nat.lt_of_lt_of_le h0lt h0le) (Nat.le_refl _)
    have hAt : (tierPushVals fe'.visibleBelow hs ms (acc.push ⟨fe'.visibleBelow, .val cvA v⟩))[acc.size]'(Nat.lt_of_lt_of_le h0lt h0le) =
        ⟨fe'.visibleBelow, .val cvA v⟩ := by
      rw [hGetPre hs ms (acc.push ⟨fe'.visibleBelow, .val cvA v⟩) acc.size h0lt, Array.getElem_push_eq]
    simp only [tierPushVals] at h0
    rw [hAt] at h0
    unfold runTierTask at h0
    dsimp only at h0
    rw [valueC_congr hfe cvA v core] at h0
    rw [h0]
    exact valuesC_of_tasks hfe hs ms (acc.push ⟨fe'.visibleBelow, .val cvA v⟩)
      fun k hk hge => hall k hk (by simp at hge; omega)

private theorem tierPushVals_size_ge (vis : Nat) :
    ∀ (hs : List (ConstantVal .anon)) (ms : List (ConstantVal .anon × Expr .anon)) (acc : Array TierTask),
      acc.size ≤ (tierPushVals vis hs ms acc).size
  | [], _, _ => Nat.le_refl _
  | _ :: _, [], _ => Nat.le_refl _
  | c :: hs, mv :: ms, acc => by
    unfold tierPushVals
    have := tierPushVals_size_ge vis hs ms (acc.push ⟨vis, .val c mv.2⟩)
    simp at this; omega

private theorem tierPushVals_get_lt (vis : Nat) :
    ∀ (hs : List (ConstantVal .anon)) (ms : List (ConstantVal .anon × Expr .anon))
      (acc : Array TierTask) (k : Nat) (hk : k < acc.size),
      (tierPushVals vis hs ms acc)[k]'(Nat.lt_of_lt_of_le hk (tierPushVals_size_ge vis hs ms acc)) = acc[k]
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | c :: hs, mv :: ms, acc, k, hk => by
    have hk' : k < (acc.push ⟨vis, .val c mv.2⟩).size := by simp; omega
    simpa [tierPushVals, Array.getElem_push_lt hk] using
      tierPushVals_get_lt vis hs ms (acc.push ⟨vis, .val c mv.2⟩) k hk'

private structure TierInstallOut (fe₀ : FEnv .anon) (core : CoreConfig)
    (xs : List (Nat × TierDecl .anon)) where
  feEnd : FEnv .anon
  tsEnd : List (TierConst .anon)
  tasks : Array TierTask
  hChain : PushChain fe₀.env feEnd
  hSound : (∀ k (hk : k < tasks.size), runTierTask feEnd core tasks[k] = .ok ()) →
    checkTierFrom fe₀ fe₀ [] xs core = .ok (feEnd, tsEnd)

private def tierInstallLoop (fe₀ : FEnv .anon) (hCanon₀ : fe₀ = mkFEnv fe₀.env)
    (hNd₀ : NodupNames fe₀.env) (core : CoreConfig)
    (origXs : List (Nat × TierDecl .anon)) :
    (fe : FEnv .anon) → (acc : List (TierConst .anon)) →
    (tasks : Array TierTask) →
    (hChain : PushChain fe₀.env fe) →
    (xs : List (Nat × TierDecl .anon)) →
    (hCont : ∀ (feEnd : FEnv .anon) (tsEnd : List (TierConst .anon)) (allTasks : Array TierTask),
      PushChain fe.env feEnd →
      (hSzLe : tasks.size ≤ allTasks.size) →
      (∀ k (hk : k < tasks.size), allTasks[k]'(Nat.lt_of_lt_of_le hk hSzLe) = tasks[k]) →
      (∀ k (hk : k < allTasks.size), runTierTask feEnd core allTasks[k] = .ok ()) →
      checkTierFrom fe₀ fe acc xs core = .ok (feEnd, tsEnd) →
      checkTierFrom fe₀ fe₀ [] origXs core = .ok (feEnd, tsEnd)) →
    Option (TierInstallOut fe₀ core origXs)
  | fe, acc, tasks, hChain, [], hCont =>
    some {
      feEnd := fe, tsEnd := acc, tasks, hChain
      hSound := fun hAll =>
        hCont fe acc tasks (PushChain.self hChain.canon) (Nat.le_refl _) (fun _ _ => rfl) hAll rfl
    }
  | fe, acc, tasks, hChain, (i, d) :: rest, hCont =>
    match d with
    | .defs s ms =>
      match hsh : blockShape ms with
      | .error _ => none
      | .ok () =>
        match hhd : headersC fe ms core with
        | .error _ => none
        | .ok hs =>
          let fe' := pushHeaders fe hs
          let vis' := fe'.visibleBelow
          let tasks' := tierPushVals vis' hs ms tasks
          have ⟨hmap, hfr⟩ := headersC_props hhd
          have hndHs : (hs.map (·.name)).Nodup := hmap ▸ blockShape_nodup hsh
          have hStep : PushChain fe.env fe' :=
            pushHeaders_pushChain (PushChain.self hChain.canon) hndHs hfr
          have hChain' : PushChain fe₀.env fe' := hChain.trans hStep
          tierInstallLoop fe₀ hCanon₀ hNd₀ core origXs fe' (blockConsts s hs ++ acc) tasks' hChain' rest
            fun feEnd tsEnd allTasks hEnd hSzLe hPre hAll hRest => by
              have hSz0 : tasks.size ≤ tasks'.size := tierPushVals_size_ge vis' hs ms tasks
              have hSz0End : tasks.size ≤ allTasks.size := Nat.le_trans hSz0 hSzLe
              refine hCont feEnd tsEnd allTasks (hStep.trans hEnd) hSz0End
                (fun k hk => by
                  rw [hPre k (Nat.lt_of_lt_of_le hk hSz0)]
                  exact tierPushVals_get_lt vis' hs ms tasks k hk) hAll ?_
              unfold checkTierFrom Ix.Kernel.Tier.checkDeclC blockC
              simp only [hsh, hhd]
              have hfeEq : (feEnd.restrictTo vis').find? = fe'.find? :=
                find?_restrictTo_of_pushChain hNd₀ hChain' hEnd
              have hvals : valuesC fe' hs ms core = .ok () :=
                valuesC_of_tasks hfeEq hs ms tasks fun k hk _ => by
                  have hAt := hPre k hk
                  rw [← hAt]
                  exact hAll k (Nat.lt_of_lt_of_le hk hSzLe)
              rw [hvals]
              exact hRest
    | .unsafeOpaque cv v =>
      match hks : keyShape cv.name with
      | .error _ => none
      | .ok () =>
        match ha : annotConstantValC .verified fe₀ cv { core } with
        | .error _ => none
        | .ok ((cvA, _), _) =>
          if hdup : (fe.find? cvA.name).isSome = false then
            let fe' := fe.push (.axiomInfo cvA)
            let vis0 := fe₀.visibleBelow
            let tasks' := tasks.push ⟨vis0, .val cvA v⟩
            have hNone : fe.find? cvA.name = none :=
              Option.not_isSome_iff_eq_none.mp (by simp [hdup])
            have hStep : PushChain fe.env fe' := (PushChain.self hChain.canon).push hNone
            have hChain' : PushChain fe₀.env fe' := hChain.trans hStep
            tierInstallLoop fe₀ hCanon₀ hNd₀ core origXs fe' (blockConsts .unsaf [cvA] ++ acc) tasks' hChain' rest
              fun feEnd tsEnd allTasks hEnd hSzLe hPre hAll hRest => by
                have hSz0 : tasks.size ≤ tasks'.size := by simp [tasks']
                have hSz0End : tasks.size ≤ allTasks.size := Nat.le_trans hSz0 hSzLe
                refine hCont feEnd tsEnd allTasks (hStep.trans hEnd) hSz0End
                  (fun k hk => by
                    rw [hPre k (Nat.lt_of_lt_of_le hk hSz0)]
                    exact Array.getElem_push_lt hk) hAll ?_
                unfold checkTierFrom Ix.Kernel.Tier.checkDeclC opaqueC
                simp only [hks, ha, hdup, Bool.false_eq_true, ↓reduceIte]
                have hfe0Eq : (feEnd.restrictTo vis0).find? = fe₀.find? :=
                  find?_restrictTo_of_pushChain hNd₀ (PushChain.self hCanon₀) (hChain'.trans hEnd)
                have hkLt : tasks.size < tasks'.size := by simp [tasks']
                have hTask := hAll tasks.size (Nat.lt_of_lt_of_le hkLt hSzLe)
                rw [hPre tasks.size hkLt] at hTask
                simp only [tasks', Array.getElem_push_eq, runTierTask] at hTask
                rw [valueC_congr hfe0Eq cvA v core] at hTask
                rw [hTask]
                exact hRest
          else none
    | .unsafeAxiom cv =>
      match hks : keyShape cv.name with
      | .error _ => none
      | .ok () =>
        match ha : annotConstantValC .verified fe cv { core } with
        | .error _ => none
        | .ok ((cvA, _), _) =>
          let vis := fe.visibleBelow
          let fe' := fe.push (.axiomInfo cvA)
          let tasks' := tasks.push ⟨vis, .sort cvA⟩
          have ⟨hnm, hfr⟩ := annotConstantValC_fresh_name ha
          have hNone : fe.find? cvA.name = none := hnm ▸ hfr
          have hStep : PushChain fe.env fe' := (PushChain.self hChain.canon).push hNone
          have hChain' : PushChain fe₀.env fe' := hChain.trans hStep
          tierInstallLoop fe₀ hCanon₀ hNd₀ core origXs fe' (blockConsts .unsaf [cvA] ++ acc) tasks' hChain' rest
            fun feEnd tsEnd allTasks hEnd hSzLe hPre hAll hRest => by
              have hSz0 : tasks.size ≤ tasks'.size := by simp [tasks']
              have hSz0End : tasks.size ≤ allTasks.size := Nat.le_trans hSz0 hSzLe
              refine hCont feEnd tsEnd allTasks (hStep.trans hEnd) hSz0End
                (fun k hk => by
                  rw [hPre k (Nat.lt_of_lt_of_le hk hSz0)]
                  exact Array.getElem_push_lt hk) hAll ?_
              unfold checkTierFrom Ix.Kernel.Tier.checkDeclC axiomC
              simp only [hks, ha]
              have hfeEq : (feEnd.restrictTo vis).find? = fe.find? :=
                find?_restrictTo_of_pushChain hNd₀ hChain (hStep.trans hEnd)
              have hkLt : tasks.size < tasks'.size := by simp [tasks']
              have hTask := hAll tasks.size (Nat.lt_of_lt_of_le hkLt hSzLe)
              rw [hPre tasks.size hkLt] at hTask
              simp only [tasks', Array.getElem_push_eq, runTierTask] at hTask
              rw [sortC_congr hfeEq cvA core] at hTask
              rw [hTask]
              exact hRest

private theorem fe_eq_pushAll_newConstsC_of_canon {fe fe' : FEnv .anon}
    (hCanon : fe = mkFEnv fe.env) (hStep : PushChain fe.env fe') :
    fe' = FEnv.pushAll (newConstsC fe fe').reverse fe := by
  obtain ⟨new, hnew⟩ := hStep.2.1
  have hvsFe : fe.visibleBelow = fe.env.consts.length := by
    calc fe.visibleBelow = (mkFEnv fe.env).visibleBelow := by rw [← hCanon]
      _ = fe.env.consts.length := mkFEnv_visibleBelow fe.env
  have hvsFe' : fe'.visibleBelow = fe'.env.consts.length := by
    calc fe'.visibleBelow = (mkFEnv fe'.env).visibleBelow := by rw [← hStep.1]
      _ = fe'.env.consts.length := mkFEnv_visibleBelow fe'.env
  have hnc : fe'.env.consts = newConstsC fe fe' ++ fe.env.consts := by
    have h1 : newConstsC fe fe' = new := by
      unfold newConstsC
      rw [hvsFe', hvsFe, hnew, List.length_append, Nat.add_sub_cancel_right, List.take_left]
    rw [h1, hnew]
  generalize newConstsC fe fe' = L at hnc ⊢
  have henv : fe'.env = ⟨L ++ fe.env.consts⟩ := by
    cases h : fe'.env with
    | mk cs => rw [h] at hnc; exact congrArg Env.mk hnc
  rw [hStep.canon, hCanon, pushAll_mkFEnv', List.reverse_reverse, henv]

private theorem IdxEquiv.restrictTo_find? {fe₁ fe₂ : FEnv .anon} (h : IdxEquiv fe₁ fe₂) (v : Nat) :
    (fe₁.restrictTo v).find? = (fe₂.restrictTo v).find? := by
  funext n
  rw [FEnv.find?_eq_mergedIdxGet?, FEnv.find?_eq_mergedIdxGet?]
  have hm : ∀ fe : FEnv .anon, (fe.restrictTo v).mergedIdxGet? n = fe.mergedIdxGet? n := fun _ => rfl
  have hv : ∀ fe : FEnv .anon, (fe.restrictTo v).visibleBelow = v := fun _ => rfl
  rw [hm fe₁, hm fe₂, hv fe₁, hv fe₂, h.2 n]

private theorem runTierTask_congr {fe₁ fe₂ : FEnv .anon} (h : IdxEquiv fe₁ fe₂)
    (core : CoreConfig) (t : TierTask) :
    runTierTask fe₁ core t = runTierTask fe₂ core t := by
  unfold runTierTask
  have hf := h.restrictTo_find? t.vis
  cases t.kind with
  | val cvA v => exact valueC_congr hf cvA v core
  | sort cvA => exact sortC_congr hf cvA core

private def tierWorker (feView : FEnv .anon) (core : CoreConfig) (tasks : Array TierTask)
    (next : IO.Ref Nat) :
    Nat → Array (Σ k : Fin tasks.size, PLift (runTierTask feView core tasks[k] = .ok ())) →
    IO (Option (Array (Σ k : Fin tasks.size, PLift (runTierTask feView core tasks[k] = .ok ()))))
  | 0, acc => pure (some acc)
  | fuel + 1, acc => do
    -- Reverse-guided fine-grained (`chunk = 1`) work-stealing: later staged
    -- tier tasks run first with zero batch-induced tail stragglers.
    let (lo, hi) ← next.modifyGet fun cur =>
      if cur == 0 then ((0, 0), 0)
      else ((cur - 1, cur), cur - 1)
    if lo < hi then
      let mut acc := acc
      if hk : lo < tasks.size then
        match hr : runTierTask feView core tasks[lo] with
        | .ok () => acc := acc.push ⟨⟨lo, hk⟩, ⟨hr⟩⟩
        | .error _ => return none
      tierWorker feView core tasks next fuel acc
    else
      pure (some acc)

private def collectTierProofs {feView : FEnv .anon} {core : CoreConfig} {tasks : Array TierTask}
    (tab : Array (Option (Σ k : Fin tasks.size, PLift (runTierTask feView core tasks[k] = .ok ())))) :
    (i : Nat) → (hAcc : ∀ k (hk : k < tasks.size), k < i → runTierTask feView core tasks[k] = .ok ()) →
    Option (PLift (∀ k (hk : k < tasks.size), runTierTask feView core tasks[k] = .ok ()))
  | i, hAcc =>
    if hlt : i < tasks.size then
      match tab[i]? with
      | some (some ⟨idx, ⟨hr⟩⟩) =>
        if heq : idx.val = i then
          collectTierProofs tab (i + 1) fun k hk hki =>
            if hki' : k < i then hAcc k hk hki'
            else by
              have hkEq : k = i := by omega
              have hFin : idx = ⟨k, hk⟩ := Fin.ext (heq.trans hkEq.symm)
              cases hFin
              exact hr
        else none
      | _ => none
    else
      some ⟨fun k hk => hAcc k hk (by omega)⟩
termination_by i => tasks.size - i

private def checkTierSeq (fe₀ : FEnv .anon) (tds : List (TierDecl .anon)) (core : CoreConfig) :
    Except (CheckError .anon × Nat)
      { r : FEnv .anon × List (TierConst .anon) // checkTierC fe₀ tds core = .ok r } :=
  match checkTierC fe₀ tds core with
  | .ok r => .ok ⟨r, rfl⟩
  | .error e => .error e

/-- Parallel two-phase `checkTierC`: installs all tier headers in staged order,
builds a lightweight overlay view over already-persistent `fe₀.idx` (avoiding
both a 100K-bucket `markPersistent` re-walk and a 100K-cons `env` `lean_mark_mt`
walk), and checks all `valueC`/`sortC` obligations in parallel across `workers`
threads with reverse-guided `chunk = 1` work-stealing. Falls back to sequential
`checkTierC` on any failure so error diagnostics are 100% preserved. -/
def checkTierParIO (fe₀ : FEnv .anon) (hCanon₀ : fe₀ = mkFEnv fe₀.env)
    (hNd₀ : (fe₀.env.consts.map (·.name)).Nodup) (tds : List (TierDecl .anon)) (core : CoreConfig)
    (workers : Nat) (persist : Bool) (phaseLog : Bool := false) :
    IO (Except (CheckError .anon × Nat)
      { r : FEnv .anon × List (TierConst .anon) // checkTierC fe₀ tds core = .ok r }) := do
  -- Lazy thunk so sequential `checkTierSeq` is NEVER evaluated on the parallel fast path!
  let seqFallback (_ : Unit) : IO (Except (CheckError .anon × Nat)
      { r : FEnv .anon × List (TierConst .anon) // checkTierC fe₀ tds core = .ok r }) :=
    pure (checkTierSeq fe₀ tds core)
  if workers ≤ 1 || tds.length ≤ 16 then
    seqFallback ()
  else
    let t0 ← IO.monoMsNow
    let xs := staged tds
    match tierInstallLoop fe₀ hCanon₀ hNd₀ core xs fe₀ [] #[] (PushChain.self hCanon₀) xs
        (fun _ _ _ _ _ _ _ h => h) with
    | none =>
      if phaseLog then IO.eprintln "[whole-fast]   tierPar: install fallback"
      seqFallback ()
    | some out =>
      let t1 ← IO.monoMsNow
      let added := (newConstsC fe₀ out.feEnd).reverse
      let ovCap := added.length * 2 + 16
      let feBase : FEnv .anon :=
        { fe₀ with env := Env.empty, overlay := some (Std.HashMap.emptyWithCapacity ovCap) }
      let feTierView : FEnv .anon := { pushAllAnon added feBase with env := Env.empty }
      have hov0 : fe₀.overlay = none := by rw [hCanon₀]; rfl
      have hTierEq : IdxEquiv out.feEnd feTierView := by
        have hFeEq : out.feEnd = FEnv.pushAll (newConstsC fe₀ out.feEnd).reverse fe₀ :=
          fe_eq_pushAll_newConstsC_of_canon hCanon₀ out.hChain
        have hBaseEq : IdxEquiv fe₀ feBase := IdxEquiv.withEmptyOverlay hov0 ovCap
        have hPushEq : pushAllAnon added feBase =
            FEnv.pushAll (newConstsC fe₀ out.feEnd).reverse feBase :=
          pushAllAnon_eq added feBase
        show IdxEquiv out.feEnd { pushAllAnon added feBase with env := Env.empty }
        rw [hPushEq]
        exact (hFeEq ▸ IdxEquiv.pushAll _ hBaseEq).setEnvEmpty
      if persist then
        markPersistentAny feTierView
        markPersistentAny out.tasks
      let t2 ← IO.monoMsNow
      let next ← IO.mkRef out.tasks.size
      let nw := Nat.min workers out.tasks.size
      let mut ws := Array.emptyWithCapacity nw
      for _ in [0:nw] do
        ws := ws.push (← IO.asTask (prio := .default)
          (tierWorker feTierView core out.tasks next (out.tasks.size + 1) #[]))
      let mut tab : Array (Option (Σ k : Fin out.tasks.size,
          PLift (runTierTask feTierView core out.tasks[k] = .ok ()))) :=
        Array.replicate out.tasks.size none
      let mut ok := true
      for t in ws do
        match ← IO.ofExcept (← IO.wait t) with
        | none => ok := false
        | some arr =>
          for item in arr do
            tab := tab.set! item.1.val (some item)
      let t3 ← IO.monoMsNow
      if phaseLog then
        IO.eprintln s!"[whole-fast]   tierPar: install={t1 - t0}ms markP={t2 - t1}ms par={t3 - t2}ms tasks={out.tasks.size} ok={ok}"
      if !ok then
        seqFallback ()
      else
        match collectTierProofs tab 0 (fun _ _ h => nomatch h) with
        | none => seqFallback ()
        | some ⟨hAllView⟩ =>
          have hAllEnd : ∀ k (hk : k < out.tasks.size),
              runTierTask out.feEnd core out.tasks[k] = .ok () :=
            fun k hk => (runTierTask_congr hTierEq core out.tasks[k]).trans (hAllView k hk)
          return .ok ⟨(out.feEnd, out.tsEnd), out.hSound hAllEnd⟩

end Ix.KernelCheck.PhaseAPar
