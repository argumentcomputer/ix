module

public import IxCK.Kernel.Cached.Installed
public import IxCK.Kernel.Tier.Check
import IxCK.Kernel.Verify.Cached.PushChain
import IxCK.Kernel.Verify.Cached.KnotCongr
import IxCK.Kernel.Verify.Cached.KnotExt
import IxCK.Kernel.Verify.Cached.KnotExt.EnvClosed
import IxCK.Kernel.Verify.Cached.Overlay
import IxCK.Kernel.Verify.Cached.BlockExt
import all Init.Util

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

/-- DAG-memoized collector of constants missing from `fe`, replacing full
`constsResolveFC fe` re-walks in serial `commitWindow` with O(1) `.hasConst`
checks against live `fe`. -/
private def constsResolveCollectGo (fe : FEnv .anon) :
    Expr .anon → Std.HashSet (Expr .anon) → List CommitCheck →
    Option (Std.HashSet (Expr .anon) × List CommitCheck)
  | .bvar _, seen, chks | .sort _, seen, chks => some (seen, chks)
  | .const n _, seen, chks =>
    if (fe.find? n).isSome then some (seen, chks)
    else some (seen, .hasConst n :: chks)
  | .lit (.natVal _), seen, chks =>
    if constsResolveFP fe (.lit (.natVal 0)) then some (seen, chks) else none
  | .lit (.strVal _), seen, chks =>
    if constsResolveFP fe (.lit (.strVal "")) then some (seen, chks) else none
  | .fvar idx ty, seen, chks =>
    let e := .fvar idx ty
    if seen.contains e then some (seen, chks)
    else
      match constsResolveCollectGo fe ty seen chks with
      | none => none
      | some (s', c') => some (s'.insert e, c')
  | .app f a, seen, chks =>
    let e := .app f a
    if seen.contains e then some (seen, chks)
    else
      match constsResolveCollectGo fe f seen chks with
      | none => none
      | some (s1, c1) =>
        match constsResolveCollectGo fe a s1 c1 with
        | none => none
        | some (s2, c2) => some (s2.insert e, c2)
  | .lam ty body mb, seen, chks =>
    let e := .lam ty body mb
    if seen.contains e then some (seen, chks)
    else
      match constsResolveCollectGo fe ty seen chks with
      | none => none
      | some (s1, c1) =>
        match constsResolveCollectGo fe body s1 c1 with
        | none => none
        | some (s2, c2) => some (s2.insert e, c2)
  | .forallE ty body mb, seen, chks =>
    let e := .forallE ty body mb
    if seen.contains e then some (seen, chks)
    else
      match constsResolveCollectGo fe ty seen chks with
      | none => none
      | some (s1, c1) =>
        match constsResolveCollectGo fe body s1 c1 with
        | none => none
        | some (s2, c2) => some (s2.insert e, c2)
  | .letE ty val body nd, seen, chks =>
    let e := .letE ty val body nd
    if seen.contains e then some (seen, chks)
    else
      match constsResolveCollectGo fe ty seen chks with
      | none => none
      | some (s1, c1) =>
        match constsResolveCollectGo fe val s1 c1 with
        | none => none
        | some (s2, c2) =>
          match constsResolveCollectGo fe body s2 c2 with
          | none => none
          | some (s3, c3) => some (s3.insert e, c3)
  | .proj sn i sub, seen, chks =>
    let e := .proj sn i sub
    if seen.contains e then some (seen, chks)
    else
      let c0 := if (fe.find? sn).isSome then chks else .hasConst sn :: chks
      match constsResolveCollectGo fe sub seen c0 with
      | none => none
      | some (s', c') => some (s'.insert e, c')

private theorem seen_insert_inv {fe₂ : FEnv .anon} {seen : Std.HashSet (Expr .anon)}
    {e : Expr .anon} (hSeen : ∀ x, x ∈ seen → constsResolveFP fe₂ x = true)
    (he : constsResolveFP fe₂ e = true) :
    ∀ x, x ∈ seen.insert e → constsResolveFP fe₂ x = true := by
  intro x hx
  rw [Std.HashSet.mem_insert] at hx
  rcases hx with hEq | hOld
  · rw [← beq_iff_eq.mp hEq]; exact he
  · exact hSeen x hOld

private theorem constsResolveCollectGo_sound {fe₁ : FEnv .anon} :
    ∀ (e : Expr .anon) (seen : Std.HashSet (Expr .anon)) (chks : List CommitCheck)
      (seen' : Std.HashSet (Expr .anon)) (chks' : List CommitCheck),
      constsResolveCollectGo fe₁ e seen chks = some (seen', chks') →
      (∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true) ∧
      (∀ fe₂, FEnvExt fe₁ fe₂ →
        (∀ x, x ∈ seen → constsResolveFP fe₂ x = true) →
        checksHold fe₂ chks' = true →
        constsResolveFP fe₂ e = true ∧ ∀ x, x ∈ seen' → constsResolveFP fe₂ x = true)
  | .bvar _, seen, chks, seen', chks', h => by
    simp only [constsResolveCollectGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hc => hc, fun _ _ hS _ => ⟨rfl, hS⟩⟩
  | .sort _, seen, chks, seen', chks', h => by
    simp only [constsResolveCollectGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hc => hc, fun _ _ hS _ => ⟨rfl, hS⟩⟩
  | .const n _, seen, chks, seen', chks', h => by
    unfold constsResolveCollectGo at h
    cases hf : (fe₁.find? n).isSome with
    | true =>
      simp only [hf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hc => hc, fun fe₂ hExt hS _ => ⟨isSome_mono hExt n hf, hS⟩⟩
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun fe₂ hc => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hc)).2,
              fun fe₂ _ hS hc => ⟨?_, hS⟩⟩
      exact (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hc)).1
  | .lit (.natVal n), seen, chks, seen', chks', h => by
    unfold constsResolveCollectGo at h
    cases hn : constsResolveFP fe₁ (.lit (.natVal 0)) with
    | true =>
      simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hc => hc, fun fe₂ hExt hS _ =>
        ⟨by simpa [constsResolveFP] using constsResolveFP_mono' hExt _ hn, hS⟩⟩
    | false => simp [hn] at h
  | .lit (.strVal s), seen, chks, seen', chks', h => by
    unfold constsResolveCollectGo at h
    cases hs : constsResolveFP fe₁ (.lit (.strVal "")) with
    | true =>
      simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hc => hc, fun fe₂ hExt hS _ =>
        ⟨by simpa [constsResolveFP] using constsResolveFP_mono' hExt _ hs, hS⟩⟩
    | false => simp [hs] at h
  | .fvar idx ty, seen, chks, seen', chks', h => by
    unfold constsResolveCollectGo at h; dsimp only at h
    cases hm : seen.contains (.fvar idx ty) with
    | true =>
      simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hc => hc, fun _ _ hS _ => ⟨hS _ (Std.HashSet.mem_iff_contains.mpr hm), hS⟩⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : constsResolveCollectGo fe₁ ty seen chks with
      | none => rw [h1] at h; cases h
      | some p1 =>
        obtain ⟨s1, c1⟩ := p1
        obtain ⟨hM1, hS1⟩ := constsResolveCollectGo_sound ty seen chks s1 c1 h1
        rw [h1] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hM1, fun fe₂ hExt hS hc => ?_⟩
        obtain ⟨hty, hS1'⟩ := hS1 fe₂ hExt hS hc
        exact ⟨hty, seen_insert_inv hS1' hty⟩
  | .app f a, seen, chks, seen', chks', h => by
    unfold constsResolveCollectGo at h; dsimp only at h
    cases hm : seen.contains (.app f a) with
    | true =>
      simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hc => hc, fun _ _ hS _ => ⟨hS _ (Std.HashSet.mem_iff_contains.mpr hm), hS⟩⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : constsResolveCollectGo fe₁ f seen chks with
      | none => rw [h1] at h; cases h
      | some p1 =>
        obtain ⟨s1, c1⟩ := p1
        rw [h1] at h; dsimp only at h
        cases h2 : constsResolveCollectGo fe₁ a s1 c1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          obtain ⟨s2, c2⟩ := p2
          obtain ⟨hM1, hS1⟩ := constsResolveCollectGo_sound f seen chks s1 c1 h1
          obtain ⟨hM2, hS2⟩ := constsResolveCollectGo_sound a s1 c1 s2 c2 h2
          rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun fe₂ hc => hM1 fe₂ (hM2 fe₂ hc), fun fe₂ hExt hS hc => ?_⟩
          obtain ⟨hf, hS1'⟩ := hS1 fe₂ hExt hS (hM2 fe₂ hc)
          obtain ⟨ha, hS2'⟩ := hS2 fe₂ hExt hS1' hc
          have he : constsResolveFP fe₂ (.app f a) = true := by
            simp [constsResolveFP, hf, ha]
          exact ⟨he, seen_insert_inv hS2' he⟩
  | .lam ty body mb, seen, chks, seen', chks', h => by
    unfold constsResolveCollectGo at h; dsimp only at h
    cases hm : seen.contains (.lam ty body mb) with
    | true =>
      simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hc => hc, fun _ _ hS _ => ⟨hS _ (Std.HashSet.mem_iff_contains.mpr hm), hS⟩⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : constsResolveCollectGo fe₁ ty seen chks with
      | none => rw [h1] at h; cases h
      | some p1 =>
        obtain ⟨s1, c1⟩ := p1
        rw [h1] at h; dsimp only at h
        cases h2 : constsResolveCollectGo fe₁ body s1 c1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          obtain ⟨s2, c2⟩ := p2
          obtain ⟨hM1, hS1⟩ := constsResolveCollectGo_sound ty seen chks s1 c1 h1
          obtain ⟨hM2, hS2⟩ := constsResolveCollectGo_sound body s1 c1 s2 c2 h2
          rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun fe₂ hc => hM1 fe₂ (hM2 fe₂ hc), fun fe₂ hExt hS hc => ?_⟩
          obtain ⟨hty, hS1'⟩ := hS1 fe₂ hExt hS (hM2 fe₂ hc)
          obtain ⟨hb, hS2'⟩ := hS2 fe₂ hExt hS1' hc
          have he : constsResolveFP fe₂ (.lam ty body mb) = true := by
            simp [constsResolveFP, hty, hb]
          exact ⟨he, seen_insert_inv hS2' he⟩
  | .forallE ty body mb, seen, chks, seen', chks', h => by
    unfold constsResolveCollectGo at h; dsimp only at h
    cases hm : seen.contains (.forallE ty body mb) with
    | true =>
      simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hc => hc, fun _ _ hS _ => ⟨hS _ (Std.HashSet.mem_iff_contains.mpr hm), hS⟩⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : constsResolveCollectGo fe₁ ty seen chks with
      | none => rw [h1] at h; cases h
      | some p1 =>
        obtain ⟨s1, c1⟩ := p1
        rw [h1] at h; dsimp only at h
        cases h2 : constsResolveCollectGo fe₁ body s1 c1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          obtain ⟨s2, c2⟩ := p2
          obtain ⟨hM1, hS1⟩ := constsResolveCollectGo_sound ty seen chks s1 c1 h1
          obtain ⟨hM2, hS2⟩ := constsResolveCollectGo_sound body s1 c1 s2 c2 h2
          rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨fun fe₂ hc => hM1 fe₂ (hM2 fe₂ hc), fun fe₂ hExt hS hc => ?_⟩
          obtain ⟨hty, hS1'⟩ := hS1 fe₂ hExt hS (hM2 fe₂ hc)
          obtain ⟨hb, hS2'⟩ := hS2 fe₂ hExt hS1' hc
          have he : constsResolveFP fe₂ (.forallE ty body mb) = true := by
            simp [constsResolveFP, hty, hb]
          exact ⟨he, seen_insert_inv hS2' he⟩
  | .letE ty val body nd, seen, chks, seen', chks', h => by
    unfold constsResolveCollectGo at h; dsimp only at h
    cases hm : seen.contains (.letE ty val body nd) with
    | true =>
      simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hc => hc, fun _ _ hS _ => ⟨hS _ (Std.HashSet.mem_iff_contains.mpr hm), hS⟩⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : constsResolveCollectGo fe₁ ty seen chks with
      | none => rw [h1] at h; cases h
      | some p1 =>
        obtain ⟨s1, c1⟩ := p1
        rw [h1] at h; dsimp only at h
        cases h2 : constsResolveCollectGo fe₁ val s1 c1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          obtain ⟨s2, c2⟩ := p2
          rw [h2] at h; dsimp only at h
          cases h3 : constsResolveCollectGo fe₁ body s2 c2 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            obtain ⟨s3, c3⟩ := p3
            obtain ⟨hM1, hS1⟩ := constsResolveCollectGo_sound ty seen chks s1 c1 h1
            obtain ⟨hM2, hS2⟩ := constsResolveCollectGo_sound val s1 c1 s2 c2 h2
            obtain ⟨hM3, hS3⟩ := constsResolveCollectGo_sound body s2 c2 s3 c3 h3
            rw [h3] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨fun fe₂ hc => hM1 fe₂ (hM2 fe₂ (hM3 fe₂ hc)), fun fe₂ hExt hS hc => ?_⟩
            obtain ⟨hty, hS1'⟩ := hS1 fe₂ hExt hS (hM2 fe₂ (hM3 fe₂ hc))
            obtain ⟨hv, hS2'⟩ := hS2 fe₂ hExt hS1' (hM3 fe₂ hc)
            obtain ⟨hb, hS3'⟩ := hS3 fe₂ hExt hS2' hc
            have he : constsResolveFP fe₂ (.letE ty val body nd) = true := by
              simp [constsResolveFP, hty, hv, hb]
            exact ⟨he, seen_insert_inv hS3' he⟩
  | .proj sn i sub, seen, chks, seen', chks', h => by
    unfold constsResolveCollectGo at h; dsimp only at h
    cases hm : seen.contains (.proj sn i sub) with
    | true =>
      simp only [hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun _ hc => hc, fun _ _ hS _ => ⟨hS _ (Std.HashSet.mem_iff_contains.mpr hm), hS⟩⟩
    | false =>
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
      cases h1 : constsResolveCollectGo fe₁ sub seen (if (fe₁.find? sn).isSome then chks else .hasConst sn :: chks) with
      | none => rw [h1] at h; cases h
      | some p1 =>
        obtain ⟨s1, c1⟩ := p1
        obtain ⟨hM1, hS1⟩ := constsResolveCollectGo_sound sub seen _ s1 c1 h1
        rw [h1] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases hf : (fe₁.find? sn).isSome with
        | true =>
          simp only [hf, ↓reduceIte] at hM1
          refine ⟨hM1, fun fe₂ hExt hS hc => ?_⟩
          obtain ⟨hsub, hS1'⟩ := hS1 fe₂ hExt hS hc
          have he : constsResolveFP fe₂ (.proj sn i sub) = true := by
            simp [constsResolveFP, isSome_mono hExt sn hf, hsub]
          exact ⟨he, seen_insert_inv hS1' he⟩
        | false =>
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hM1
          refine ⟨fun fe₂ hc => (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hM1 fe₂ hc)).2,
                  fun fe₂ hExt hS hc => ?_⟩
          obtain ⟨hsub, hS1'⟩ := hS1 fe₂ hExt hS hc
          have hsn : (fe₂.find? sn).isSome = true :=
            (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hM1 fe₂ hc)).1
          have he : constsResolveFP fe₂ (.proj sn i sub) = true := by
            simp [constsResolveFP, hsn, hsub]
          exact ⟨he, seen_insert_inv hS1' he⟩

private theorem constsResolveFC_of_collect {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {e : Expr .anon} {chks chks' : List CommitCheck} {seen' : Std.HashSet (Expr .anon)}
    (hCol : constsResolveCollectGo fe₁ e {} chks = some (seen', chks'))
    (hChks : checksHold fe₂ chks' = true) :
    constsResolveFC fe₂ e = true := by
  have ⟨_, hS⟩ := constsResolveCollectGo_sound e {} chks seen' chks' hCol
  have hfp := (hS fe₂ hExt (fun _ hx => by simp at hx) hChks).1
  unfold constsResolveFC
  rwa [Expr.resBool_eq]

/-- Untrusted window-local signature table built once per wave (`< 0.5ms`) so
`annotPure` can speculatively predict `PropWhen` and structure projections for
constants defined earlier in the SAME wave, then validate each prediction in
O(1) via `CommitCheck.holds` against live `fe` at commit time. -/
private structure WinHints where
  sigs : Std.HashMap (Key .anon) (List LevelParam × Expr .anon × Bool)
  indParams : Std.HashMap (Key .anon) (Nat × Nat)

private def WinHints.ofWindow (ds : Array (Declaration .anon)) (lo hi : Nat) : WinHints := Id.run do
  let n := hi - lo
  let mut sigs : Std.HashMap (Key .anon) (List LevelParam × Expr .anon × Bool) :=
    Std.HashMap.emptyWithCapacity (n * 2)
  let mut indParams : Std.HashMap (Key .anon) (Nat × Nat) :=
    Std.HashMap.emptyWithCapacity 64
  for k in [lo:hi] do
    if hk : k < ds.size then
      match ds[k] with
      | .thmDecl cv _ =>
        sigs := sigs.insert cv.name (cv.levelParams, cv.type, true)
      | .defnDecl cv _ _ | .opaqueDecl cv _ | .axiomDecl cv =>
        sigs := sigs.insert cv.name (cv.levelParams, cv.type, false)
      | .indDecl block _ =>
        let mut indName? : Option (Key .anon) := none
        let mut indCount : Nat := 0
        let mut ctorInfo? : Option (Nat × Nat) := none
        let mut ctorCount : Nat := 0
        for ci in block do
          let cv := ci.toConstantVal
          sigs := sigs.insert cv.name (cv.levelParams, cv.type, false)
          match ci with
          | .indInfo cvT _ => indName? := some cvT.name; indCount := indCount + 1
          | .ctorInfo _ nP nF => ctorInfo? := some (nP, nF); ctorCount := ctorCount + 1
          | _ => pure ()
        if indCount == 1 && ctorCount == 1 then
          if let (some nm, some npf) := (indName?, ctorInfo?) then
            indParams := indParams.insert nm npf
      | _ => pure ()
  return { sigs, indParams }

private def peelPisToLeaf : Expr .anon → List (Expr .anon) → Expr .anon × List (Expr .anon)
  | .forallE ty body _, bvars => peelPisToLeaf body (ty :: bvars)
  | e, bvars => (e, bvars)

private def peelNPis : Nat → Expr .anon → Expr .anon
  | 0, e => e
  | n + 1, .forallE _ body _ => peelNPis n body
  | _, e => e

private def rawSortPW (e : Expr .anon) : Option PropWhen :=
  let (leaf, _) := peelPisToLeaf e []
  match leaf with
  | .sort u => some (Level.zeronessOf u)
  | _ => none

private def guessTypeSortPWH (fe : FEnv .anon) (wh : WinHints) :
    Nat → Expr .anon → List (Expr .anon) → Option PropWhen
  | 0, _, _ => none
  | _ + 1, T, bvars =>
    -- Always peel raw/unannotated ∀-binders FIRST so we never read default
    -- unannotated `m.pw = .never` off a raw `WinHints` signature!
    let (leaf, bvars') := peelPisToLeaf T bvars
    match leaf with
    | .sort u => some (Level.zeronessOf u)
    | _ =>
      match typeSortPWF fe leaf with
      | some pw => some pw
      | none =>
        match leaf.getAppFn with
        | .const I us =>
          match wh.sigs[I]? with
          | some (lps, rawTy, _) =>
            if us.length == lps.length then
              let res := peelNPis leaf.numArgs rawTy
              (rawSortPW res).map (Level.substPW lps us)
            else none
          | none => none
        | .bvar idx =>
          match bvars'[idx]? with
          | some ty =>
            let res := peelNPis leaf.numArgs ty
            rawSortPW res
          | none => none
        | .fvar _ ty =>
          let res := peelNPis leaf.numArgs ty
          rawSortPW res
        | _ => none

private def guessProofPWH (fe : FEnv .anon) (wh : WinHints) (a : Expr .anon) : Option PropWhen :=
  match a.getAppFn with
  | .const c us =>
    match wh.sigs[c]? with
    | some (lps, rawTy, _) =>
      if us.length == lps.length then
        (guessTypeSortPWH fe wh 4 rawTy []).map (Level.substPW lps us)
      else none
    | none => none
  | .fvar _ ty => guessTypeSortPWH fe wh 4 ty []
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

private def annotPurePisWith (fe : FEnv .anon) (wh : WinHints)
    (go : Nat → Expr .anon → CState .anon → List CommitCheck →
      Option (Expr .anon × CState .anon × List CommitCheck)) (d : Nat) :
    Nat → Expr .anon → Nat → Array (Expr .anon) → List (AnnotBinderEntry .anon) →
    CState .anon → List CommitCheck → Option (Expr .anon × CState .anon × List CommitCheck)
  | 0, t, k, fvs, stk, s, chks =>
    let to := instRevFast t fvs
    match go (d + k) to s chks with
    | none => none
    | some (leaf', s₁, chks₁) =>
      match typeSortPWF fe leaf' with
      | some pw =>
        let cur := Expr.abstractRangeC leaf' d k
        some (annotateBindersOutPure (fun ty b mb => .forallE ty b mb) d (some pw) stk (k - 1) cur, s₁, chks₁)
      | none =>
        match guessTypeSortPWH fe wh 4 leaf' [] with
        | some pw =>
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPure (fun ty b mb => .forallE ty b mb) d (some pw) stk (k - 1) cur,
            s₁, .piPW leaf' pw :: chks₁)
        | none => none
  | pfuel + 1, t, k, fvs, stk, s, chks =>
    match t with
    | .forallE ty body mb =>
      let tyo := instRevFast ty fvs
      match go (d + k) tyo s chks with
      | none => none
      | some (ty', s₁, chks₁) =>
        let fv := Expr.fvar (d + k) ty'
        annotPurePisWith fe wh go d pfuel body (k + 1) (fvs.push fv) ((ty', mb) :: stk) s₁ chks₁
    | _ =>
      let to := instRevFast t fvs
      match go (d + k) to s chks with
      | none => none
      | some (leaf', s₁, chks₁) =>
        match typeSortPWF fe leaf' with
        | some pw =>
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPure (fun ty b mb => .forallE ty b mb) d (some pw) stk (k - 1) cur, s₁, chks₁)
        | none =>
          match guessTypeSortPWH fe wh 4 leaf' [] with
          | some pw =>
            let cur := Expr.abstractRangeC leaf' d k
            some (annotateBindersOutPure (fun ty b mb => .forallE ty b mb) d (some pw) stk (k - 1) cur,
              s₁, .piPW leaf' pw :: chks₁)
          | none => none

private def annotPureLamsWith (fe : FEnv .anon) (wh : WinHints)
    (go : Nat → Expr .anon → CState .anon → List CommitCheck →
      Option (Expr .anon × CState .anon × List CommitCheck)) (d : Nat) :
    Nat → Expr .anon → Nat → Array (Expr .anon) → List (AnnotBinderEntry .anon) →
    CState .anon → List CommitCheck → Option (Expr .anon × CState .anon × List CommitCheck)
  | 0, t, k, fvs, stk, s, chks =>
    let to := instRevFast t fvs
    match go (d + k) to s chks with
    | none => none
    | some (leaf', s₁, chks₁) =>
      match proofPWF fe leaf' with
      | some pw =>
        let cur := Expr.abstractRangeC leaf' d k
        some (annotateBindersOutPure (fun ty b mb => .lam ty b mb) d (some pw) stk (k - 1) cur, s₁, chks₁)
      | none =>
        match guessProofPWH fe wh leaf' with
        | some pw =>
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPure (fun ty b mb => .lam ty b mb) d (some pw) stk (k - 1) cur,
            s₁, .lamPW leaf' pw :: chks₁)
        | none => none
  | pfuel + 1, t, k, fvs, stk, s, chks =>
    match t with
    | .lam ty body mb =>
      let tyo := instRevFast ty fvs
      match go (d + k) tyo s chks with
      | none => none
      | some (ty', s₁, chks₁) =>
        let fv := Expr.fvar (d + k) ty'
        annotPureLamsWith fe wh go d pfuel body (k + 1) (fvs.push fv) ((ty', mb) :: stk) s₁ chks₁
    | _ =>
      let to := instRevFast t fvs
      match go (d + k) to s chks with
      | none => none
      | some (leaf', s₁, chks₁) =>
        match proofPWF fe leaf' with
        | some pw =>
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPure (fun ty b mb => .lam ty b mb) d (some pw) stk (k - 1) cur, s₁, chks₁)
        | none =>
          match guessProofPWH fe wh leaf' with
          | some pw =>
            let cur := Expr.abstractRangeC leaf' d k
            some (annotateBindersOutPure (fun ty b mb => .lam ty b mb) d (some pw) stk (k - 1) cur,
              s₁, .lamPW leaf' pw :: chks₁)
          | none => none

/-- Pure structural mirror of `(coreKnotI .verified fe fuel).annotate` on `.anon`.
Speculatively resolves same-window `PropWhen` and `.proj` on `.fvar` using untrusted
`wh : WinHints` and emits `CommitCheck`s validated in O(1) against live `fe`. -/
private def annotPure (fe : FEnv .anon) (wh : WinHints) : Nat → Nat → Expr .anon →
    CState .anon → List CommitCheck → Option (Expr .anon × CState .anon × List CommitCheck)
  | 0, _, _, _, _ => none
  | fuel + 1, d, e, s, chks =>
    match e with
    | .bvar _ | .sort _ | .const .. => some (e, s, chks)
    | .fvar idx _ => if idx < d then some (e, s, chks) else none
    | .lit (.natVal _) => if natLitSupportedF fe then some (e, s, chks) else none
    | .lit (.strVal _) => if strLitSupportedF fe then some (e, s, chks) else none
    | _ =>
      match s.annotC[e]? with
      | some r => some (r, s, chks)
      | none =>
        let bodyRes : Option (Expr .anon × CState .anon × List CommitCheck) :=
          match e with
          | .app f a =>
            match annotPure fe wh fuel d f s chks with
            | none => none
            | some (f', s₁, chks₁) =>
              match annotPure fe wh fuel d a s₁ chks₁ with
              | none => none
              | some (a', s₂, chks₂) => some (.app f' a', s₂, chks₂)
          | .forallE ty body mb =>
            match annotPure fe wh fuel d ty s chks with
            | none => none
            | some (ty', s₁, chks₁) =>
              let fv := Expr.fvar d ty'
              let pfuel := peelFuelTo true s₁.annotC peelFuel body 0
              annotPurePisWith fe wh (annotPure fe wh fuel) d pfuel body 1 #[fv] [(ty', mb)] s₁ chks₁
          | .lam ty body mb =>
            if e.bvarB = 0 then
              match annotPure fe wh fuel d ty s chks with
              | none => none
              | some (ty', s₁, chks₁) =>
                let fv := Expr.fvar d ty'
                let pfuel := peelFuelTo false s₁.annotC peelFuel body 0
                annotPureLamsWith fe wh (annotPure fe wh fuel) d pfuel body 1 #[fv] [(ty', mb)] s₁ chks₁
            else
              match annotPure fe wh fuel d ty s chks with
              | none => none
              | some (ty', s₁, chks₁) =>
                let fv := Expr.fvar d ty'
                let ob := Expr.instantiate1C body fv 0
                match annotPure fe wh fuel (d + 1) ob s₁ chks₁ with
                | none => none
                | some (body', s₂, chks₂) =>
                  let bAbs := Expr.abstract1C body' d
                  if !pwWritten mb.pw then
                    match proofPWF fe body' with
                    | some pw => some (.lam ty' bAbs (mb.withPw pw), s₂, chks₂)
                    | none =>
                      match guessProofPWH fe wh body' with
                      | some pw => some (.lam ty' bAbs (mb.withPw pw), s₂, .lamPW body' pw :: chks₂)
                      | none => none
                  else
                    some (.lam ty' bAbs (mb.withPw mb.pw), s₂, chks₂)
          | .proj sn i pe =>
            match fuel with
            | 0 => none
            | _ + 1 =>
              match annotPure fe wh fuel d pe s chks with
              | none => none
              | some (e', s₁, chks₁) =>
                match e' with
                | .fvar idx ty =>
                  if idx < d then
                    if isStuckIndTy fe sn ty then
                      match fe.findProj? sn i with
                      | some entry =>
                        if (Expr.getAppArgsC ty).length == entry.numParams then
                          some (.proj sn i e', s₁, chks₁)
                        else none
                      | none => none
                    else
                      match wh.indParams[sn]? with
                      | some (nP, nF) =>
                        if i < nF && (Expr.getAppArgsC ty).length == nP then
                          match ty.getAppFn with
                          | .const c _ =>
                            if c == sn then some (.proj sn i e', s₁, .projFvar sn i ty :: chks₁)
                            else none
                          | _ => none
                        else none
                      | none => none
                  else none
                | _ => none
          | _ => none
        match bodyRes with
        | none => none
        | some (r, s₁, chks₁) =>
          let mp := s₁.annotC
          let s₁ := { s₁ with annotC := ∅ }
          some (r, { s₁ with annotC := mp.insert e r }, chks₁)

private theorem annotPurePisWith_core_chks {fe : FEnv .anon} {wh : WinHints}
    {go : Nat → Expr .anon → CState .anon → List CommitCheck →
      Option (Expr .anon × CState .anon × List CommitCheck)}
    (hgo : ∀ d e s chks r s' chks', go d e s chks = some (r, s', chks') →
      s'.core = s.core ∧ ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true)
    {d : Nat} :
    ∀ pfuel t k fvs stk s chks r s' chks',
      annotPurePisWith fe wh go d pfuel t k fvs stk s chks = some (r, s', chks') →
      s'.core = s.core ∧ ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true
  | 0, t, k, fvs, stk, s, chks, r, s', chks', h => by
    unfold annotPurePisWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) s chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', s₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      obtain ⟨hc, hk⟩ := hgo _ _ _ _ _ _ _ hg
      cases hpw : typeSortPWF fe leaf' with
      | some pw =>
        rw [hpw] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h; exact ⟨hc, hk⟩
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessTypeSortPWH fe wh 4 leaf' [] with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          exact ⟨hc, fun fe₂ hh => hk fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2⟩
  | pfuel + 1, t, k, fvs, stk, s, chks, r, s', chks', h => by
    unfold annotPurePisWith at h
    cases t with
    | forallE ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) s chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', s₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        obtain ⟨hc1, hk1⟩ := hgo _ _ _ _ _ _ _ hg
        obtain ⟨hc2, hk2⟩ := annotPurePisWith_core_chks hgo pfuel body (k + 1) _ _ s₁ chks₁ r s' chks' h
        exact ⟨hc2.trans hc1, fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)⟩
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) s chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', s₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        obtain ⟨hc, hk⟩ := hgo _ _ _ _ _ _ _ hg
        cases hpw : typeSortPWF fe leaf' with
        | some pw =>
          rw [hpw] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h; exact ⟨hc, hk⟩
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessTypeSortPWH fe wh 4 leaf' [] with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            exact ⟨hc, fun fe₂ hh => hk fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2⟩

private theorem annotPureLamsWith_core_chks {fe : FEnv .anon} {wh : WinHints}
    {go : Nat → Expr .anon → CState .anon → List CommitCheck →
      Option (Expr .anon × CState .anon × List CommitCheck)}
    (hgo : ∀ d e s chks r s' chks', go d e s chks = some (r, s', chks') →
      s'.core = s.core ∧ ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true)
    {d : Nat} :
    ∀ pfuel t k fvs stk s chks r s' chks',
      annotPureLamsWith fe wh go d pfuel t k fvs stk s chks = some (r, s', chks') →
      s'.core = s.core ∧ ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true
  | 0, t, k, fvs, stk, s, chks, r, s', chks', h => by
    unfold annotPureLamsWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) s chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', s₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      obtain ⟨hc, hk⟩ := hgo _ _ _ _ _ _ _ hg
      cases hpw : proofPWF fe leaf' with
      | some pw =>
        rw [hpw] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h; exact ⟨hc, hk⟩
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessProofPWH fe wh leaf' with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          exact ⟨hc, fun fe₂ hh => hk fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2⟩
  | pfuel + 1, t, k, fvs, stk, s, chks, r, s', chks', h => by
    unfold annotPureLamsWith at h
    cases t with
    | lam ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) s chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', s₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        obtain ⟨hc1, hk1⟩ := hgo _ _ _ _ _ _ _ hg
        obtain ⟨hc2, hk2⟩ := annotPureLamsWith_core_chks hgo pfuel body (k + 1) _ _ s₁ chks₁ r s' chks' h
        exact ⟨hc2.trans hc1, fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)⟩
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) s chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', s₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        obtain ⟨hc, hk⟩ := hgo _ _ _ _ _ _ _ hg
        cases hpw : proofPWF fe leaf' with
        | some pw =>
          rw [hpw] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h; exact ⟨hc, hk⟩
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessProofPWH fe wh leaf' with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            exact ⟨hc, fun fe₂ hh => hk fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2⟩

private theorem annotPure_core_chks {fe : FEnv .anon} {wh : WinHints} :
    ∀ fuel d e s chks r s' chks',
      annotPure fe wh fuel d e s chks = some (r, s', chks') →
      s'.core = s.core ∧ ∀ fe₂, checksHold fe₂ chks' = true → checksHold fe₂ chks = true
  | 0, _, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, d, e, s, chks, r, s', chks', h => by
    have ih := annotPure_core_chks (fe := fe) (wh := wh) fuel
    unfold annotPure at h
    cases e with
    | bvar _ | sort _ | const _ _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, fun _ hh => hh⟩
    | fvar idx _ =>
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, fun _ hh => hh⟩
      · cases h
    | lit l =>
      cases l with
      | natVal _ =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, fun _ hh => hh⟩
        · cases h
      | strVal _ =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, fun _ hh => hh⟩
        · cases h
    | app f a =>
      dsimp only at h
      cases hmem : s.annotC[Expr.app f a]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, fun _ hh => hh⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hf : annotPure fe wh fuel d f s chks with
        | none => rw [hf] at h; cases h
        | some pf =>
          obtain ⟨f', s₁, chks₁⟩ := pf
          rw [hf] at h; dsimp only at h
          cases ha : annotPure fe wh fuel d a s₁ chks₁ with
          | none => rw [ha] at h; cases h
          | some pa =>
            obtain ⟨a', s₂, chks₂⟩ := pa
            rw [ha] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            obtain ⟨hc1, hk1⟩ := ih _ _ _ _ _ _ _ hf
            obtain ⟨hc2, hk2⟩ := ih _ _ _ _ _ _ _ ha
            exact ⟨hc2.trans hc1, fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)⟩
    | forallE ty body mb =>
      dsimp only at h
      cases hmem : s.annotC[Expr.forallE ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, fun _ hh => hh⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hty : annotPure fe wh fuel d ty s chks with
        | none => rw [hty] at h; cases h
        | some pty =>
          obtain ⟨ty', s₁, chks₁⟩ := pty
          rw [hty] at h; dsimp only at h
          cases hpi : annotPurePisWith fe wh (annotPure fe wh fuel) d
              (peelFuelTo true s₁.annotC peelFuel body 0) body 1 #[Expr.fvar d ty'] [(ty', mb)] s₁ chks₁ with
          | none => rw [hpi] at h; cases h
          | some ppi =>
            obtain ⟨res, s₂, chks₂⟩ := ppi
            rw [hpi] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            obtain ⟨hc1, hk1⟩ := ih _ _ _ _ _ _ _ hty
            obtain ⟨hc2, hk2⟩ := annotPurePisWith_core_chks ih _ _ _ _ _ _ _ _ _ _ hpi
            exact ⟨hc2.trans hc1, fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)⟩
    | lam ty body mb =>
      dsimp only at h
      cases hmem : s.annotC[Expr.lam ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, fun _ hh => hh⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        by_cases hbb : (Expr.lam ty body mb).bvarB = 0
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe wh fuel d ty s chks with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', s₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hlm : annotPureLamsWith fe wh (annotPure fe wh fuel) d
                (peelFuelTo false s₁.annotC peelFuel body 0) body 1 #[Expr.fvar d ty'] [(ty', mb)] s₁ chks₁ with
            | none => rw [hlm] at h; cases h
            | some plm =>
              obtain ⟨res, s₂, chks₂⟩ := plm
              rw [hlm] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, rfl⟩ := h
              obtain ⟨hc1, hk1⟩ := ih _ _ _ _ _ _ _ hty
              obtain ⟨hc2, hk2⟩ := annotPureLamsWith_core_chks ih _ _ _ _ _ _ _ _ _ _ hlm
              exact ⟨hc2.trans hc1, fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)⟩
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe wh fuel d ty s chks with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', s₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hb : annotPure fe wh fuel (d + 1) (Expr.instantiate1C body (Expr.fvar d ty') 0) s₁ chks₁ with
            | none => rw [hb] at h; cases h
            | some pb =>
              obtain ⟨body', s₂, chks₂⟩ := pb
              rw [hb] at h; dsimp only at h
              obtain ⟨hc1, hk1⟩ := ih _ _ _ _ _ _ _ hty
              obtain ⟨hc2, hk2⟩ := ih _ _ _ _ _ _ _ hb
              by_cases hpwW : (!pwWritten mb.pw) = true
              · simp only [hpwW, ↓reduceIte] at h
                cases hpw : proofPWF fe body' with
                | some pw =>
                  rw [hpw] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl, rfl⟩ := h
                  exact ⟨hc2.trans hc1, fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)⟩
                | none =>
                  rw [hpw] at h; dsimp only at h
                  cases hgp : guessProofPWH fe wh body' with
                  | none => rw [hgp] at h; cases h
                  | some pw =>
                    rw [hgp] at h; dsimp only at h
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨_, rfl, rfl⟩ := h
                    exact ⟨hc2.trans hc1, fun fe₂ hh =>
                      hk1 fe₂ (hk2 fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2)⟩
              · simp only [hpwW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl, rfl⟩ := h
                exact ⟨hc2.trans hc1, fun fe₂ hh => hk1 fe₂ (hk2 fe₂ hh)⟩
    | letE ty v b n =>
      dsimp only at h
      cases hmem : s.annotC[Expr.letE ty v b n]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, fun _ hh => hh⟩
      | none => rw [hmem] at h; cases h
    | proj sn i sub =>
      dsimp only at h
      cases hmem : s.annotC[Expr.proj sn i sub]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h; exact ⟨rfl, fun _ hh => hh⟩
      | none =>
        rw [hmem] at h; dsimp only at h
        cases fuel with
        | zero => simp at h
        | succ fuel' =>
          dsimp only at h
          cases hsub : annotPure fe wh (fuel' + 1) d sub s chks with
          | none => rw [hsub] at h; cases h
          | some psub =>
            obtain ⟨e', s₁, chks₁⟩ := psub
            rw [hsub] at h; dsimp only at h
            obtain ⟨hc1, hk1⟩ := ih _ _ _ _ _ _ _ hsub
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
                      obtain ⟨_, rfl, rfl⟩ := h; exact ⟨hc1, hk1⟩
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
                          obtain ⟨_, rfl, rfl⟩ := h
                          exact ⟨hc1, fun fe₂ hh =>
                            hk1 fe₂ (Bool.and_eq_true _ _ |>.mp (checksHold_cons .. ▸ hh)).2⟩
                        · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at h; cases h
                      | _ => rw [hfn] at h; cases h
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h; cases h
            | _ => cases h

private theorem annotPurePisWith_eq_core {fe₁ fe₂ : FEnv .anon} {wh : WinHints} (hExt : FEnvExt fe₁ fe₂)
    {r : CoreFnsI .anon}
    {go : Nat → Expr .anon → CState .anon → List CommitCheck →
      Option (Expr .anon × CState .anon × List CommitCheck)}
    (hgoM : ∀ d e s chks res s' chks', go d e s chks = some (res, s', chks') →
      s'.core = s.core ∧ ∀ fe', checksHold fe' chks' = true → checksHold fe' chks = true)
    (hgo : ∀ d e s chks res s' chks', go d e s chks = some (res, s', chks') →
      checksHold fe₂ chks' = true → r.annotate d e s = .ok (res, s'))
    {d : Nat} :
    ∀ pfuel t k fvs stk s chks res s' chks',
      annotPurePisWith fe₁ wh go d pfuel t k fvs stk s chks = some (res, s', chks') →
      checksHold fe₂ chks' = true →
      annotatePisI r fe₂ d pfuel t k fvs stk s = .ok (res, s')
  | 0, t, k, fvs, stk, s, chks, res, s', chks', h, hChks => by
    unfold annotPurePisWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) s chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', s₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : typeSortPWF fe₁ leaf' with
      | some pw =>
        rw [hpw] at h; rw [typeSortPWF_eq] at hpw
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
        dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
          Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ _ _ hg hChks]
        dsimp only [Except.bind]
        rw [typeSortPW_mono hExt hpw]
        dsimp only [pure, StateT.pure, Except.pure, Except.bind]
        exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessTypeSortPWH fe₁ wh 4 leaf' [] with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [checksHold_cons, Bool.and_eq_true] at hChks
          obtain ⟨hHead, hTail⟩ := hChks
          have hpw2 : typeSortPW fe₂.find? leaf' = some pw := by
            have := eq_of_beq hHead
            rwa [typeSortPWF_eq] at this
          unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ _ _ hg hTail]
          dsimp only [Except.bind]
          rw [hpw2]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁
  | pfuel + 1, t, k, fvs, stk, s, chks, res, s', chks', h, hChks => by
    unfold annotPurePisWith at h
    cases t with
    | forallE ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) s chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', s₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hChks1 : checksHold fe₂ chks₁ = true :=
          (annotPurePisWith_core_chks hgoM pfuel body (k + 1) _ _ s₁ chks₁ res s' chks' h).2 fe₂ hChks
        unfold annotatePisI
        dsimp only [instListRevM, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ _ _ hg hChks1]
        dsimp only [Except.bind]
        exact annotPurePisWith_eq_core hExt hgoM hgo pfuel body (k + 1) _ _ s₁ chks₁ res s' chks' h hChks
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) s chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', s₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : typeSortPWF fe₁ leaf' with
        | some pw =>
          rw [hpw] at h; rw [typeSortPWF_eq] at hpw
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ _ _ hg hChks]
          dsimp only [Except.bind]
          rw [typeSortPW_mono hExt hpw]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessTypeSortPWH fe₁ wh 4 leaf' [] with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rw [checksHold_cons, Bool.and_eq_true] at hChks
            obtain ⟨hHead, hTail⟩ := hChks
            have hpw2 : typeSortPW fe₂.find? leaf' = some pw := by
              have := eq_of_beq hHead
              rwa [typeSortPWF_eq] at this
            unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
            dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
              Except.pure, Except.bind]
            rw [hgo _ _ _ _ _ _ _ hg hTail]
            dsimp only [Except.bind]
            rw [hpw2]
            dsimp only [pure, StateT.pure, Except.pure, Except.bind]
            exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁

private theorem annotPureLamsWith_eq_core {fe₁ fe₂ : FEnv .anon} {wh : WinHints} (hExt : FEnvExt fe₁ fe₂)
    {r : CoreFnsI .anon}
    {go : Nat → Expr .anon → CState .anon → List CommitCheck →
      Option (Expr .anon × CState .anon × List CommitCheck)}
    (hgoM : ∀ d e s chks res s' chks', go d e s chks = some (res, s', chks') →
      s'.core = s.core ∧ ∀ fe', checksHold fe' chks' = true → checksHold fe' chks = true)
    (hgo : ∀ d e s chks res s' chks', go d e s chks = some (res, s', chks') →
      checksHold fe₂ chks' = true → r.annotate d e s = .ok (res, s'))
    {d : Nat} :
    ∀ pfuel t k fvs stk s chks res s' chks',
      annotPureLamsWith fe₁ wh go d pfuel t k fvs stk s chks = some (res, s', chks') →
      checksHold fe₂ chks' = true →
      annotateLamsI r fe₂ d pfuel t k fvs stk s = .ok (res, s')
  | 0, t, k, fvs, stk, s, chks, res, s', chks', h, hChks => by
    unfold annotPureLamsWith at h; dsimp only at h; rw [instRevFast_eq] at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) s chks with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', s₁, chks₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : proofPWF fe₁ leaf' with
      | some pw =>
        rw [hpw] at h; rw [proofPWF_eq] at hpw
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
        dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
          Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ _ _ hg hChks]
        dsimp only [Except.bind]
        rw [proofPW_mono hExt hpw]
        dsimp only [pure, StateT.pure, Except.pure, Except.bind]
        exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁
      | none =>
        rw [hpw] at h; dsimp only at h
        cases hgp : guessProofPWH fe₁ wh leaf' with
        | none => simp [hgp] at h
        | some pw =>
          rw [hgp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rw [checksHold_cons, Bool.and_eq_true] at hChks
          obtain ⟨hHead, hTail⟩ := hChks
          have hpw2 : proofPW fe₂.find? leaf' = some pw := by
            have := eq_of_beq hHead
            rwa [proofPWF_eq] at this
          unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ _ _ hg hTail]
          dsimp only [Except.bind]
          rw [hpw2]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁
  | pfuel + 1, t, k, fvs, stk, s, chks, res, s', chks', h, hChks => by
    unfold annotPureLamsWith at h
    cases t with
    | lam ty body mb =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) s chks with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', s₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        have hChks1 : checksHold fe₂ chks₁ = true :=
          (annotPureLamsWith_core_chks hgoM pfuel body (k + 1) _ _ s₁ chks₁ res s' chks' h).2 fe₂ hChks
        unfold annotateLamsI
        dsimp only [instListRevM, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ _ _ hg hChks1]
        dsimp only [Except.bind]
        exact annotPureLamsWith_eq_core hExt hgoM hgo pfuel body (k + 1) _ _ s₁ chks₁ res s' chks' h hChks
    | _ =>
      dsimp only at h; rw [instRevFast_eq] at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) s chks with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', s₁, chks₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : proofPWF fe₁ leaf' with
        | some pw =>
          rw [hpw] at h; rw [proofPWF_eq] at hpw
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ _ _ hg hChks]
          dsimp only [Except.bind]
          rw [proofPW_mono hExt hpw]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁
        | none =>
          rw [hpw] at h; dsimp only at h
          cases hgp : guessProofPWH fe₁ wh leaf' with
          | none => rw [hgp] at h; cases h
          | some pw =>
            rw [hgp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rw [checksHold_cons, Bool.and_eq_true] at hChks
            obtain ⟨hHead, hTail⟩ := hChks
            have hpw2 : proofPW fe₂.find? leaf' = some pw := by
              have := eq_of_beq hHead
              rwa [proofPWF_eq] at this
            unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
            dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
              Except.pure, Except.bind]
            rw [hgo _ _ _ _ _ _ _ hg hTail]
            dsimp only [Except.bind]
            rw [hpw2]
            dsimp only [pure, StateT.pure, Except.pure, Except.bind]
            exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁

/-- Combined monotonicity and soundness theorem: any `some (res, s', chks')` produced
by `annotPure fe₁ wh` matches `(coreKnotI .verified fe₂ fuel).annotate` for EVERY
extension `fe₂` of `fe₁` satisfying the emitted `CommitCheck`s. -/
private theorem annotPure_eq_coreKnotI {fe₁ fe₂ : FEnv .anon} {wh : WinHints} (hExt : FEnvExt fe₁ fe₂) :
    ∀ fuel d e s chks res s' chks',
      annotPure fe₁ wh fuel d e s chks = some (res, s', chks') →
      checksHold fe₂ chks' = true →
      (coreKnotI .verified fe₂ fuel).annotate d e s = .ok (res, s')
  | 0, _, _, _, _, _, _, _, h, _ => nomatch h
  | fuel + 1, d, e, s, chks, res, s', chks', h, hChks => by
    have ih := annotPure_eq_coreKnotI (fe₁ := fe₁) (fe₂ := fe₂) (wh := wh) hExt fuel
    have ihM : ∀ d e s c r s' c', annotPure fe₁ wh fuel d e s c = some (r, s', c') →
        ∀ fe', checksHold fe' c' = true → checksHold fe' c = true :=
      fun d e s c r s' c' h' => (annotPure_core_chks fuel d e s c r s' c' h').2
    unfold annotPure at h
    show memoAnnotI fe₂ (fun d e => annotateBodyI (coreKnotI .verified fe₂ fuel) fe₂ d e) d e s =
      .ok (res, s')
    cases e with
    | bvar _ | sort _ | const _ _ =>
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    | fvar idx ty =>
      dsimp only at h
      unfold memoAnnotI
      by_cases hlt : idx < d
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [hlt, pure, StateT.pure, Except.pure]
      · simp [hlt] at h
    | lit l =>
      cases l with
      | natVal _ =>
        dsimp only at h
        unfold memoAnnotI
        by_cases hn : natLitSupportedF fe₁ = true
        · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [natLitSupportedF_mono' hExt hn, pure, StateT.pure, Except.pure]
        · simp [hn] at h
      | strVal _ =>
        dsimp only at h
        unfold memoAnnotI
        by_cases hs : strLitSupportedF fe₁ = true
        · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [strLitSupportedF_mono' hExt hs, pure, StateT.pure, Except.pure]
        · simp [hs] at h
    | app f a =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      cases hmem : s.annotC[Expr.app f a]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hf : annotPure fe₁ wh fuel d f s chks with
        | none => simp [hf] at h
        | some pf =>
          obtain ⟨f', s₁, chks₁⟩ := pf
          rw [hf] at h; dsimp only at h
          cases ha : annotPure fe₁ wh fuel d a s₁ chks₁ with
          | none => simp [ha] at h
          | some pa =>
            obtain ⟨a', s₂, chks₂⟩ := pa
            rw [ha] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hChks1 : checksHold fe₂ chks₁ = true := ihM _ _ _ _ _ _ _ ha fe₂ hChks
            unfold annotateBodyI
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
            rw [ih _ _ _ _ _ _ _ hf hChks1]
            dsimp only [Except.bind]
            rw [ih _ _ _ _ _ _ _ ha hChks]
            rfl
    | forallE ty body mb =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      cases hmem : s.annotC[Expr.forallE ty body mb]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hty : annotPure fe₁ wh fuel d ty s chks with
        | none => simp [hty] at h
        | some pty =>
          obtain ⟨ty', s₁, chks₁⟩ := pty
          rw [hty] at h; dsimp only at h
          cases hpi : annotPurePisWith fe₁ wh (annotPure fe₁ wh fuel) d
              (peelFuelTo true s₁.annotC peelFuel body 0) body 1 #[Expr.fvar d ty'] [(ty', mb)] s₁ chks₁ with
          | none => simp [hpi] at h
          | some ppi =>
            obtain ⟨r₀, s₂, chks₂⟩ := ppi
            rw [hpi] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hChks1 : checksHold fe₂ chks₁ = true :=
              (annotPurePisWith_core_chks (annotPure_core_chks fuel) _ _ _ _ _ _ _ _ _ _ hpi).2 fe₂ hChks
            unfold annotateBodyI
            dsimp only [withChain, peelFuelToM, bind, StateT.bind, get, getThe,
              MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
            rw [ih _ _ _ _ _ _ _ hty hChks1]
            dsimp only [Except.bind]
            rw [annotPurePisWith_eq_core hExt (annotPure_core_chks fuel) ih _ _ _ _ _ _ _ _ _ _ hpi hChks]
            rfl
    | lam ty body mb =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      cases hmem : s.annotC[Expr.lam ty body mb]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        by_cases hbb : (Expr.lam ty body mb).bvarB = 0
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe₁ wh fuel d ty s chks with
          | none => simp [hty] at h
          | some pty =>
            obtain ⟨ty', s₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hlm : annotPureLamsWith fe₁ wh (annotPure fe₁ wh fuel) d
                (peelFuelTo false s₁.annotC peelFuel body 0) body 1 #[Expr.fvar d ty'] [(ty', mb)] s₁ chks₁ with
            | none => simp [hlm] at h
            | some plm =>
              obtain ⟨r₀, s₂, chks₂⟩ := plm
              rw [hlm] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hChks1 : checksHold fe₂ chks₁ = true :=
                (annotPureLamsWith_core_chks (annotPure_core_chks fuel) _ _ _ _ _ _ _ _ _ _ hlm).2 fe₂ hChks
              unfold annotateBodyI
              dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                Except.pure, Except.bind]
              simp only [hbb, ↓reduceIte]
              dsimp only [peelFuelToM, bind, StateT.bind, get, getThe,
                MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
              rw [ih _ _ _ _ _ _ _ hty hChks1]
              dsimp only [Except.bind]
              rw [annotPureLamsWith_eq_core hExt (annotPure_core_chks fuel) ih _ _ _ _ _ _ _ _ _ _ hlm hChks]
              rfl
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe₁ wh fuel d ty s chks with
          | none => simp [hty] at h
          | some pty =>
            obtain ⟨ty', s₁, chks₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hb : annotPure fe₁ wh fuel (d + 1) (Expr.instantiate1C body (Expr.fvar d ty') 0) s₁ chks₁ with
            | none => simp [hb] at h
            | some pb =>
              obtain ⟨body', s₂, chks₂⟩ := pb
              rw [hb] at h; dsimp only at h
              by_cases hpwW : (!pwWritten mb.pw) = true
              · simp only [hpwW, ↓reduceIte] at h
                cases hpw : proofPWF fe₁ body' with
                | some pw =>
                  rw [hpw] at h; dsimp only at h
                  rw [proofPWF_eq] at hpw
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  have hChks1 : checksHold fe₂ chks₁ = true := ihM _ _ _ _ _ _ _ hb fe₂ hChks
                  unfold annotateBodyI
                  dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                    Except.pure, Except.bind]
                  simp only [hbb, ↓reduceIte]
                  dsimp only [inst1M, abstract1M, annotPwLamI,
                    bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                  rw [ih _ _ _ _ _ _ _ hty hChks1]
                  dsimp only [Except.bind]
                  rw [ih _ _ _ _ _ _ _ hb hChks]
                  dsimp only [Except.bind]
                  simp only [hpwW, ↓reduceIte, proofPW_mono hExt hpw,
                    bind, StateT.bind, pure, StateT.pure, StateT.modifyGet, Except.pure, Except.bind]
                | none =>
                  rw [hpw] at h; dsimp only at h
                  cases hgp : guessProofPWH fe₁ wh body' with
                  | none => simp [hgp] at h
                  | some pw =>
                    rw [hgp] at h; dsimp only at h
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl, rfl⟩ := h
                    rw [checksHold_cons, Bool.and_eq_true] at hChks
                    obtain ⟨hHead, hTail⟩ := hChks
                    have hpw2 : proofPW fe₂.find? body' = some pw := by
                      have := eq_of_beq hHead
                      rwa [proofPWF_eq] at this
                    have hChks1 : checksHold fe₂ chks₁ = true := ihM _ _ _ _ _ _ _ hb fe₂ hTail
                    unfold annotateBodyI
                    dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                      Except.pure, Except.bind]
                    simp only [hbb, ↓reduceIte]
                    dsimp only [inst1M, abstract1M, annotPwLamI,
                      bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                    rw [ih _ _ _ _ _ _ _ hty hChks1]
                    dsimp only [Except.bind]
                    rw [ih _ _ _ _ _ _ _ hb hTail]
                    dsimp only [Except.bind]
                    simp only [hpwW, ↓reduceIte, hpw2,
                      bind, StateT.bind, pure, StateT.pure, StateT.modifyGet, Except.pure, Except.bind]
              · simp only [hpwW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                have hChks1 : checksHold fe₂ chks₁ = true := ihM _ _ _ _ _ _ _ hb fe₂ hChks
                unfold annotateBodyI
                dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                  Except.pure, Except.bind]
                simp only [hbb, ↓reduceIte]
                dsimp only [inst1M, abstract1M,
                  bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                rw [ih _ _ _ _ _ _ _ hty hChks1]
                dsimp only [Except.bind]
                rw [ih _ _ _ _ _ _ _ hb hChks]
                dsimp only [Except.bind]
                simp only [hpwW, Bool.false_eq_true, ↓reduceIte,
                  bind, StateT.bind, pure, StateT.pure, StateT.modifyGet, Except.pure, Except.bind]
    | letE ty v b n =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, Except.pure, Except.bind]
      cases hmem : s.annotC[Expr.letE ty v b n]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      | none => rw [hmem] at h; simp at h
    | proj sn i sub =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, Except.bind]
      cases hmem : s.annotC[Expr.proj sn i sub]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases fuel with
        | zero => simp at h
        | succ fuel' =>
          dsimp only at h
          cases hsub : annotPure fe₁ wh (fuel' + 1) d sub s chks with
          | none => simp [hsub] at h
          | some psub =>
            obtain ⟨e', s₁, chks₁⟩ := psub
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
                      obtain ⟨rfl, rfl, rfl⟩ := h
                      obtain ⟨hstuck2, us, hfn⟩ := isStuckIndTy_spec hExt hst
                      have hfp2 := findProj?_mono' hExt hfp
                      have hnp' : (Expr.getAppArgsC ty).length = entry.numParams := eq_of_beq hnp
                      unfold annotateBodyI
                      dsimp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                      rw [ih _ _ _ _ _ _ _ hsub hChks]
                      dsimp only [Except.bind]
                      have hinf : (coreKnotI .verified fe₂ (fuel' + 1)).inferIO d (Expr.fvar idx ty) s₁ =
                          .ok (ty, s₁) := by
                        show memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
                          (inferBodyIOI .verified (coreKnotI .verified fe₂ fuel') fe₂) d (Expr.fvar idx ty) s₁ =
                          .ok (ty, s₁)
                        simp [memoInferI, hlt, pure, StateT.pure, Except.pure]
                      have hwh : (coreKnotI .verified fe₂ (fuel' + 1)).whnf d ty s₁ = .ok (ty, s₁) := by
                        show memoWhnfI fe₂ (whnfBodyI (coreKnotI .verified fe₂ fuel') fe₂) d ty s₁ =
                          .ok (ty, s₁)
                        simp [memoWhnfI, hstuck2, pure, StateT.pure, Except.pure]
                      rw [hinf]; dsimp only [Except.bind]
                      rw [hwh]; dsimp only [Except.bind]
                      rw [hfn]
                      dsimp only [StateT.pure, StateT.bind, pure, bind, Except.pure, Except.bind]
                      rw [hfp2]
                      dsimp only [StateT.pure, StateT.bind, StateT.modifyGet, pure, bind,
                        Except.pure, Except.bind]
                      simp only [hnp', ↓reduceIte]
                      rfl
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
                          obtain ⟨rfl, rfl, rfl⟩ := h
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
                            rw [ih _ _ _ _ _ _ _ hsub hTail]
                            dsimp only [Except.bind]
                            have hinf : (coreKnotI .verified fe₂ (fuel' + 1)).inferIO d (Expr.fvar idx ty) s₁ =
                                .ok (ty, s₁) := by
                              show memoInferI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
                                (inferBodyIOI .verified (coreKnotI .verified fe₂ fuel') fe₂) d (Expr.fvar idx ty) s₁ =
                                .ok (ty, s₁)
                              simp [memoInferI, hlt, pure, StateT.pure, Except.pure]
                            have hwh : (coreKnotI .verified fe₂ (fuel' + 1)).whnf d ty s₁ = .ok (ty, s₁) := by
                              show memoWhnfI fe₂ (whnfBodyI (coreKnotI .verified fe₂ fuel') fe₂) d ty s₁ =
                                .ok (ty, s₁)
                              simp [memoWhnfI, hstuck2, pure, StateT.pure, Except.pure]
                            rw [hinf]; dsimp only [Except.bind]
                            rw [hwh]; dsimp only [Except.bind]
                            rw [hfn2]
                            dsimp only [StateT.pure, StateT.bind, pure, bind, Except.pure, Except.bind]
                            rw [hfp2]
                            dsimp only [StateT.pure, StateT.bind, StateT.modifyGet, pure, bind,
                              Except.pure, Except.bind]
                            simp only [hnp', ↓reduceIte]
                            rfl
                        · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at h; cases h
                      | _ => rw [hfn] at h; cases h
                    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h; cases h
            | _ => simp at h

/-! ## Proof-Carrying Parallel Pre-Annotation (`PreAnnotEntry`) -/

private inductive PreAnnotEntry (feSnap : FEnv .anon) (core : CoreConfig) (pd : Declaration .anon) where
  | thm (cvA : ConstantVal .anon) (value : Expr .anon) (tyRes : Bool) (chks : List CommitCheck)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        FEnvExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        (tyRes = true ∨ constsResolveFC fe cvA.type = true) →
        checksHold fe chks = true →
        s.core = core →
        ∃ s₁, s₁.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.thmInfo cvA value),
                  pend.push ⟨⟨.thm, cvA, value⟩, pos, fe.visibleBelow⟩), s₁))
  | defn (cvA : ConstantVal .anon) (jv : Expr .anon) (hint : ReducibilityHint)
      (tyRes valRes : Bool) (chks : List CommitCheck)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        FEnvExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        (tyRes = true ∨ constsResolveFC fe cvA.type = true) →
        (valRes = true ∨ constsResolveFC fe jv = true) →
        checksHold fe chks = true →
        s.core = core →
        ∃ s₂, s₂.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.defnInfo cvA jv hint),
                  pend.push ⟨⟨.defn, cvA, jv⟩, pos, fe.visibleBelow⟩), s₂))
  | opaq (cvA : ConstantVal .anon) (jv : Expr .anon) (tyRes valRes : Bool) (chks : List CommitCheck)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        FEnvExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        (tyRes = true ∨ constsResolveFC fe cvA.type = true) →
        (valRes = true ∨ constsResolveFC fe jv = true) →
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
  | fallback

private theorem annotConstantValC_of_pure {feSnap fe : FEnv .anon} {wh : WinHints} (hExt : FEnvExt feSnap fe)
    {cv : ConstantVal .anon} {s s₁ : CState .anon} {jty : Expr .anon} {chks chks₁ : List CommitCheck}
    (hFresh : (fe.find? cv.name).isSome = false)
    (hResB : reservedBasisNames.contains cv.name = false)
    (hProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hBvar : Expr.looseBVarsBounded 0 cv.type = true)
    (hFvar : Expr.hasFvar cv.type = false)
    (hAnn : annotPure feSnap wh checkFuel 0 cv.type s chks = some (jty, s₁, chks₁))
    (hChks : checksHold fe chks₁ = true)
    (hLp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
            Expr.allLevelParamsDefinedC cv.levelParams jty) = true)
    (hCR : constsResolveFC fe jty = true) :
    annotConstantValC .verified fe cv s = .ok ((⟨cv.name, cv.levelParams, jty⟩, jty), s₁) := by
  unfold annotConstantValC
  simp only [hFresh, hResB, hProj, hNodup, hBvar, hFvar, Bool.false_eq_true, ↓reduceIte,
    bind, StateT.bind, pure, Except.bind]
  rw [annotPure_eq_coreKnotI hExt checkFuel 0 cv.type s chks jty s₁ chks₁ hAnn hChks]
  dsimp only [Except.bind]
  simp only [hLp, hCR, ↓reduceIte, pure, StateT.pure, Except.pure]

private theorem annotValC_of_pure {feSnap fe : FEnv .anon} {wh : WinHints} (hExt : FEnvExt feSnap fe)
    {cvA : ConstantVal .anon} {value jv : Expr .anon} {s₁ s₂ : CState .anon} {chks₁ chks₂ : List CommitCheck}
    (hBvar : Expr.looseBVarsBounded 0 value = true)
    (hFvar : value.hasFvar = false)
    (hAnn : annotPure feSnap wh checkFuel 0 value s₁ chks₁ = some (jv, s₂, chks₂))
    (hChks : checksHold fe chks₂ = true)
    (hLp : (Expr.allLevelParamsDefinedC cvA.levelParams value &&
            Expr.allLevelParamsDefinedC cvA.levelParams jv) = true)
    (hCR : constsResolveFC fe jv = true) :
    annotValC .verified fe cvA value s₁ = .ok (jv, { s₂ with annotC := {} }) := by
  obtain ⟨hLpV, hLpJ⟩ := Bool.and_eq_true _ _ |>.mp hLp
  unfold annotValC
  simp only [hBvar, hFvar, hLpV, Bool.false_eq_true, ↓reduceIte,
    bind, StateT.bind, pure, Except.bind]
  rw [annotPure_eq_coreKnotI hExt checkFuel 0 value s₁ chks₁ jv s₂ chks₂ hAnn hChks]
  dsimp only [modify, MonadState.modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.bind]
  simp only [hLpJ, hCR, ↓reduceIte, pure, StateT.pure, Except.pure]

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

private def tryKnotThm (feSnap : FEnv .anon) (core : CoreConfig)
    (cv : ConstantVal .anon) (value : Expr .anon)
    (hanc : (Declaration.thmDecl cv value).anchorMismatch? = none) :
    PreAnnotEntry feSnap core (.thmDecl cv value) :=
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

private def tryKnotDefn (feSnap : FEnv .anon) (core : CoreConfig)
    (cv : ConstantVal .anon) (value : Expr .anon) (hint : ReducibilityHint)
    (hanc : (Declaration.defnDecl cv value hint).anchorMismatch? = none)
    (hNat : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = false) :
    PreAnnotEntry feSnap core (.defnDecl cv value hint) :=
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

private def tryKnotOpaq (feSnap : FEnv .anon) (core : CoreConfig)
    (cv : ConstantVal .anon) (value : Expr .anon)
    (hanc : (Declaration.opaqueDecl cv value).anchorMismatch? = none)
    (hCt : cv.name.isCompilerTrustOpaque = false) :
    PreAnnotEntry feSnap core (.opaqueDecl cv value) :=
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

private def tryBlockInd (feSnap : FEnv .anon) (core : CoreConfig)
    (block : List (ConstantInfo .anon)) (nP : Nat)
    (hanc : (Declaration.indDecl block nP).anchorMismatch? = none) :
    PreAnnotEntry feSnap core (.indDecl block nP) :=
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

private def preAnnotOne (feSnap : FEnv .anon) (wh : WinHints) (core : CoreConfig) (pd : Declaration .anon) :
    PreAnnotEntry feSnap core pd :=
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
                match hAnn : annotPure feSnap wh checkFuel 0 cv.type { core } [] with
                | none => tryKnotThm feSnap core cv value hanc
                | some (jty, s₁, chks₁) =>
                  if hLp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
                            Expr.allLevelParamsDefinedC cv.levelParams jty) = true then
                    let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                    match hCol : constsResolveCollectGo feSnap jty {} chks₁ with
                    | some (_, chksFinal) =>
                      .thm cvA value true chksFinal fun ev fe pos pend s hExt hFresh _ hChks hCore => by
                        refine ⟨s₁, (annotPure_core_chks checkFuel 0 cv.type { core } [] jty s₁ chks₁ hAnn).1, ?_⟩
                        have hChks1 : checksHold fe chks₁ = true :=
                          (constsResolveCollectGo_sound jty {} chks₁ _ chksFinal hCol).1 fe hChks
                        have hCR' : constsResolveFC fe jty = true :=
                          constsResolveFC_of_collect hExt hCol hChks
                        rw [annotDeclStep_state_irrel, reset_eq_mk hCore]
                        unfold annotDeclStep
                        rw [hanc]
                        dsimp only
                        unfold annotStepC
                        dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                          CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                        rw [annotConstantValC_of_pure (cv := cv) hExt hFresh hResB hProj hNodup hBvar hFvar
                          hAnn hChks1 hLp hCR']
                    | none =>
                      let tyRes := constsResolveFC feSnap jty
                      .thm cvA value tyRes chks₁ fun ev fe pos pend s hExt hFresh hCR hChks hCore => by
                        refine ⟨s₁, (annotPure_core_chks checkFuel 0 cv.type { core } [] jty s₁ chks₁ hAnn).1, ?_⟩
                        have hCR' : constsResolveFC fe jty = true := by
                          rcases hCR with hty | hlive
                          · exact constsResolveFC_mono hExt hty
                          · exact hlive
                        rw [annotDeclStep_state_irrel, reset_eq_mk hCore]
                        unfold annotDeclStep
                        rw [hanc]
                        dsimp only
                        unfold annotStepC
                        dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                          CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                        rw [annotConstantValC_of_pure (cv := cv) hExt hFresh hResB hProj hNodup hBvar hFvar
                          hAnn hChks hLp hCR']
                  else .fallback
              else .fallback
            else .fallback
          else .fallback
        else .fallback
      else .fallback
    | .defnDecl cv value hint =>
      if hNat : (natOpNames.contains cv.name || natDivModNames.contains cv.name) = false then
        if hResB : reservedBasisNames.contains cv.name = false then
          if hProj : cv.name.isProjFnShape = false then
            if hNodup : LevelParam.nodup cv.levelParams = true then
              if hBvar : Expr.looseBVarsBounded 0 cv.type = true then
                if hFvar : Expr.hasFvar cv.type = false then
                  match hAnn : annotPure feSnap wh checkFuel 0 cv.type { core } [] with
                  | none => tryKnotDefn feSnap core cv value hint hanc hNat
                  | some (jty, s₁, chks₁) =>
                    if hLp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
                              Expr.allLevelParamsDefinedC cv.levelParams jty) = true then
                      let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                      if hVBvar : Expr.looseBVarsBounded 0 value = true then
                        if hVFvar : value.hasFvar = false then
                          match hVAnn : annotPure feSnap wh checkFuel 0 value s₁ chks₁ with
                          | none => tryKnotDefn feSnap core cv value hint hanc hNat
                          | some (jv, s₂, chks₂) =>
                            if hVLp : (Expr.allLevelParamsDefinedC cvA.levelParams value &&
                                       Expr.allLevelParamsDefinedC cvA.levelParams jv) = true then
                              match hColT : constsResolveCollectGo feSnap jty {} chks₂ with
                              | some (seenT, chksT) =>
                                match hColV : constsResolveCollectGo feSnap jv seenT chksT with
                                | some (_, chksFinal) =>
                                  .defn cvA jv hint true true chksFinal
                                    fun ev fe pos pend s hExt hFresh _ _ hChks hCore => by
                                      have hs1 := annotPure_core_chks checkFuel 0 cv.type { core } [] jty s₁ chks₁ hAnn
                                      have hs2 := annotPure_core_chks checkFuel 0 value s₁ chks₁ jv s₂ chks₂ hVAnn
                                      refine ⟨{ s₂ with annotC := {} }, hs2.1.trans hs1.1, ?_⟩
                                      have hST := constsResolveCollectGo_sound jty {} chks₂ seenT chksT hColT
                                      have hSV := constsResolveCollectGo_sound jv seenT chksT _ chksFinal hColV
                                      have hChksT : checksHold fe chksT = true := hSV.1 fe hChks
                                      have hChks2 : checksHold fe chks₂ = true := hST.1 fe hChksT
                                      have hChks1 : checksHold fe chks₁ = true := hs2.2 fe hChks2
                                      have ⟨hfpT, hSeenT⟩ := hST.2 fe hExt (fun _ hx => by simp at hx) hChksT
                                      have hfpV := (hSV.2 fe hExt hSeenT hChks).1
                                      have hCR' : constsResolveFC fe jty = true := by
                                        unfold constsResolveFC; rwa [Expr.resBool_eq]
                                      have hVCR' : constsResolveFC fe jv = true := by
                                        unfold constsResolveFC; rwa [Expr.resBool_eq]
                                      rw [annotDeclStep_state_irrel, reset_eq_mk hCore]
                                      unfold annotDeclStep
                                      rw [hanc]
                                      dsimp only
                                      unfold annotStepC
                                      simp only [hNat, Bool.false_eq_true, ↓reduceIte]
                                      unfold annotValueC
                                      dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                                        CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                                      rw [annotConstantValC_of_pure (cv := cv) hExt hFresh hResB hProj hNodup
                                        hBvar hFvar hAnn hChks1 hLp hCR']
                                      dsimp only [Except.bind]
                                      rw [annotValC_of_pure hExt hVBvar hVFvar hVAnn hChks2 hVLp hVCR']
                                | none =>
                                  let tyRes := constsResolveFC feSnap jty
                                  let valRes := constsResolveFC feSnap jv
                                  .defn cvA jv hint tyRes valRes chks₂
                                    fun ev fe pos pend s hExt hFresh hCR hVCR hChks hCore => by
                                      have hs1 := annotPure_core_chks checkFuel 0 cv.type { core } [] jty s₁ chks₁ hAnn
                                      have hs2 := annotPure_core_chks checkFuel 0 value s₁ chks₁ jv s₂ chks₂ hVAnn
                                      refine ⟨{ s₂ with annotC := {} }, hs2.1.trans hs1.1, ?_⟩
                                      have hChks1 : checksHold fe chks₁ = true := hs2.2 fe hChks
                                      have hCR' : constsResolveFC fe jty = true := by
                                        rcases hCR with hty | hlive
                                        · exact constsResolveFC_mono hExt hty
                                        · exact hlive
                                      have hVCR' : constsResolveFC fe jv = true := by
                                        rcases hVCR with hv | hlive
                                        · exact constsResolveFC_mono hExt hv
                                        · exact hlive
                                      rw [annotDeclStep_state_irrel, reset_eq_mk hCore]
                                      unfold annotDeclStep
                                      rw [hanc]
                                      dsimp only
                                      unfold annotStepC
                                      simp only [hNat, Bool.false_eq_true, ↓reduceIte]
                                      unfold annotValueC
                                      dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                                        CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                                      rw [annotConstantValC_of_pure (cv := cv) hExt hFresh hResB hProj hNodup
                                        hBvar hFvar hAnn hChks1 hLp hCR']
                                      dsimp only [Except.bind]
                                      rw [annotValC_of_pure hExt hVBvar hVFvar hVAnn hChks hVLp hVCR']
                              | none =>
                                let tyRes := constsResolveFC feSnap jty
                                let valRes := constsResolveFC feSnap jv
                                .defn cvA jv hint tyRes valRes chks₂
                                  fun ev fe pos pend s hExt hFresh hCR hVCR hChks hCore => by
                                    have hs1 := annotPure_core_chks checkFuel 0 cv.type { core } [] jty s₁ chks₁ hAnn
                                    have hs2 := annotPure_core_chks checkFuel 0 value s₁ chks₁ jv s₂ chks₂ hVAnn
                                    refine ⟨{ s₂ with annotC := {} }, hs2.1.trans hs1.1, ?_⟩
                                    have hChks1 : checksHold fe chks₁ = true := hs2.2 fe hChks
                                    have hCR' : constsResolveFC fe jty = true := by
                                      rcases hCR with hty | hlive
                                      · exact constsResolveFC_mono hExt hty
                                      · exact hlive
                                    have hVCR' : constsResolveFC fe jv = true := by
                                      rcases hVCR with hv | hlive
                                      · exact constsResolveFC_mono hExt hv
                                      · exact hlive
                                    rw [annotDeclStep_state_irrel, reset_eq_mk hCore]
                                    unfold annotDeclStep
                                    rw [hanc]
                                    dsimp only
                                    unfold annotStepC
                                    simp only [hNat, Bool.false_eq_true, ↓reduceIte]
                                    unfold annotValueC
                                    dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                                      CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                                    rw [annotConstantValC_of_pure (cv := cv) hExt hFresh hResB hProj hNodup
                                      hBvar hFvar hAnn hChks1 hLp hCR']
                                    dsimp only [Except.bind]
                                    rw [annotValC_of_pure hExt hVBvar hVFvar hVAnn hChks hVLp hVCR']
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
    | .opaqueDecl cv value =>
      if hCt : cv.name.isCompilerTrustOpaque = false then
        if hResB : reservedBasisNames.contains cv.name = false then
          if hProj : cv.name.isProjFnShape = false then
            if hNodup : LevelParam.nodup cv.levelParams = true then
              if hBvar : Expr.looseBVarsBounded 0 cv.type = true then
                if hFvar : Expr.hasFvar cv.type = false then
                  match hAnn : annotPure feSnap wh checkFuel 0 cv.type { core } [] with
                  | none => tryKnotOpaq feSnap core cv value hanc hCt
                  | some (jty, s₁, chks₁) =>
                    if hLp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
                              Expr.allLevelParamsDefinedC cv.levelParams jty) = true then
                      let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                      if hVBvar : Expr.looseBVarsBounded 0 value = true then
                        if hVFvar : value.hasFvar = false then
                          match hVAnn : annotPure feSnap wh checkFuel 0 value s₁ chks₁ with
                          | none => tryKnotOpaq feSnap core cv value hanc hCt
                          | some (jv, s₂, chks₂) =>
                            if hVLp : (Expr.allLevelParamsDefinedC cvA.levelParams value &&
                                       Expr.allLevelParamsDefinedC cvA.levelParams jv) = true then
                              let tyRes := constsResolveFC feSnap jty
                              let valRes := constsResolveFC feSnap jv
                              .opaq cvA jv tyRes valRes chks₂
                                fun ev fe pos pend s hExt hFresh hCR hVCR hChks hCore => by
                                  have hs1 := annotPure_core_chks checkFuel 0 cv.type { core } [] jty s₁ chks₁ hAnn
                                  have hs2 := annotPure_core_chks checkFuel 0 value s₁ chks₁ jv s₂ chks₂ hVAnn
                                  refine ⟨{ s₂ with annotC := {} }, hs2.1.trans hs1.1, ?_⟩
                                  have hChks1 : checksHold fe chks₁ = true := hs2.2 fe hChks
                                  have hCR' : constsResolveFC fe jty = true := by
                                    rcases hCR with hty | hlive
                                    · exact constsResolveFC_mono hExt hty
                                    · exact hlive
                                  have hVCR' : constsResolveFC fe jv = true := by
                                    rcases hVCR with hv | hlive
                                    · exact constsResolveFC_mono hExt hv
                                    · exact hlive
                                  rw [annotDeclStep_state_irrel, reset_eq_mk hCore]
                                  unfold annotDeclStep
                                  rw [hanc]
                                  dsimp only
                                  unfold annotStepC
                                  simp only [hCt, Bool.false_eq_true, ↓reduceIte]
                                  unfold annotValueC
                                  dsimp only [resetC, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
                                    CState.reset, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                                  rw [annotConstantValC_of_pure (cv := cv) hExt hFresh hResB hProj hNodup
                                    hBvar hFvar hAnn hChks1 hLp hCR']
                                  dsimp only [Except.bind]
                                  rw [annotValC_of_pure hExt hVBvar hVFvar hVAnn hChks hVLp hVCR']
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
    | .indDecl block nP => tryBlockInd feSnap core block nP hanc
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

private def WorkerPool.dispatch (pool : WorkerPool) (mkAct : Nat → IO Unit) : IO Unit := do
  let mut dones : Array (IO.Promise Unit) := Array.emptyWithCapacity pool.slots.size
  for h : w in [0:pool.slots.size] do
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

private def drainIdxBucket (feView : FEnv .anon) (wh : WinHints) (core : CoreConfig)
    (ds : Array (Declaration .anon)) (idxs : Array Nat) (chunk : Nat)
    (nextRef : IO.Ref Nat) (persist : Bool) :
    Nat → Array (Σ i : Fin ds.size, PreAnnotEntry feView core ds[i]) →
    IO (Array (Σ i : Fin ds.size, PreAnnotEntry feView core ds[i]))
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
            let entry : PreAnnotEntry feView core ds[k] := preAnnotOne feView wh core ds[k]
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
      drainIdxBucket feView wh core ds idxs chunk nextRef persist fuel acc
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
  parNs : Nat := 0
  commitNs : Nat := 0
  flattens : Nat := 0
  thmHits : Nat := 0
  defnHits : Nat := 0
  opaqHits : Nat := 0
  knotThmHits : Nat := 0
  knotDefnHits : Nat := 0
  knotOpaqHits : Nat := 0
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
  fbHasLet : Nat := 0
  fbHasProj : Nat := 0
  fbHasBoth : Nat := 0
  fbPwSameWin : Nat := 0
  fbPwOther : Nat := 0
  fbLetNs : Nat := 0
  fbProjNs : Nat := 0
  fbBothNs : Nat := 0
  fbSwNs : Nat := 0
  fbPwOthNs : Nat := 0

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
    (entries : Array (Option (Σ i : Fin ds.size, PreAnnotEntry feView core ds[i])))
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
      let item? := (entries[k - lo]?).join
      match item? with
      | some ⟨idx, .thm cvA value tyRes chks hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hFresh : (fe.find? cvA.name).isSome = false then
            let okCR : Bool := tyRes || constsResolveFC fe cvA.type
            let okChks : Bool := if okCR then checksHold fe chks else false
            if hBoth : okCR = true ∧ okChks = true then
              have hCR : tyRes = true ∨ constsResolveFC fe cvA.type = true :=
                Bool.or_eq_true _ _ |>.mp hBoth.1
              have hChks : checksHold fe chks = true := by
                have h2 := hBoth.2; simp only [okChks, hBoth.1, ↓reduceIte] at h2; exact h2
              let vis := fe.visibleBelow
              let fe' := fe.push (.thmInfo cvA value)
              let pend' := pend.push ⟨⟨.thm, cvA, value⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hReach.fenvExt hFresh hCR hChks rfl
                exact ⟨s₁, hs₁, hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hChain.push hNone⟩
              let stats' := if phaseLog then { stats with thmHits := stats.thmHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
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
      | some ⟨idx, .defn cvA jv hint tyRes valRes chks hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hFresh : (fe.find? cvA.name).isSome = false then
            let okCR : Bool := tyRes || constsResolveFC fe cvA.type
            let okVCR : Bool := if okCR then valRes || constsResolveFC fe jv else false
            let okChks : Bool := if okVCR then checksHold fe chks else false
            if hAll : okCR = true ∧ okVCR = true ∧ okChks = true then
              have hCR : tyRes = true ∨ constsResolveFC fe cvA.type = true :=
                Bool.or_eq_true _ _ |>.mp hAll.1
              have hVCR : valRes = true ∨ constsResolveFC fe jv = true := by
                have h2 := hAll.2.1
                simp only [okVCR, hAll.1, ↓reduceIte] at h2
                exact Bool.or_eq_true _ _ |>.mp h2
              have hChks : checksHold fe chks = true := by
                have h3 := hAll.2.2
                simp only [okChks, hAll.2.1, ↓reduceIte] at h3
                exact h3
              let vis := fe.visibleBelow
              let fe' := fe.push (.defnInfo cvA jv hint)
              let pend' := pend.push ⟨⟨.defn, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hReach.fenvExt hFresh hCR hVCR hChks rfl
                exact ⟨s₁, hs₁, hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hChain.push hNone⟩
              let stats' := if phaseLog then { stats with defnHits := stats.defnHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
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
      | some ⟨idx, .opaq cvA jv tyRes valRes chks hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hFresh : (fe.find? cvA.name).isSome = false then
            let okCR : Bool := tyRes || constsResolveFC fe cvA.type
            let okVCR : Bool := if okCR then valRes || constsResolveFC fe jv else false
            let okChks : Bool := if okVCR then checksHold fe chks else false
            if hAll : okCR = true ∧ okVCR = true ∧ okChks = true then
              have hCR : tyRes = true ∨ constsResolveFC fe cvA.type = true :=
                Bool.or_eq_true _ _ |>.mp hAll.1
              have hVCR : valRes = true ∨ constsResolveFC fe jv = true := by
                have h2 := hAll.2.1
                simp only [okVCR, hAll.1, ↓reduceIte] at h2
                exact Bool.or_eq_true _ _ |>.mp h2
              have hChks : checksHold fe chks = true := by
                have h3 := hAll.2.2
                simp only [okChks, hAll.2.1, ↓reduceIte] at h3
                exact h3
              let vis := fe.visibleBelow
              let fe' := fe.push (.axiomInfo cvA)
              let pend' := pend.push ⟨⟨.opaque, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hReach.fenvExt hFresh hCR hVCR hChks rfl
                exact ⟨s₁, hs₁, hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hChain.push hNone⟩
              let stats' := if phaseLog then { stats with opaqHits := stats.opaqHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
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
      | some ⟨idx, .knotThm cvA value hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hFresh : (fe.find? cvA.name).isSome = false then
            let okLit : Bool :=
              (natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
              (strLitSnap || (strLitSupportedF fe == strLitSnap))
            if hLit : okLit = true then
              have ⟨hClosed, _, _⟩ := hReach.closedExt_of_ok hLit
              let vis := fe.visibleBelow
              let fe' := fe.push (.thmInfo cvA value)
              let pend' := pend.push ⟨⟨.thm, cvA, value⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hClosed hFresh rfl
                exact ⟨s₁, hs₁, hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hChain.push hNone⟩
              let stats' := if phaseLog then { stats with knotThmHits := stats.knotThmHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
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
          if hFresh : (fe.find? cvA.name).isSome = false then
            let okLit : Bool :=
              (natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
              (strLitSnap || (strLitSupportedF fe == strLitSnap))
            if hLit : okLit = true then
              have ⟨hClosed, _, _⟩ := hReach.closedExt_of_ok hLit
              let vis := fe.visibleBelow
              let fe' := fe.push (.defnInfo cvA jv hint)
              let pend' := pend.push ⟨⟨.defn, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hClosed hFresh rfl
                exact ⟨s₁, hs₁, hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hChain.push hNone⟩
              let stats' := if phaseLog then { stats with knotDefnHits := stats.knotDefnHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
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
      | some ⟨idx, .knotOpaq cvA jv hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hFresh : (fe.find? cvA.name).isSome = false then
            let okLit : Bool :=
              (natLitSnap || (natLitSupportedF fe == natLitSnap)) &&
              (strLitSnap || (strLitSupportedF fe == strLitSnap))
            if hLit : okLit = true then
              have ⟨hClosed, _, _⟩ := hReach.closedExt_of_ok hLit
              let vis := fe.visibleBelow
              let fe' := fe.push (.axiomInfo cvA)
              let pend' := pend.push ⟨⟨.opaque, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hStepCore : ∃ s₁, s₁.core = core ∧
                  annotDeclStep .verified ev (pos, fe, pend) ds[k] { core } =
                    .ok ((pos + 1, fe', pend'), s₁) := by
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend { core } hClosed hFresh rfl
                exact ⟨s₁, hs₁, hPdEq ▸ hst⟩
              have hRun' := installRun_snoc_core hds hRun hStepCore
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hChain.push hNone⟩
              let stats' := if phaseLog then { stats with knotOpaqHits := stats.knotOpaqHits + 1 } else stats
              commitWindow feView natLitSnap strLitSnap lo hi hHi entries phaseLog feOv visOv
                (k + 1) (by omega) hlt st' (hReach.step hStepCore) (hOv.advance hStepCore) stats'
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

private def installSeqLoop (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) :
    (i : Nat) → (hi : i ≤ ds.size) →
    (st : PhaseAState ev ds core i) →
    Except (CheckError .anon × Nat) (InstalledPar ev ds.toList core)
  | i, hi, st =>
    if hlt : i < ds.size then
      match commitStepFallback hlt st st.hChain with
      | .error err => .error err
      | .ok out => installSeqLoop ev ds core (i + 1) hlt out.state
    else
      have hfull : ds.toList.take i = ds.toList :=
        List.take_of_length_le (by simp; omega)
      have hRun : ∃ n s, InstallRun .verified ev ds.toList
          (0, mkFEnv Env.empty, #[]) { core } (n, st.fe, st.pend) s := by
        rcases st.hRun with ⟨s, _, hR⟩
        exact ⟨st.pos, s, hfull ▸ hR⟩
      .ok ⟨⟨st.fe, st.pend, hRun⟩, st.hChain.canon, st.hChain.2.2 List.nodup_nil⟩
termination_by i => ds.size - i

private structure WaveSnap {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} {i : Nat} (st : PhaseAState ev ds core i) where
  feView : FEnv .anon
  feOvNext : FEnv .anon
  visOvNext : Nat
  baseVisNext : Nat
  hEq : IdxEquiv st.fe feView
  hOvNext : OvInv feOvNext visOvNext st.fe
  flattened : Bool

private def installWavesIO (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (pool : WorkerPool) (persist : Bool) (phaseLog : Bool) :
    (i : Nat) → (hi : i ≤ ds.size) →
    (st : PhaseAState ev ds core i) →
    (feOv : FEnv .anon) → (visOv baseVis : Nat) →
    (hOv : OvInv feOv visOv st.fe) →
    (stats : WaveStats) →
    IO (Except (CheckError .anon × Nat) (InstalledPar ev ds.toList core × WaveStats))
  | i, hi, st, feOv, visOv, baseVis, hOv, stats => do
    if hlt : i < ds.size then
      -- Adaptive macro-waves (`256 / 1024 / 2048 / 8192`) with overlay
      -- catch-up for early small windows and full `fe.idx` flatten every 8,192
      -- installed constants, minimizing 32-thread barrier wakeups (~22 waves).
      let winSize :=
        if st.fe.visibleBelow < 1024 then 256
        else if st.fe.visibleBelow < 4096 then 1024
        else if st.fe.visibleBelow < 12288 then 2048
        else 8192
      have hWinPos : 0 < winSize := by
        dsimp only [winSize]; split
        · omega
        · split
          · omega
          · split <;> omega
      let winEnd := min ds.size (i + winSize)
      have hEnd : winEnd ≤ ds.size := Nat.min_le_left _ _
      have hGt : i < winEnd := by dsimp only [winEnd]; omega
      let tMP0 ← if phaseLog then IO.monoNanosNow else pure 0
      let doFlatten := i == 0 || st.fe.visibleBelow - baseVis ≥ 8192
      let snap : WaveSnap st ←
        if doFlatten then do
          let feView : FEnv .anon := { st.fe with env := Env.empty }
          if persist then
            markPersistentAny feView
          let feOvNext : FEnv .anon :=
            { feView with overlay := some (Std.HashMap.emptyWithCapacity 512) }
          have hEq : IdxEquiv st.fe feView := ⟨rfl, fun _ => rfl⟩
          have hovNone : st.fe.overlay = none := by rw [st.hChain.canon]; rfl
          have hOvNext : OvInv feOvNext st.fe.visibleBelow st.fe :=
            ⟨st.fe, st.hChain, PushChain.self st.hChain.canon, rfl,
              IdxEquiv.withEmptyOverlay hovNone 512⟩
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
      let natLitSnap := natLitSupportedF st.fe
      let strLitSnap := strLitSupportedF st.fe
      let wh := WinHints.ofWindow ds i winEnd
      if persist then
        markPersistentAny wh
      let winLen := winEnd - i
      let numW := pool.slots.size
      -- 3-bucket heavy-first worklist: `.indDecl`s at chunk=1 first so heavy
      -- blocks start at t=0, then `.defnDecl`/`.opaqueDecl` at chunk=4, then
      -- cheap `.thmDecl`s at chunk=16 to soak up tail slack.
      let mut indIdxs : Array Nat := #[]
      let mut defnIdxs : Array Nat := #[]
      let mut thmIdxs : Array Nat := #[]
      for k in [i:winEnd] do
        if hk : k < ds.size then
          match ds[k] with
          | .indDecl .. => indIdxs := indIdxs.push k
          | .defnDecl .. | .opaqueDecl .. => defnIdxs := defnIdxs.push k
          | .thmDecl .. => thmIdxs := thmIdxs.push k
          | _ => pure ()
      let tPar0 ← if phaseLog then IO.monoNanosNow else pure 0
      let indRef ← IO.mkRef 0
      let defnRef ← IO.mkRef 0
      let thmRef ← IO.mkRef 0
      let mut resRefs : Array (IO.Ref (Array (Σ idx : Fin ds.size, PreAnnotEntry feView core ds[idx]))) :=
        Array.emptyWithCapacity numW
      for _ in [0:numW] do
        resRefs := resRefs.push (← IO.mkRef #[])
      let indFuel := indIdxs.size + 2
      let defnFuel := defnIdxs.size / 4 + 2
      let thmFuel := thmIdxs.size / 16 + 2
      pool.dispatch fun w => do
        if hw : w < resRefs.size then
          let acc ← drainIdxBucket feView wh core ds indIdxs 1 indRef persist indFuel #[]
          let acc ← drainIdxBucket feView wh core ds defnIdxs 4 defnRef persist defnFuel acc
          let acc ← drainIdxBucket feView wh core ds thmIdxs 16 thmRef persist thmFuel acc
          resRefs[w].set acc
      let mut winArr : Array (Option (Σ idx : Fin ds.size, PreAnnotEntry feView core ds[idx])) :=
        Array.replicate winLen none
      for r in resRefs do
        let arr ← r.modifyGet fun x => (x, #[])
        for item in arr do
          let k := item.1.val
          if i ≤ k && k < winEnd then
            winArr := winArr.set! (k - i) (some item)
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
          let mpDt := tPar0 - tMP0
          { out.stats with
            markPFeNs := out.stats.markPFeNs + (if snap.flattened then mpDt else 0)
            ovMarkNs := out.stats.ovMarkNs + (if snap.flattened then 0 else mpDt)
            flattens := out.stats.flattens + (if snap.flattened then 1 else 0)
            parNs := out.stats.parNs + (tCom0 - tPar0)
            commitNs := out.stats.commitNs + (tCom1 - tCom0)
            windows := out.stats.windows + 1 }
          else out.stats
        installWavesIO ev ds core pool persist phaseLog winEnd hEnd out.state
          snap.feOvNext snap.visOvNext snap.baseVisNext out.hOv stats'
    else
      have hfull : ds.toList.take i = ds.toList :=
        List.take_of_length_le (by simp; omega)
      have hRun : ∃ n s, InstallRun .verified ev ds.toList
          (0, mkFEnv Env.empty, #[]) { core } (n, st.fe, st.pend) s := by
        rcases st.hRun with ⟨s, _, hR⟩
        exact ⟨st.pos, s, hfull ▸ hR⟩
      return .ok (⟨⟨st.fe, st.pend, hRun⟩, st.hChain.canon, st.hChain.2.2 List.nodup_nil⟩, stats)
termination_by i => ds.size - i
decreasing_by exact Nat.sub_lt_sub_left hlt hGt

/-- Wave-parallel Phase A installer: runs `installWavesIO` on a persistent pool of
`workers` dedicated threads (spawned once for all windows) when `workers > 1` and
`ds.size > 256`, otherwise runs tight sequential `installSeqLoop`. -/
def installParIO (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (workers : Nat) (persist : Bool) (phaseLog : Bool := false) :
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
    match installSeqLoop ev ds core 0 (Nat.zero_le _) initSt with
    | .error err => return .error err
    | .ok res =>
      if phaseLog then
        IO.eprintln s!"[whole-fast] phase A (seq) {(← IO.monoMsNow) - t0}ms \
({ds.size} decls, {res.installed.pend.size} pend)"
      return .ok res
  else
    -- Mark `ds` persistent single-threaded BEFORE starting the worker pool so
    -- workers never call `Runtime.markPersistent` concurrently on shared DAG nodes.
    if persist then
      markPersistentAny ds
      markPersistentAny core
    let tMarkDs ← IO.monoMsNow
    let maxWaves := ds.size / 128 + 64
    let pool ← WorkerPool.start workers maxWaves
    let tPool ← IO.monoMsNow
    have hOvInit : OvInv initSt.fe 0 initSt.fe :=
      ⟨initSt.fe, initSt.hChain, PushChain.self initSt.hChain.canon, rfl, ⟨rfl, fun _ => rfl⟩⟩
    let r ← try
      installWavesIO ev ds core pool persist phaseLog 0 (Nat.zero_le _) initSt
        initSt.fe 0 0 hOvInit {}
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
        IO.eprintln s!"[whole-fast] phase A (wave-par {workers}w, {st.windows} win, {st.flattens} flat) {totalMs}ms \
(markP_ds={tMarkDs - t0}ms markP_fe={st.markPFeNs / 1000000}ms ovMark={st.ovMarkNs / 1000000}ms poolStart={tPool - tMarkDs}ms) \
({ds.size} decls, {res.installed.pend.size} pend): \
thmHit={st.thmHits} defnHit={st.defnHits} opaqHit={st.opaqHits} \
knotHit={st.knotThmHits + st.knotDefnHits + st.knotOpaqHits}({st.knotThmHits}t/{st.knotDefnHits}d/{st.knotOpaqHits}o) \
indHit={st.indHits} \
fbThm={st.fbThmN}({st.fbThmNs / 1000000}ms) fbDefn={st.fbDefnN}({st.fbDefnNs / 1000000}ms) \
fbOth={st.fbOtherN}({st.fbOtherNs / 1000000}ms) ind={st.indN}({st.indNs / 1000000}ms) \
fbWhy(let={st.fbHasLet}/{st.fbLetNs / 1000000}ms proj={st.fbHasProj}/{st.fbProjNs / 1000000}ms both={st.fbHasBoth}/{st.fbBothNs / 1000000}ms sameWin={st.fbPwSameWin}/{st.fbSwNs / 1000000}ms pwOth={st.fbPwOther}/{st.fbPwOthNs / 1000000}ms) \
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

private def tierWorker (feEnd : FEnv .anon) (core : CoreConfig) (tasks : Array TierTask)
    (next : IO.Ref Nat) :
    Nat → Array (Σ k : Fin tasks.size, PLift (runTierTask feEnd core tasks[k] = .ok ())) →
    IO (Option (Array (Σ k : Fin tasks.size, PLift (runTierTask feEnd core tasks[k] = .ok ()))))
  | 0, acc => pure (some acc)
  | fuel + 1, acc => do
    let total := tasks.size
    let (lo, hi) ← next.modifyGet fun cur =>
      if cur ≥ total then ((total, total), total)
      else
        let hi := Nat.min total (cur + 4)
        ((cur, hi), hi)
    if lo < hi then
      let mut acc := acc
      for k in [lo:hi] do
        if hk : k < tasks.size then
          match hr : runTierTask feEnd core tasks[k] with
          | .ok () => acc := acc.push ⟨⟨k, hk⟩, ⟨hr⟩⟩
          | .error _ => return none
      tierWorker feEnd core tasks next fuel acc
    else
      pure (some acc)

private def collectTierProofs {feEnd : FEnv .anon} {core : CoreConfig} {tasks : Array TierTask}
    (tab : Array (Option (Σ k : Fin tasks.size, PLift (runTierTask feEnd core tasks[k] = .ok ())))) :
    (i : Nat) → (hAcc : ∀ k (hk : k < tasks.size), k < i → runTierTask feEnd core tasks[k] = .ok ()) →
    Option (PLift (∀ k (hk : k < tasks.size), runTierTask feEnd core tasks[k] = .ok ()))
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
marks `feEnd.idx` persistent, and checks all `valueC`/`sortC` obligations in
parallel across `workers` threads. Falls back to sequential `checkTierC` on any
failure so error diagnostics are 100% preserved. -/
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
      if persist then
        markPersistentAny out.feEnd.idx
        markPersistentAny out.tasks
      let t2 ← IO.monoMsNow
      let next ← IO.mkRef 0
      let nw := Nat.min workers out.tasks.size
      let mut ws := Array.emptyWithCapacity nw
      for _ in [0:nw] do
        ws := ws.push (← IO.asTask (prio := .dedicated)
          (tierWorker out.feEnd core out.tasks next (out.tasks.size + 1) #[]))
      let mut tab : Array (Option (Σ k : Fin out.tasks.size,
          PLift (runTierTask out.feEnd core out.tasks[k] = .ok ()))) :=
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
        | some ⟨hAll⟩ =>
          return .ok ⟨(out.feEnd, out.tsEnd), out.hSound hAll⟩

end Ix.KernelCheck.PhaseAPar
