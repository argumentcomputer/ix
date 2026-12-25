module

public import IxCK.Kernel.Cached.Installed
public import IxCK.Kernel.Tier.Check
import IxCK.Kernel.Verify.Cached.PushChain
import IxCK.Kernel.Verify.Cached.KnotCongr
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

private theorem natLitSupportedF_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    (h : natLitSupportedF fe₁ = true) : natLitSupportedF fe₂ = true := by
  unfold natLitSupportedF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨optPred_mono natIndOk_none hExt _ h.1.1,
          optPred_mono natZeroOk_none hExt _ h.1.2⟩,
         optPred_mono natSuccOk_none hExt _ h.2⟩

private theorem strLitSupportedF_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    (h : strLitSupportedF fe₁ = true) : strLitSupportedF fe₂ = true := by
  unfold strLitSupportedF at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨natLitSupportedF_mono hExt h.1.1.1.1.1.1.1,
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

private theorem constsResolveFP_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂) :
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
  | .fvar _ ty, h => constsResolveFP_mono hExt ty h
  | .app f a, h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨constsResolveFP_mono hExt f h.1, constsResolveFP_mono hExt a h.2⟩
  | .lam ty body _, h | .forallE ty body _, h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨constsResolveFP_mono hExt ty h.1, constsResolveFP_mono hExt body h.2⟩
  | .letE ty val body _, h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨constsResolveFP_mono hExt ty h.1.1, constsResolveFP_mono hExt val h.1.2⟩,
           constsResolveFP_mono hExt body h.2⟩
  | .proj sn _ sub, h => by
    unfold constsResolveFP at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨isSome_mono hExt sn h.1, constsResolveFP_mono hExt sub h.2⟩

theorem constsResolveFC_mono {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {e : Expr .anon} (h : constsResolveFC fe₁ e = true) : constsResolveFC fe₂ e = true := by
  unfold constsResolveFC at h ⊢
  rw [Expr.resBool_eq] at h ⊢
  exact constsResolveFP_mono hExt e h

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

private def annotPurePisWith (fe : FEnv .anon)
    (go : Nat → Expr .anon → CState .anon → Option (Expr .anon × CState .anon)) (d : Nat) :
    Nat → Expr .anon → Nat → Array (Expr .anon) → List (AnnotBinderEntry .anon) →
    CState .anon → Option (Expr .anon × CState .anon)
  | 0, t, k, fvs, stk, s =>
    let to := Expr.instantiateRev t fvs 0
    match go (d + k) to s with
    | none => none
    | some (leaf', s₁) =>
      match typeSortPW fe.find? leaf' with
      | none => none
      | some pw =>
        let cur := Expr.abstractRangeC leaf' d k
        some (annotateBindersOutPure (fun ty b mb => .forallE ty b mb) d (some pw) stk (k - 1) cur, s₁)
  | pfuel + 1, t, k, fvs, stk, s =>
    match t with
    | .forallE ty body mb =>
      let tyo := Expr.instantiateRev ty fvs 0
      match go (d + k) tyo s with
      | none => none
      | some (ty', s₁) =>
        let fv := Expr.fvar (d + k) ty'
        annotPurePisWith fe go d pfuel body (k + 1) (fvs.push fv) ((ty', mb) :: stk) s₁
    | _ =>
      let to := Expr.instantiateRev t fvs 0
      match go (d + k) to s with
      | none => none
      | some (leaf', s₁) =>
        match typeSortPW fe.find? leaf' with
        | none => none
        | some pw =>
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPure (fun ty b mb => .forallE ty b mb) d (some pw) stk (k - 1) cur, s₁)

private def annotPureLamsWith (fe : FEnv .anon)
    (go : Nat → Expr .anon → CState .anon → Option (Expr .anon × CState .anon)) (d : Nat) :
    Nat → Expr .anon → Nat → Array (Expr .anon) → List (AnnotBinderEntry .anon) →
    CState .anon → Option (Expr .anon × CState .anon)
  | 0, t, k, fvs, stk, s =>
    let to := Expr.instantiateRev t fvs 0
    match go (d + k) to s with
    | none => none
    | some (leaf', s₁) =>
      match proofPW fe.find? leaf' with
      | none => none
      | some pw =>
        let cur := Expr.abstractRangeC leaf' d k
        some (annotateBindersOutPure (fun ty b mb => .lam ty b mb) d (some pw) stk (k - 1) cur, s₁)
  | pfuel + 1, t, k, fvs, stk, s =>
    match t with
    | .lam ty body mb =>
      let tyo := Expr.instantiateRev ty fvs 0
      match go (d + k) tyo s with
      | none => none
      | some (ty', s₁) =>
        let fv := Expr.fvar (d + k) ty'
        annotPureLamsWith fe go d pfuel body (k + 1) (fvs.push fv) ((ty', mb) :: stk) s₁
    | _ =>
      let to := Expr.instantiateRev t fvs 0
      match go (d + k) to s with
      | none => none
      | some (leaf', s₁) =>
        match proofPW fe.find? leaf' with
        | none => none
        | some pw =>
          let cur := Expr.abstractRangeC leaf' d k
          some (annotateBindersOutPure (fun ty b mb => .lam ty b mb) d (some pw) stk (k - 1) cur, s₁)

/-- Pure structural mirror of `(coreKnotI .verified fe fuel).annotate` on `.anon`.
Returns `none` on `.letE`, `.proj`, unknown `typeSortPW`/`proofPW`, or errors. -/
private def annotPure (fe : FEnv .anon) : Nat → Nat → Expr .anon →
    CState .anon → Option (Expr .anon × CState .anon)
  | 0, _, _, _ => none
  | fuel + 1, d, e, s =>
    match e with
    | .bvar _ | .sort _ | .const .. => some (e, s)
    | .fvar idx _ => if idx < d then some (e, s) else none
    | .lit (.natVal _) => if natLitSupportedF fe then some (e, s) else none
    | .lit (.strVal _) => if strLitSupportedF fe then some (e, s) else none
    | _ =>
      match s.annotC[e]? with
      | some r => some (r, s)
      | none =>
        let bodyRes : Option (Expr .anon × CState .anon) :=
          match e with
          | .app f a =>
            match annotPure fe fuel d f s with
            | none => none
            | some (f', s₁) =>
              match annotPure fe fuel d a s₁ with
              | none => none
              | some (a', s₂) => some (.app f' a', s₂)
          | .forallE ty body mb =>
            match annotPure fe fuel d ty s with
            | none => none
            | some (ty', s₁) =>
              let fv := Expr.fvar d ty'
              let pfuel := peelFuelTo true s₁.annotC peelFuel body 0
              annotPurePisWith fe (annotPure fe fuel) d pfuel body 1 #[fv] [(ty', mb)] s₁
          | .lam ty body mb =>
            if e.bvarB = 0 then
              match annotPure fe fuel d ty s with
              | none => none
              | some (ty', s₁) =>
                let fv := Expr.fvar d ty'
                let pfuel := peelFuelTo false s₁.annotC peelFuel body 0
                annotPureLamsWith fe (annotPure fe fuel) d pfuel body 1 #[fv] [(ty', mb)] s₁
            else
              match annotPure fe fuel d ty s with
              | none => none
              | some (ty', s₁) =>
                let fv := Expr.fvar d ty'
                let ob := Expr.instantiate1C body fv 0
                match annotPure fe fuel (d + 1) ob s₁ with
                | none => none
                | some (body', s₂) =>
                  let bAbs := Expr.abstract1C body' d
                  if !pwWritten mb.pw then
                    match proofPW fe.find? body' with
                    | some pw => some (.lam ty' bAbs (mb.withPw pw), s₂)
                    | none => none
                  else
                    some (.lam ty' bAbs (mb.withPw mb.pw), s₂)
          | _ => none
        match bodyRes with
        | none => none
        | some (r, s₁) =>
          let mp := s₁.annotC
          let s₁ := { s₁ with annotC := ∅ }
          some (r, { s₁ with annotC := mp.insert e r })

private theorem annotPurePisWith_core {fe : FEnv .anon}
    {go : Nat → Expr .anon → CState .anon → Option (Expr .anon × CState .anon)}
    (hgo : ∀ d e s r s', go d e s = some (r, s') → s'.core = s.core)
    {d : Nat} :
    ∀ pfuel t k fvs stk s r s',
      annotPurePisWith fe go d pfuel t k fvs stk s = some (r, s') → s'.core = s.core
  | 0, t, k, fvs, stk, s, r, s', h => by
    unfold annotPurePisWith at h
    dsimp only at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) s with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', s₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : typeSortPW fe.find? leaf' with
      | none => simp [hpw] at h
      | some pw =>
        rw [hpw] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        exact hgo _ _ _ _ _ hg
  | pfuel + 1, t, k, fvs, stk, s, r, s', h => by
    unfold annotPurePisWith at h
    cases t with
    | forallE ty body mb =>
      dsimp only at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) s with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', s₁⟩ := p
        rw [hg] at h; dsimp only at h
        exact (annotPurePisWith_core hgo pfuel body (k + 1) _ _ s₁ r s' h).trans
          (hgo _ _ _ _ _ hg)
    | _ =>
      dsimp only at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) s with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', s₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : typeSortPW fe.find? leaf' with
        | none => rw [hpw] at h; cases h
        | some pw =>
          rw [hpw] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact hgo _ _ _ _ _ hg

private theorem annotPureLamsWith_core {fe : FEnv .anon}
    {go : Nat → Expr .anon → CState .anon → Option (Expr .anon × CState .anon)}
    (hgo : ∀ d e s r s', go d e s = some (r, s') → s'.core = s.core)
    {d : Nat} :
    ∀ pfuel t k fvs stk s r s',
      annotPureLamsWith fe go d pfuel t k fvs stk s = some (r, s') → s'.core = s.core
  | 0, t, k, fvs, stk, s, r, s', h => by
    unfold annotPureLamsWith at h
    dsimp only at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) s with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', s₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : proofPW fe.find? leaf' with
      | none => simp [hpw] at h
      | some pw =>
        rw [hpw] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        exact hgo _ _ _ _ _ hg
  | pfuel + 1, t, k, fvs, stk, s, r, s', h => by
    unfold annotPureLamsWith at h
    cases t with
    | lam ty body mb =>
      dsimp only at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) s with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', s₁⟩ := p
        rw [hg] at h; dsimp only at h
        exact (annotPureLamsWith_core hgo pfuel body (k + 1) _ _ s₁ r s' h).trans
          (hgo _ _ _ _ _ hg)
    | _ =>
      dsimp only at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) s with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', s₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : proofPW fe.find? leaf' with
        | none => rw [hpw] at h; cases h
        | some pw =>
          rw [hpw] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
          exact hgo _ _ _ _ _ hg

private theorem annotPure_core {fe : FEnv .anon} :
    ∀ fuel d e s r s', annotPure fe fuel d e s = some (r, s') → s'.core = s.core
  | 0, _, _, _, _, _, h => nomatch h
  | fuel + 1, d, e, s, r, s', h => by
    have ih := annotPure_core (fe := fe) fuel
    unfold annotPure at h
    cases e with
    | bvar _ | sort _ | const _ _ =>
      dsimp only at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact congrArg CState.core h.2.symm
    | fvar idx _ =>
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact congrArg CState.core h.2.symm
      · cases h
    | lit l =>
      cases l with
      | natVal _ =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact congrArg CState.core h.2.symm
        · cases h
      | strVal _ =>
        dsimp only at h; split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact congrArg CState.core h.2.symm
        · cases h
    | app f a =>
      dsimp only at h
      cases hmem : s.annotC[Expr.app f a]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact congrArg CState.core h.2.symm
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hf : annotPure fe fuel d f s with
        | none => rw [hf] at h; cases h
        | some pf =>
          obtain ⟨f', s₁⟩ := pf
          rw [hf] at h; dsimp only at h
          cases ha : annotPure fe fuel d a s₁ with
          | none => rw [ha] at h; cases h
          | some pa =>
            obtain ⟨a', s₂⟩ := pa
            rw [ha] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.2]
            exact (ih _ _ _ _ _ ha).trans (ih _ _ _ _ _ hf)
    | forallE ty body mb =>
      dsimp only at h
      cases hmem : s.annotC[Expr.forallE ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact congrArg CState.core h.2.symm
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hty : annotPure fe fuel d ty s with
        | none => rw [hty] at h; cases h
        | some pty =>
          obtain ⟨ty', s₁⟩ := pty
          rw [hty] at h; dsimp only at h
          cases hpi : annotPurePisWith fe (annotPure fe fuel) d
              (peelFuelTo true s₁.annotC peelFuel body 0) body 1 #[Expr.fvar d ty'] [(ty', mb)] s₁ with
          | none => rw [hpi] at h; cases h
          | some ppi =>
            obtain ⟨res, s₂⟩ := ppi
            rw [hpi] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.2]
            exact (annotPurePisWith_core ih _ _ _ _ _ _ _ _ hpi).trans (ih _ _ _ _ _ hty)
    | lam ty body mb =>
      dsimp only at h
      cases hmem : s.annotC[Expr.lam ty body mb]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact congrArg CState.core h.2.symm
      | none =>
        rw [hmem] at h; dsimp only at h
        by_cases hbb : (Expr.lam ty body mb).bvarB = 0
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe fuel d ty s with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', s₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hlm : annotPureLamsWith fe (annotPure fe fuel) d
                (peelFuelTo false s₁.annotC peelFuel body 0) body 1 #[Expr.fvar d ty'] [(ty', mb)] s₁ with
            | none => rw [hlm] at h; cases h
            | some plm =>
              obtain ⟨res, s₂⟩ := plm
              rw [hlm] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.2]
              exact (annotPureLamsWith_core ih _ _ _ _ _ _ _ _ hlm).trans (ih _ _ _ _ _ hty)
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe fuel d ty s with
          | none => rw [hty] at h; cases h
          | some pty =>
            obtain ⟨ty', s₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hb : annotPure fe fuel (d + 1) (Expr.instantiate1C body (Expr.fvar d ty') 0) s₁ with
            | none => rw [hb] at h; cases h
            | some pb =>
              obtain ⟨body', s₂⟩ := pb
              rw [hb] at h; dsimp only at h
              by_cases hpwW : (!pwWritten mb.pw) = true
              · simp only [hpwW, ↓reduceIte] at h
                cases hpw : proofPW fe.find? body' with
                | none => rw [hpw] at h; cases h
                | some pw =>
                  rw [hpw] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rw [← h.2]
                  exact (ih _ _ _ _ _ hb).trans (ih _ _ _ _ _ hty)
              · simp only [hpwW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rw [← h.2]
                exact (ih _ _ _ _ _ hb).trans (ih _ _ _ _ _ hty)
    | letE ty v b n =>
      dsimp only at h
      cases hmem : s.annotC[Expr.letE ty v b n]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact congrArg CState.core h.2.symm
      | none => rw [hmem] at h; cases h
    | proj sn i sub =>
      dsimp only at h
      cases hmem : s.annotC[Expr.proj sn i sub]? with
      | some hit =>
        rw [hmem] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact congrArg CState.core h.2.symm
      | none => rw [hmem] at h; cases h

private theorem annotPurePisWith_eq_core {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {r : CoreFnsI .anon}
    {go : Nat → Expr .anon → CState .anon → Option (Expr .anon × CState .anon)}
    (hgo : ∀ d e s res s', go d e s = some (res, s') → r.annotate d e s = .ok (res, s'))
    {d : Nat} :
    ∀ pfuel t k fvs stk s res s',
      annotPurePisWith fe₁ go d pfuel t k fvs stk s = some (res, s') →
      annotatePisI r fe₂ d pfuel t k fvs stk s = .ok (res, s')
  | 0, t, k, fvs, stk, s, res, s', h => by
    unfold annotPurePisWith at h
    dsimp only at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) s with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', s₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : typeSortPW fe₁.find? leaf' with
      | none => simp [hpw] at h
      | some pw =>
        rw [hpw] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
        dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
          Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ hg]
        dsimp only [Except.bind]
        rw [typeSortPW_mono hExt hpw]
        dsimp only [pure, StateT.pure, Except.pure, Except.bind]
        exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁
  | pfuel + 1, t, k, fvs, stk, s, res, s', h => by
    unfold annotPurePisWith at h
    cases t with
    | forallE ty body mb =>
      dsimp only at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) s with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', s₁⟩ := p
        rw [hg] at h; dsimp only at h
        unfold annotatePisI
        dsimp only [instListRevM, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ hg]
        dsimp only [Except.bind]
        exact annotPurePisWith_eq_core hExt hgo pfuel body (k + 1) _ _ s₁ res s' h
    | _ =>
      dsimp only at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) s with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', s₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : typeSortPW fe₁.find? leaf' with
        | none => rw [hpw] at h; cases h
        | some pw =>
          rw [hpw] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold annotatePisI annotatePisLeafI annotatePisPwI annotPwPiI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ hg]
          dsimp only [Except.bind]
          rw [typeSortPW_mono hExt hpw]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁

private theorem annotPureLamsWith_eq_core {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂)
    {r : CoreFnsI .anon}
    {go : Nat → Expr .anon → CState .anon → Option (Expr .anon × CState .anon)}
    (hgo : ∀ d e s res s', go d e s = some (res, s') → r.annotate d e s = .ok (res, s'))
    {d : Nat} :
    ∀ pfuel t k fvs stk s res s',
      annotPureLamsWith fe₁ go d pfuel t k fvs stk s = some (res, s') →
      annotateLamsI r fe₂ d pfuel t k fvs stk s = .ok (res, s')
  | 0, t, k, fvs, stk, s, res, s', h => by
    unfold annotPureLamsWith at h
    dsimp only at h
    cases hg : go (d + k) (Expr.instantiateRev t fvs 0) s with
    | none => simp [hg] at h
    | some p =>
      obtain ⟨leaf', s₁⟩ := p
      rw [hg] at h; dsimp only at h
      cases hpw : proofPW fe₁.find? leaf' with
      | none => simp [hpw] at h
      | some pw =>
        rw [hpw] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
        dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
          Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ hg]
        dsimp only [Except.bind]
        rw [proofPW_mono hExt hpw]
        dsimp only [pure, StateT.pure, Except.pure, Except.bind]
        exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁
  | pfuel + 1, t, k, fvs, stk, s, res, s', h => by
    unfold annotPureLamsWith at h
    cases t with
    | lam ty body mb =>
      dsimp only at h
      cases hg : go (d + k) (Expr.instantiateRev ty fvs 0) s with
      | none => simp [hg] at h
      | some p =>
        obtain ⟨ty', s₁⟩ := p
        rw [hg] at h; dsimp only at h
        unfold annotateLamsI
        dsimp only [instListRevM, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
        rw [hgo _ _ _ _ _ hg]
        dsimp only [Except.bind]
        exact annotPureLamsWith_eq_core hExt hgo pfuel body (k + 1) _ _ s₁ res s' h
    | _ =>
      dsimp only at h
      cases hg : go (d + k) (Expr.instantiateRev _ fvs 0) s with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨leaf', s₁⟩ := p
        rw [hg] at h; dsimp only at h
        cases hpw : proofPW fe₁.find? leaf' with
        | none => rw [hpw] at h; cases h
        | some pw =>
          rw [hpw] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold annotateLamsI annotateLamsLeafI annotateLamsPwI annotPwLamI
          dsimp only [instListRevM, abstractRangeM, bind, StateT.bind, pure, StateT.pure,
            Except.pure, Except.bind]
          rw [hgo _ _ _ _ _ hg]
          dsimp only [Except.bind]
          rw [proofPW_mono hExt hpw]
          dsimp only [pure, StateT.pure, Except.pure, Except.bind]
          exact annotateBindersOutI_eq_pure _ d (some pw) stk (k - 1) _ s₁

/-- Combined monotonicity and soundness theorem: any `some (res, s')` produced
by `annotPure fe₁` matches `(coreKnotI .verified fe₂ fuel).annotate` for EVERY
extension `fe₂` of `fe₁`. -/
private theorem annotPure_eq_coreKnotI {fe₁ fe₂ : FEnv .anon} (hExt : FEnvExt fe₁ fe₂) :
    ∀ fuel d e s res s',
      annotPure fe₁ fuel d e s = some (res, s') →
      (coreKnotI .verified fe₂ fuel).annotate d e s = .ok (res, s')
  | 0, _, _, _, _, _, h => nomatch h
  | fuel + 1, d, e, s, res, s', h => by
    have ih := annotPure_eq_coreKnotI (fe₁ := fe₁) (fe₂ := fe₂) hExt fuel
    unfold annotPure at h
    show memoAnnotI fe₂ (fun d e => annotateBodyI (coreKnotI .verified fe₂ fuel) fe₂ d e) d e s =
      .ok (res, s')
    cases e with
    | bvar _ | sort _ | const _ _ =>
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | fvar idx ty =>
      dsimp only at h
      unfold memoAnnotI
      by_cases hlt : idx < d
      · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [hlt, pure, StateT.pure, Except.pure]
      · simp [hlt] at h
    | lit l =>
      cases l with
      | natVal _ =>
        dsimp only at h
        unfold memoAnnotI
        by_cases hn : natLitSupportedF fe₁ = true
        · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [natLitSupportedF_mono hExt hn, pure, StateT.pure, Except.pure]
        · simp [hn] at h
      | strVal _ =>
        dsimp only at h
        unfold memoAnnotI
        by_cases hs : strLitSupportedF fe₁ = true
        · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [strLitSupportedF_mono hExt hs, pure, StateT.pure, Except.pure]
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
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hf : annotPure fe₁ fuel d f s with
        | none => simp [hf] at h
        | some pf =>
          obtain ⟨f', s₁⟩ := pf
          rw [hf] at h; dsimp only at h
          cases ha : annotPure fe₁ fuel d a s₁ with
          | none => simp [ha] at h
          | some pa =>
            obtain ⟨a', s₂⟩ := pa
            rw [ha] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            unfold annotateBodyI
            dsimp only [bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
            rw [ih _ _ _ _ _ hf]
            dsimp only [Except.bind]
            rw [ih _ _ _ _ _ ha]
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
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        cases hty : annotPure fe₁ fuel d ty s with
        | none => simp [hty] at h
        | some pty =>
          obtain ⟨ty', s₁⟩ := pty
          rw [hty] at h; dsimp only at h
          cases hpi : annotPurePisWith fe₁ (annotPure fe₁ fuel) d
              (peelFuelTo true s₁.annotC peelFuel body 0) body 1 #[Expr.fvar d ty'] [(ty', mb)] s₁ with
          | none => simp [hpi] at h
          | some ppi =>
            obtain ⟨r₀, s₂⟩ := ppi
            rw [hpi] at h; dsimp only at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            unfold annotateBodyI
            dsimp only [withChain, peelFuelToM, bind, StateT.bind, get, getThe,
              MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
            rw [ih _ _ _ _ _ hty]
            dsimp only [Except.bind]
            rw [annotPurePisWith_eq_core hExt ih _ _ _ _ _ _ _ _ hpi]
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
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | none =>
        rw [hmem] at h; dsimp only at h
        by_cases hbb : (Expr.lam ty body mb).bvarB = 0
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe₁ fuel d ty s with
          | none => simp [hty] at h
          | some pty =>
            obtain ⟨ty', s₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hlm : annotPureLamsWith fe₁ (annotPure fe₁ fuel) d
                (peelFuelTo false s₁.annotC peelFuel body 0) body 1 #[Expr.fvar d ty'] [(ty', mb)] s₁ with
            | none => simp [hlm] at h
            | some plm =>
              obtain ⟨r₀, s₂⟩ := plm
              rw [hlm] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              unfold annotateBodyI
              dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                Except.pure, Except.bind]
              simp only [hbb, ↓reduceIte]
              dsimp only [peelFuelToM, bind, StateT.bind, get, getThe,
                MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, Except.bind]
              rw [ih _ _ _ _ _ hty]
              dsimp only [Except.bind]
              rw [annotPureLamsWith_eq_core hExt ih _ _ _ _ _ _ _ _ hlm]
              rfl
        · simp only [hbb, ↓reduceIte] at h
          cases hty : annotPure fe₁ fuel d ty s with
          | none => simp [hty] at h
          | some pty =>
            obtain ⟨ty', s₁⟩ := pty
            rw [hty] at h; dsimp only at h
            cases hb : annotPure fe₁ fuel (d + 1) (Expr.instantiate1C body (Expr.fvar d ty') 0) s₁ with
            | none => simp [hb] at h
            | some pb =>
              obtain ⟨body', s₂⟩ := pb
              rw [hb] at h; dsimp only at h
              by_cases hpwW : (!pwWritten mb.pw) = true
              · simp only [hpwW, ↓reduceIte] at h
                cases hpw : proofPW fe₁.find? body' with
                | none => simp [hpw] at h
                | some pw =>
                  rw [hpw] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  unfold annotateBodyI
                  dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                    Except.pure, Except.bind]
                  simp only [hbb, ↓reduceIte]
                  dsimp only [inst1M, abstract1M, annotPwLamI,
                    bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                  rw [ih _ _ _ _ _ hty]
                  dsimp only [Except.bind]
                  rw [ih _ _ _ _ _ hb]
                  dsimp only [Except.bind]
                  simp only [hpwW, ↓reduceIte, proofPW_mono hExt hpw,
                    bind, StateT.bind, pure, StateT.pure, StateT.modifyGet, Except.pure, Except.bind]
              · simp only [hpwW, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                unfold annotateBodyI
                dsimp only [withChain, bvarBoundM, bind, StateT.bind, pure, StateT.pure,
                  Except.pure, Except.bind]
                simp only [hbb, ↓reduceIte]
                dsimp only [inst1M, abstract1M,
                  bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind]
                rw [ih _ _ _ _ _ hty]
                dsimp only [Except.bind]
                rw [ih _ _ _ _ _ hb]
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
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | none => rw [hmem] at h; simp at h
    | proj sn i sub =>
      dsimp only at h
      unfold memoAnnotI memoEI
      dsimp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
        pure, StateT.pure, Except.pure, Except.bind]
      cases hmem : s.annotC[Expr.proj sn i sub]? with
      | some hit =>
        rw [hmem] at h; dsimp only at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | none => rw [hmem] at h; simp at h

/-! ## Proof-Carrying Parallel Pre-Annotation (`PreAnnotEntry`) -/

private inductive PreAnnotEntry (feSnap : FEnv .anon) (core : CoreConfig) (pd : Declaration .anon) where
  | thm (cvA : ConstantVal .anon) (value : Expr .anon) (tyRes : Bool)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        FEnvExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        (tyRes = true ∨ constsResolveFC fe cvA.type = true) →
        s.core = core →
        ∃ s₁, s₁.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.thmInfo cvA value),
                  pend.push ⟨⟨.thm, cvA, value⟩, pos, fe.visibleBelow⟩), s₁))
  | defn (cvA : ConstantVal .anon) (jv : Expr .anon) (hint : ReducibilityHint)
      (tyRes valRes : Bool)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        FEnvExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        (tyRes = true ∨ constsResolveFC fe cvA.type = true) →
        (valRes = true ∨ constsResolveFC fe jv = true) →
        s.core = core →
        ∃ s₂, s₂.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.defnInfo cvA jv hint),
                  pend.push ⟨⟨.defn, cvA, jv⟩, pos, fe.visibleBelow⟩), s₂))
  | opaq (cvA : ConstantVal .anon) (jv : Expr .anon) (tyRes valRes : Bool)
      (h : ∀ (ev : Evidences .anon) (fe : FEnv .anon) (pos : Nat)
        (pend : Array (PendingCheck .anon)) (s : CState .anon),
        FEnvExt feSnap fe →
        (fe.find? cvA.name).isSome = false →
        (tyRes = true ∨ constsResolveFC fe cvA.type = true) →
        (valRes = true ∨ constsResolveFC fe jv = true) →
        s.core = core →
        ∃ s₂, s₂.core = core ∧
          annotDeclStep .verified ev (pos, fe, pend) pd s =
            .ok ((pos + 1, fe.push (.axiomInfo cvA),
                  pend.push ⟨⟨.opaque, cvA, jv⟩, pos, fe.visibleBelow⟩), s₂))
  | fallback

private theorem annotConstantValC_of_pure {feSnap fe : FEnv .anon} (hExt : FEnvExt feSnap fe)
    {cv : ConstantVal .anon} {s s₁ : CState .anon} {jty : Expr .anon}
    (hFresh : (fe.find? cv.name).isSome = false)
    (hResB : reservedBasisNames.contains cv.name = false)
    (hProj : cv.name.isProjFnShape = false)
    (hNodup : LevelParam.nodup cv.levelParams = true)
    (hBvar : Expr.looseBVarsBounded 0 cv.type = true)
    (hFvar : Expr.hasFvar cv.type = false)
    (hAnn : annotPure feSnap checkFuel 0 cv.type s = some (jty, s₁))
    (hLp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
            Expr.allLevelParamsDefinedC cv.levelParams jty) = true)
    (hCR : constsResolveFC fe jty = true) :
    annotConstantValC .verified fe cv s = .ok ((⟨cv.name, cv.levelParams, jty⟩, jty), s₁) := by
  unfold annotConstantValC
  simp only [hFresh, hResB, hProj, hNodup, hBvar, hFvar, Bool.false_eq_true, ↓reduceIte,
    bind, StateT.bind, pure, Except.bind]
  rw [annotPure_eq_coreKnotI hExt checkFuel 0 cv.type s jty s₁ hAnn]
  dsimp only [Except.bind]
  simp only [hLp, hCR, ↓reduceIte, pure, StateT.pure, Except.pure]

private theorem annotValC_of_pure {feSnap fe : FEnv .anon} (hExt : FEnvExt feSnap fe)
    {cvA : ConstantVal .anon} {value jv : Expr .anon} {s₁ s₂ : CState .anon}
    (hBvar : Expr.looseBVarsBounded 0 value = true)
    (hFvar : value.hasFvar = false)
    (hAnn : annotPure feSnap checkFuel 0 value s₁ = some (jv, s₂))
    (hLp : (Expr.allLevelParamsDefinedC cvA.levelParams value &&
            Expr.allLevelParamsDefinedC cvA.levelParams jv) = true)
    (hCR : constsResolveFC fe jv = true) :
    annotValC .verified fe cvA value s₁ = .ok (jv, s₂) := by
  unfold annotValC
  simp only [hBvar, hFvar, Bool.false_eq_true, ↓reduceIte,
    bind, StateT.bind, pure, Except.bind]
  rw [annotPure_eq_coreKnotI hExt checkFuel 0 value s₁ jv s₂ hAnn]
  dsimp only [Except.bind]
  simp only [hLp, hCR, ↓reduceIte, pure, StateT.pure, Except.pure]

private theorem reset_eq_mk {s : CState .anon} {core : CoreConfig} (h : s.core = core) :
    s.reset = { core } := by
  unfold CState.reset; rw [h]

private def preAnnotOne (feSnap : FEnv .anon) (core : CoreConfig) (pd : Declaration .anon) :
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
                match hAnn : annotPure feSnap checkFuel 0 cv.type { core } with
                | none => .fallback
                | some (jty, s₁) =>
                  if hLp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
                            Expr.allLevelParamsDefinedC cv.levelParams jty) = true then
                    let tyRes := constsResolveFC feSnap jty
                    let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                    .thm cvA value tyRes fun ev fe pos pend s hExt hFresh hCR hCore => by
                      refine ⟨s₁, annotPure_core checkFuel 0 cv.type { core } jty s₁ hAnn, ?_⟩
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
                        hAnn hLp hCR']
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
                  match hAnn : annotPure feSnap checkFuel 0 cv.type { core } with
                  | none => .fallback
                  | some (jty, s₁) =>
                    if hLp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
                              Expr.allLevelParamsDefinedC cv.levelParams jty) = true then
                      let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                      if hVBvar : Expr.looseBVarsBounded 0 value = true then
                        if hVFvar : value.hasFvar = false then
                          match hVAnn : annotPure feSnap checkFuel 0 value s₁ with
                          | none => .fallback
                          | some (jv, s₂) =>
                            if hVLp : (Expr.allLevelParamsDefinedC cvA.levelParams value &&
                                       Expr.allLevelParamsDefinedC cvA.levelParams jv) = true then
                              let tyRes := constsResolveFC feSnap jty
                              let valRes := constsResolveFC feSnap jv
                              .defn cvA jv hint tyRes valRes
                                fun ev fe pos pend s hExt hFresh hCR hVCR hCore => by
                                  have hs1 : s₁.core = core :=
                                    annotPure_core checkFuel 0 cv.type { core } jty s₁ hAnn
                                  have hs2 : s₂.core = core :=
                                    (annotPure_core checkFuel 0 value s₁ jv s₂ hVAnn).trans hs1
                                  refine ⟨s₂, hs2, ?_⟩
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
                                    hBvar hFvar hAnn hLp hCR']
                                  dsimp only [Except.bind]
                                  rw [annotValC_of_pure hExt hVBvar hVFvar hVAnn hVLp hVCR']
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
                  match hAnn : annotPure feSnap checkFuel 0 cv.type { core } with
                  | none => .fallback
                  | some (jty, s₁) =>
                    if hLp : (Expr.allLevelParamsDefinedC cv.levelParams cv.type &&
                              Expr.allLevelParamsDefinedC cv.levelParams jty) = true then
                      let cvA : ConstantVal .anon := ⟨cv.name, cv.levelParams, jty⟩
                      if hVBvar : Expr.looseBVarsBounded 0 value = true then
                        if hVFvar : value.hasFvar = false then
                          match hVAnn : annotPure feSnap checkFuel 0 value s₁ with
                          | none => .fallback
                          | some (jv, s₂) =>
                            if hVLp : (Expr.allLevelParamsDefinedC cvA.levelParams value &&
                                       Expr.allLevelParamsDefinedC cvA.levelParams jv) = true then
                              let tyRes := constsResolveFC feSnap jty
                              let valRes := constsResolveFC feSnap jv
                              .opaq cvA jv tyRes valRes
                                fun ev fe pos pend s hExt hFresh hCR hVCR hCore => by
                                  have hs1 : s₁.core = core :=
                                    annotPure_core checkFuel 0 cv.type { core } jty s₁ hAnn
                                  have hs2 : s₂.core = core :=
                                    (annotPure_core checkFuel 0 value s₁ jv s₂ hVAnn).trans hs1
                                  refine ⟨s₂, hs2, ?_⟩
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
                                    hBvar hFvar hAnn hLp hCR']
                                  dsimp only [Except.bind]
                                  rw [annotValC_of_pure hExt hVBvar hVFvar hVAnn hVLp hVCR']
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

private def workerLoop (slots : Array (IO.Promise (Option WaveSlot))) : Nat → IO Unit
  | idx =>
    if h : idx < slots.size then do
      match slots[idx].result!.get with
      | none => pure ()
      | some slot =>
        slot.act
        slot.done.resolve ()
        workerLoop slots (idx + 1)
    else pure ()
termination_by idx => slots.size - idx

private structure WorkerPool where
  slots : Array (Array (IO.Promise (Option WaveSlot)))
  waveIdx : IO.Ref Nat
  tasks : Array (Task (Except IO.Error Unit))

private def WorkerPool.start (n maxWaves : Nat) : IO WorkerPool := do
  let cap := maxWaves + 2
  let mut slots := Array.emptyWithCapacity n
  let mut tasks := Array.emptyWithCapacity n
  for _ in [0:n] do
    let mut ws := Array.emptyWithCapacity cap
    for _ in [0:cap] do
      ws := ws.push (← IO.Promise.new)
    let t ← IO.asTask (prio := .dedicated) (workerLoop ws 0)
    slots := slots.push ws
    tasks := tasks.push t
  let waveIdx ← IO.mkRef 0
  return { slots, waveIdx, tasks }

private def WorkerPool.dispatch (pool : WorkerPool) (mkAct : Nat → IO Unit) : IO Unit := do
  let wIdx ← pool.waveIdx.modifyGet fun i => (i, i + 1)
  let mut dones : Array (IO.Promise Unit) := Array.emptyWithCapacity pool.slots.size
  for h : w in [0:pool.slots.size] do
    if hs : wIdx < pool.slots[w].size then
      let done ← IO.Promise.new
      pool.slots[w][wIdx].resolve (some ⟨mkAct w, done⟩)
      dones := dones.push done
    else
      mkAct w
  for d in dones do
    let _ ← IO.wait d.result!

private def WorkerPool.shutdown (pool : WorkerPool) : IO Unit := do
  let wIdx ← pool.waveIdx.get
  for ws in pool.slots do
    if h : wIdx < ws.size then
      ws[wIdx].resolve none
  for t in pool.tasks do
    let _ ← IO.ofExcept (← IO.wait t)

private def preAnnotWorkerLoop (feView : FEnv .anon) (core : CoreConfig)
    (ds : Array (Declaration .anon)) (winEnd : Nat) (persist : Bool)
    (nextRef : IO.Ref Nat) :
    Nat → Array (Σ i : Fin ds.size, PreAnnotEntry feView core ds[i]) →
    IO (Array (Σ i : Fin ds.size, PreAnnotEntry feView core ds[i]))
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let (lo, hi) ← nextRef.modifyGet fun cur =>
      if cur ≥ winEnd then ((winEnd, winEnd), winEnd)
      else
        let hi := Nat.min winEnd (cur + 16)
        ((cur, hi), hi)
    if lo < hi then
      let mut acc := acc
      for k in [lo:hi] do
        if hds : k < ds.size then
          let entry := preAnnotOne feView core ds[k]
          match entry with
          | .fallback => pure ()
          | e =>
            if persist then
              match e with
              | .thm cvA _ _ _ => markPersistentAny cvA
              | .defn cvA jv _ _ _ _ => markPersistentAny cvA; markPersistentAny jv
              | .opaq cvA jv _ _ _ => markPersistentAny cvA; markPersistentAny jv
              | .fallback => pure ()
            acc := acc.push ⟨⟨k, hds⟩, e⟩
      preAnnotWorkerLoop feView core ds winEnd persist nextRef fuel acc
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
  parNs : Nat := 0
  commitNs : Nat := 0
  thmHits : Nat := 0
  defnHits : Nat := 0
  opaqHits : Nat := 0
  fbThmN : Nat := 0
  fbThmNs : Nat := 0
  fbDefnN : Nat := 0
  fbDefnNs : Nat := 0
  fbOtherN : Nat := 0
  fbOtherNs : Nat := 0
  indN : Nat := 0
  indNs : Nat := 0
  windows : Nat := 0

private def commitStepFallback {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} {i : Nat} {base : Env .anon} (hlt : i < ds.size)
    (st : PhaseAState ev ds core i) (hBase : PushChain base st.fe) :
    Except (CheckError .anon × Nat)
      { st' : PhaseAState ev ds core (i + 1) // PushChain base st'.fe } :=
  let pd := ds[i]
  let p := (st.pos, st.fe, st.pend)
  match hstep : annotDeclStepAnon ev p pd { core } with
  | .error err => .error err
  | .ok (p₁, s₁) =>
    if hc : s₁.core = core then
      have htake : ds.toList.take (i + 1) = ds.toList.take i ++ [pd] := by
        have hi' : i < ds.toList.length := by simpa using hlt
        simpa [pd] using List.take_succ_eq_append_getElem hi'
      have hStep' : annotDeclStep .verified ev p pd { core } = .ok (p₁, s₁) :=
        by simpa [annotDeclStepAnon] using hstep
      have hRun' : ∃ s', s'.core = core ∧
          InstallRun .verified ev (ds.toList.take (i + 1))
            (0, mkFEnv Env.empty, #[]) { core } p₁ s' := by
        rcases st.hRun with ⟨s₀, hs₀, hR⟩
        have hStep₀ : annotDeclStep .verified ev p pd s₀ = .ok (p₁, s₁) := by
          rw [annotDeclStep_state_irrel, reset_eq_mk hs₀]; exact hStep'
        exact ⟨s₁, hc, htake ▸ InstallRun.snoc .verified hR hStep₀⟩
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
      .ok ⟨⟨p₁.1, p₁.2.1, p₁.2.2, hRun', hChain'⟩, hBase'⟩
    else
      .error (.internal "phase A: core config mutated", st.pos)

private structure CommitOut (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (feSnap : FEnv .anon) (hi : Nat) where
  state : PhaseAState ev ds core hi
  hStep : PushChain feSnap.env state.fe
  stats : WaveStats

private def commitWindow {ev : Evidences .anon} {ds : Array (Declaration .anon)}
    {core : CoreConfig} {feSnap feView : FEnv .anon}
    (hSnap : PushChain Env.empty feSnap) (hView : feView.find? = feSnap.find?)
    (lo hi : Nat) (hHi : hi ≤ ds.size)
    (entries : Array (Option (Σ i : Fin ds.size, PreAnnotEntry feView core ds[i])))
    (phaseLog : Bool) :
    (k : Nat) → (hk : lo ≤ k) → (hkh : k ≤ hi) →
    (st : PhaseAState ev ds core k) →
    (hStep : PushChain feSnap.env st.fe) →
    (stats : WaveStats) →
    IO (Except (CheckError .anon × Nat) (CommitOut ev ds core feSnap hi))
  | k, hk, hkh, ⟨pos, fe, pend, hRun, hChain⟩, hStep, stats => do
    if hlt : k < hi then
      have hds : k < ds.size := Nat.lt_of_lt_of_le hlt hHi
      have hExtSnap : FEnvExt feSnap fe := FEnvExt.of_pushChain hSnap hStep
      have hExt : FEnvExt feView fe := fun n ci hn => hExtSnap n ci (hView ▸ hn)
      have htake : ds.toList.take (k + 1) = ds.toList.take k ++ [ds[k]] := by
        have hk' : k < ds.toList.length := by simpa using hds
        simpa using List.take_succ_eq_append_getElem hk'
      let item? := (entries[k - lo]?).join
      match item? with
      | some ⟨idx, .thm cvA value tyRes hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hFresh : (fe.find? cvA.name).isSome = false then
            let okCR : Bool := tyRes || constsResolveFC fe cvA.type
            if hOkCR : okCR = true then
              have hCR : tyRes = true ∨ constsResolveFC fe cvA.type = true :=
                Bool.or_eq_true _ _ |>.mp hOkCR
              let vis := fe.visibleBelow
              let fe' := fe.push (.thmInfo cvA value)
              let pend' := pend.push ⟨⟨.thm, cvA, value⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hRun' : ∃ s₁, s₁.core = core ∧
                  InstallRun .verified ev (ds.toList.take (k + 1))
                    (0, mkFEnv Env.empty, #[]) { core } (pos + 1, fe', pend') s₁ := by
                rcases hRun with ⟨s₀, hs₀, hR⟩
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend s₀ hExt hFresh hCR hs₀
                exact ⟨s₁, hs₁, htake ▸ InstallRun.snoc .verified hR (hPdEq ▸ hst)⟩
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hChain.push hNone⟩
              let stats' := if phaseLog then { stats with thmHits := stats.thmHits + 1 } else stats
              commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' (hStep.push hNone) stats'
            else
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
              | .error err => return .error err
              | .ok ⟨st', hStep'⟩ =>
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbThmN := stats.fbThmN + 1, fbThmNs := stats.fbThmNs + dt }
                  else pure stats
                commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
            | .error err => return .error err
            | .ok ⟨st', hStep'⟩ =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with fbThmN := stats.fbThmN + 1, fbThmNs := stats.fbThmNs + dt }
                else pure stats
              commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
          | .error err => return .error err
          | .ok ⟨st', hStep'⟩ =>
            commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats
      | some ⟨idx, .defn cvA jv hint tyRes valRes hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hFresh : (fe.find? cvA.name).isSome = false then
            let okCR : Bool := tyRes || constsResolveFC fe cvA.type
            let okVCR : Bool := if okCR then valRes || constsResolveFC fe jv else false
            if hBoth : okCR = true ∧ okVCR = true then
              have hCR : tyRes = true ∨ constsResolveFC fe cvA.type = true :=
                Bool.or_eq_true _ _ |>.mp hBoth.1
              have hVCR : valRes = true ∨ constsResolveFC fe jv = true := by
                have h2 := hBoth.2
                simp only [okVCR, hBoth.1, ↓reduceIte] at h2
                exact Bool.or_eq_true _ _ |>.mp h2
              let vis := fe.visibleBelow
              let fe' := fe.push (.defnInfo cvA jv hint)
              let pend' := pend.push ⟨⟨.defn, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hRun' : ∃ s₁, s₁.core = core ∧
                  InstallRun .verified ev (ds.toList.take (k + 1))
                    (0, mkFEnv Env.empty, #[]) { core } (pos + 1, fe', pend') s₁ := by
                rcases hRun with ⟨s₀, hs₀, hR⟩
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend s₀ hExt hFresh hCR hVCR hs₀
                exact ⟨s₁, hs₁, htake ▸ InstallRun.snoc .verified hR (hPdEq ▸ hst)⟩
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hChain.push hNone⟩
              let stats' := if phaseLog then { stats with defnHits := stats.defnHits + 1 } else stats
              commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' (hStep.push hNone) stats'
            else
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
              | .error err => return .error err
              | .ok ⟨st', hStep'⟩ =>
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt }
                  else pure stats
                commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
            | .error err => return .error err
            | .ok ⟨st', hStep'⟩ =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt }
                else pure stats
              commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
          | .error err => return .error err
          | .ok ⟨st', hStep'⟩ =>
            commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats
      | some ⟨idx, .opaq cvA jv tyRes valRes hProof⟩ =>
        if hIdxEq : idx.val = k then
          have hPdEq : ds[idx] = ds[k] := by
            rcases idx with ⟨val, isLt⟩; dsimp only at hIdxEq ⊢; subst hIdxEq; rfl
          if hFresh : (fe.find? cvA.name).isSome = false then
            let okCR : Bool := tyRes || constsResolveFC fe cvA.type
            let okVCR : Bool := if okCR then valRes || constsResolveFC fe jv else false
            if hBoth : okCR = true ∧ okVCR = true then
              have hCR : tyRes = true ∨ constsResolveFC fe cvA.type = true :=
                Bool.or_eq_true _ _ |>.mp hBoth.1
              have hVCR : valRes = true ∨ constsResolveFC fe jv = true := by
                have h2 := hBoth.2
                simp only [okVCR, hBoth.1, ↓reduceIte] at h2
                exact Bool.or_eq_true _ _ |>.mp h2
              let vis := fe.visibleBelow
              let fe' := fe.push (.axiomInfo cvA)
              let pend' := pend.push ⟨⟨.opaque, cvA, jv⟩, pos, vis⟩
              have hNone : fe.find? cvA.name = none :=
                Option.not_isSome_iff_eq_none.mp (by simp [hFresh])
              have hRun' : ∃ s₁, s₁.core = core ∧
                  InstallRun .verified ev (ds.toList.take (k + 1))
                    (0, mkFEnv Env.empty, #[]) { core } (pos + 1, fe', pend') s₁ := by
                rcases hRun with ⟨s₀, hs₀, hR⟩
                obtain ⟨s₁, hs₁, hst⟩ := hProof ev fe pos pend s₀ hExt hFresh hCR hVCR hs₀
                exact ⟨s₁, hs₁, htake ▸ InstallRun.snoc .verified hR (hPdEq ▸ hst)⟩
              let st' : PhaseAState ev ds core (k + 1) :=
                ⟨pos + 1, fe', pend', hRun', hChain.push hNone⟩
              let stats' := if phaseLog then { stats with opaqHits := stats.opaqHits + 1 } else stats
              commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' (hStep.push hNone) stats'
            else
              let t0 ← if phaseLog then IO.monoNanosNow else pure 0
              match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
              | .error err => return .error err
              | .ok ⟨st', hStep'⟩ =>
                let stats' ← if phaseLog then do
                    let dt := (← IO.monoNanosNow) - t0
                    pure { stats with fbOtherN := stats.fbOtherN + 1, fbOtherNs := stats.fbOtherNs + dt }
                  else pure stats
                commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats'
          else
            let t0 ← if phaseLog then IO.monoNanosNow else pure 0
            match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
            | .error err => return .error err
            | .ok ⟨st', hStep'⟩ =>
              let stats' ← if phaseLog then do
                  let dt := (← IO.monoNanosNow) - t0
                  pure { stats with fbOtherN := stats.fbOtherN + 1, fbOtherNs := stats.fbOtherNs + dt }
                else pure stats
              commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats'
        else
          match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
          | .error err => return .error err
          | .ok ⟨st', hStep'⟩ =>
            commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats
      | _ =>
        let t0 ← if phaseLog then IO.monoNanosNow else pure 0
        match commitStepFallback hds ⟨pos, fe, pend, hRun, hChain⟩ hStep with
        | .error err => return .error err
        | .ok ⟨st', hStep'⟩ =>
          let stats' ← if phaseLog then do
              let dt := (← IO.monoNanosNow) - t0
              match ds[k] with
              | .indDecl .. => pure { stats with indN := stats.indN + 1, indNs := stats.indNs + dt }
              | .thmDecl .. => pure { stats with fbThmN := stats.fbThmN + 1, fbThmNs := stats.fbThmNs + dt }
              | .defnDecl .. => pure { stats with fbDefnN := stats.fbDefnN + 1, fbDefnNs := stats.fbDefnNs + dt }
              | _ => pure { stats with fbOtherN := stats.fbOtherN + 1, fbOtherNs := stats.fbOtherNs + dt }
            else pure stats
          commitWindow hSnap hView lo hi hHi entries phaseLog (k + 1) (by omega) hlt st' hStep' stats'
    else
      have hEq : k = hi := by omega
      return .ok (hEq ▸ CommitOut.mk ⟨pos, fe, pend, hRun, hChain⟩ hStep stats)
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
      | .ok ⟨st', _⟩ => installSeqLoop ev ds core (i + 1) hlt st'
    else
      have hfull : ds.toList.take i = ds.toList :=
        List.take_of_length_le (by simp; omega)
      have hRun : ∃ n s, InstallRun .verified ev ds.toList
          (0, mkFEnv Env.empty, #[]) { core } (n, st.fe, st.pend) s := by
        rcases st.hRun with ⟨s, _, hR⟩
        exact ⟨st.pos, s, hfull ▸ hR⟩
      .ok ⟨⟨st.fe, st.pend, hRun⟩, st.hChain.canon, st.hChain.2.2 List.nodup_nil⟩
termination_by i => ds.size - i

private def installWavesIO (ev : Evidences .anon) (ds : Array (Declaration .anon))
    (core : CoreConfig) (pool : WorkerPool) (persist : Bool) (phaseLog : Bool) :
    (i : Nat) → (hi : i ≤ ds.size) →
    (st : PhaseAState ev ds core i) →
    (stats : WaveStats) →
    IO (Except (CheckError .anon × Nat) (InstalledPar ev ds.toList core × WaveStats))
  | i, hi, st, stats => do
    if hlt : i < ds.size then
      -- Adaptive window size: smaller early (high hit rate in `Init.Prelude` where
      -- new types are defined often and `fe.idx` is tiny), larger later (`W = 2048`
      -- cuts same-window misses while reusing the persistent worker pool with ~20µs dispatch).
      let winSize :=
        if st.fe.visibleBelow < 2048 then 256
        else if st.fe.visibleBelow < 8192 then 512
        else if st.fe.visibleBelow < 32768 then 1024
        else 2048
      have hWinPos : 0 < winSize := by
        dsimp only [winSize]; split
        · omega
        · split
          · omega
          · split <;> omega
      let winEnd := min ds.size (i + winSize)
      have hEnd : winEnd ≤ ds.size := Nat.min_le_left _ _
      have hGt : i < winEnd := by dsimp only [winEnd]; omega
      let feSnap := st.fe
      let feView : FEnv .anon := ⟨Env.empty, feSnap.idx, feSnap.visibleBelow⟩
      have hView : feView.find? = feSnap.find? := rfl
      let winLen := winEnd - i
      let numW := pool.slots.size
      let tPar0 ← if phaseLog then IO.monoNanosNow else pure 0
      let nextRef ← IO.mkRef i
      let mut resRefs : Array (IO.Ref (Array (Σ idx : Fin ds.size, PreAnnotEntry feView core ds[idx]))) :=
        Array.emptyWithCapacity numW
      for _ in [0:numW] do
        resRefs := resRefs.push (← IO.mkRef #[])
      let fuel := (winLen + 15) / 16 + 2
      pool.dispatch fun w => do
        if hw : w < resRefs.size then
          let arr ← preAnnotWorkerLoop feView core ds winEnd persist nextRef fuel #[]
          resRefs[w].set arr
      let mut winArr : Array (Option (Σ idx : Fin ds.size, PreAnnotEntry feView core ds[idx])) :=
        Array.replicate winLen none
      for r in resRefs do
        let arr ← r.modifyGet fun x => (x, #[])
        for item in arr do
          let k := item.1.val
          if i ≤ k && k < winEnd then
            winArr := winArr.set! (k - i) (some item)
      let tCom0 ← if phaseLog then IO.monoNanosNow else pure 0
      let hStep0 : PushChain feSnap.env st.fe := PushChain.self st.hChain.canon
      match ← commitWindow st.hChain hView i winEnd hEnd winArr phaseLog i (Nat.le_refl _) (Nat.le_of_lt hGt) st hStep0 stats with
      | .error err => return .error err
      | .ok out =>
        let tCom1 ← if phaseLog then IO.monoNanosNow else pure 0
        let stats' := if phaseLog then
          { out.stats with
            parNs := out.stats.parNs + (tCom0 - tPar0)
            commitNs := out.stats.commitNs + (tCom1 - tCom0)
            windows := out.stats.windows + 1 }
          else out.stats
        installWavesIO ev ds core pool persist phaseLog winEnd hEnd out.state stats'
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
    let maxWaves := ds.size / 2048 + 64
    let pool ← WorkerPool.start workers maxWaves
    try
      match ← installWavesIO ev ds core pool persist phaseLog 0 (Nat.zero_le _) initSt {} with
      | .error err => return .error err
      | .ok (res, st) =>
        if phaseLog then
          let totalMs := (← IO.monoMsNow) - t0
          IO.eprintln s!"[whole-fast] phase A (wave-par {workers}w, {st.windows} win) {totalMs}ms \
({ds.size} decls, {res.installed.pend.size} pend): \
thmHit={st.thmHits} defnHit={st.defnHits} opaqHit={st.opaqHits} \
fbThm={st.fbThmN}({st.fbThmNs / 1000000}ms) fbDefn={st.fbDefnN}({st.fbDefnNs / 1000000}ms) \
fbOth={st.fbOtherN}({st.fbOtherNs / 1000000}ms) ind={st.indN}({st.indNs / 1000000}ms) \
parWait={st.parNs / 1000000}ms commit={st.commitNs / 1000000}ms"
        return .ok res
    finally
      pool.shutdown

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
  simp only [coreKnotI_congr hfe, constsResolveFC_congr hfe]

private theorem checkPending_congr_full {fe₁ fe₂ : FEnv .anon} (hfe : fe₁.find? = fe₂.find?)
    (vg : ValueGroup .anon) (pos : Nat) :
    checkPending .verified fe₁ ⟨vg, pos, fe₁.visibleBelow⟩ =
    checkPending .verified fe₂ ⟨vg, pos, fe₂.visibleBelow⟩ := by
  funext s
  unfold checkPending
  have hr1 : fe₁.restrictTo fe₁.visibleBelow = fe₁ := rfl
  have hr2 : fe₂.restrictTo fe₂.visibleBelow = fe₂ := rfl
  simp only [hr1, hr2, coreKnotI_congr hfe, opSIxC_congr hfe, annotValC_congr hfe]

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
  simp only [coreKnotI_congr hfe, opSIxC_congr hfe]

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
      if persist then markPersistentAny out.feEnd.idx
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
