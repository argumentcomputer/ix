import IxCCAiur.InlineFuseProof

/-! # Decidable Side Condition for `inlineFuse_backward`

`IxCC.AiurBackend.InlineFuseProof.inlineFuse_backward` assumes the program invariant
`ProgInlineFuseOk enums fns 0`. This file gives a Boolean checker for it,
`checkInlineFuseSideCond enums fns`, proves it sound
(`checkInlineFuseSideCond_sound`), and restates the backward simulation with the
checker in place of the invariant (`inlineFuse_backward_checked`).

* **Typing** (`ProgWellTyped`): a bidirectional checker, `tcInfer` (inference) and
  `tcCheck` (checking against an expected type), with `tcPat` for patterns. The typing
  judgment `HasTy` is not syntax-directed (a `slice` may have any result length; the
  arguments of a `builtin` and of a `hint` may have any type), so the checker picks
  the obvious type in inference position (for a `slice`, the length `b.getD n - a`) and
  accepts any length in checking position. Soundness: `tcInfer_sound`, `tcCheck_sound`.
* **No shadowing** (`NoLetShadow`): the Boolean mirror `noLetShadowB`, with the
  quantifiers over all names bounded by the list of bound names `boundVarsOf`.
* **Fresh inline prefixes** (`NoPrefixGe 0`): no parameter, variable occurrence, or
  bound name starts with `_i` (`startsInl`), which no `inlinePfx k ++ rest` avoids.
* **Helper signatures** (`HasU32HelperSigs`): evaluated on the four fixed helper names.
* `literalsBounded` and `noInlinableInBoundedCalls` are already Boolean.

Completeness is not claimed; the `#guard`s below exercise the checker on small
programs of the shape `TypedLower` emits. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower (Expr Pat Fn qualified qualifyName)
open IxCC.AiurBackend.TypedRep (u8Ty u32Ty)
open IxCC.AiurBackend.InlineFuse

/-! ## Typing: patterns -/

section TypeCheck

mutual

/-- Check pattern `p` against type `t`, returning the bound variables' types (`PatHasTy`). -/
def tcPat (enums : List Aiur.Generic.EnumDecl) : Pat → Lower.Ty → Option TyEnv
  | .wildcard, _ => some []
  | .literal _, t => if t = .field then some [] else none
  | .bind x, t => some [(x, t)]
  | .tuple ps, t =>
    (match t with
     | .tuple ts => tcPatList enums ps ts
     | _ => none)
  | .array ps, t =>
    (match t with
     | .array te _ => tcPatList enums ps (List.replicate ps.length te)
     | _ => none)
  | .construct ty ctor ps, t =>
    (match ty, t with
     | .named en [], .named en' [] =>
       if en' = en ∧ en ≠ "UInt64::U64" then
         (match findCtorFields enums en ctor with
          | some fts => tcPatList enums ps fts
          | none => none)
       else none
     | _, _ => none)
  | .global .., _ | .load _, _ | .orElse .., _ | .repeat .., _ | .record .., _
  | .constructAs .., _ => none

/-- Check a list of patterns against a list of types (`PatListHasTy`). -/
def tcPatList (enums : List Aiur.Generic.EnumDecl) : List Pat → List Lower.Ty → Option TyEnv
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | p :: ps, t :: ts =>
    (match tcPat enums p t with
     | some Δ1 =>
       (match tcPatList enums ps ts with
        | some Δ2 => some (Δ1 ++ Δ2)
        | none => none)
     | none => none)

end

mutual

theorem tcPat_sound {enums : List Aiur.Generic.EnumDecl} :
    ∀ (p : Pat) (t : Lower.Ty) (Δ : TyEnv), tcPat enums p t = some Δ → PatHasTy enums p t Δ
  | .wildcard, _, _, h => by
    simp only [tcPat] at h
    cases h
    exact .wildcard
  | .literal _, _, _, h => by
    simp only [tcPat] at h
    split at h
    · rename_i ht
      subst ht
      cases h
      exact .literal
    · cases h
  | .bind _, _, _, h => by
    simp only [tcPat] at h
    cases h
    exact .bind
  | .tuple _, _, _, h => by
    simp only [tcPat] at h
    split at h
    · exact .tuple (tcPatList_sound _ _ _ h)
    · cases h
  | .array _, _, _, h => by
    simp only [tcPat] at h
    split at h
    · exact .array (tcPatList_sound _ _ _ h)
    · cases h
  | .construct _ _ _, _, _, h => by
    simp only [tcPat] at h
    split at h
    · split at h
      · rename_i hc
        obtain ⟨rfl, hne⟩ := hc
        split at h
        · exact .construct hne ‹_› (tcPatList_sound _ _ _ h)
        · cases h
      · cases h
    · cases h
  | .global .., _, _, h | .load _, _, _, h | .orElse .., _, _, h | .repeat .., _, _, h
  | .record .., _, _, h | .constructAs .., _, _, h => by
    simp [tcPat] at h
termination_by p _ _ _ => sizeOf p

theorem tcPatList_sound {enums : List Aiur.Generic.EnumDecl} :
    ∀ (ps : List Pat) (ts : List Lower.Ty) (Δ : TyEnv),
      tcPatList enums ps ts = some Δ → PatListHasTy enums ps ts Δ
  | [], [], _, h => by
    simp only [tcPatList] at h
    cases h
    exact .nil
  | [], _ :: _, _, h => by simp [tcPatList] at h
  | _ :: _, [], _, h => by simp [tcPatList] at h
  | _ :: _, _ :: _, _, h => by
    simp only [tcPatList] at h
    split at h
    · split at h
      · cases h
        exact .cons (tcPat_sound _ _ _ ‹_›) (tcPatList_sound _ _ _ ‹_›)
      · cases h
    · cases h
termination_by ps _ _ _ => sizeOf ps

end

/-! ## Typing: expressions -/

/-- The array type of a list of element types that are all equal. -/
def arrayOfTys : List Lower.Ty → Option Lower.Ty
  | [] => none
  | te :: ts => if ts = List.replicate ts.length te then some (.array te (ts.length + 1)) else none

theorem arrayOfTys_sound : ∀ {ts : List Lower.Ty} {t : Lower.Ty}, arrayOfTys ts = some t →
    ∃ te, t = .array te ts.length ∧ ts = List.replicate ts.length te
  | [], _, h => by simp [arrayOfTys] at h
  | te :: _, _, h => by
    simp only [arrayOfTys] at h
    split at h
    · rename_i hrep
      cases h
      exact ⟨te, rfl, congrArg (te :: ·) hrep⟩
    · cases h

mutual

/-- Infer the type of `e` under `Γ`, picking the obvious type where `HasTy` leaves a choice. -/
def tcInfer (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) (Γ : TyEnv) :
    Expr → Option Lower.Ty
  | .literal _ => some .field
  | .var x => Γ.lookup x
  | .tuple xs =>
    (match tcInferList sigs enums Γ xs with
     | some ts => some (.tuple ts)
     | none => none)
  | .array xs =>
    (match tcInferList sigs enums Γ xs with
     | some ts => arrayOfTys ts
     | none => none)
  | .repeat x n =>
    (match tcInfer sigs enums Γ x with
     | some te => some (.array te n)
     | none => none)
  | .index x _ =>
    (match tcInfer sigs enums Γ x with
     | some (.array te _) => some te
     | _ => none)
  | .project x i =>
    (match tcInfer sigs enums Γ x with
     | some (.tuple ts) => ts[i]?
     | _ => none)
  | .slice x a b =>
    (match tcInfer sigs enums Γ x with
     | some (.array te n) => if te = u8Ty then none else some (.array te (b.getD n - a))
     | _ => none)
  | .construct en targs ctor xs =>
    if targs = some [] ∧ en ≠ "UInt32::U32" ∧ en ≠ "UInt32::Compact" ∧ en ≠ "UInt8::U8" ∧
        en ≠ "UInt64::U64" then
      (match findCtorFields enums en ctor with
       | some fts => if tcCheckList sigs enums Γ xs fts then some (.named en []) else none
       | none => none)
    else none
  | .builtin _ xs =>
    (match tcInferList sigs enums Γ xs with
     | some _ => some (.tuple [])
     | none => none)
  | .store x =>
    (match tcInfer sigs enums Γ x with
     | some te => some (.ptr te)
     | none => none)
  | .load x =>
    (match tcInfer sigs enums Γ x with
     | some (.ptr te) => some te
     | _ => none)
  | .hint ty x _ =>
    if isFieldOnlyTy ty then
      (match tcInfer sigs enums Γ x with
       | some _ => some ty
       | none => none)
    else none
  | .neg x => if tcCheck sigs enums Γ x .field then some .field else none
  | .binary _ l r =>
    if tcCheck sigs enums Γ l .field then
      (if tcCheck sigs enums Γ r .field then some .field else none)
    else none
  | .call nm targs xs =>
    if targs = some [] then
      (match sigs (qualifyName nm) with
       | some (ptys, rty) => if tcCheckList sigs enums Γ xs ptys then some rty else none
       | none => none)
    else none
  | .letValue p x b =>
    (match tcInfer sigs enums Γ x with
     | some tx =>
       (match tcPat enums p tx with
        | some Δ => tcInfer sigs enums (Δ ++ Γ) b
        | none => none)
     | none => none)
  | .matchValue s arms =>
    (match tcInfer sigs enums Γ s with
     | some ts => tcInferArms sigs enums Γ ts arms
     | none => none)
  | .global .. | .constructAs .. | .record .. | .member .. | .update .. | .control .. => none

/-- Check `e` against the expected type `t` under `Γ`. -/
def tcCheck (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) (Γ : TyEnv) :
    Expr → Lower.Ty → Bool
  | .literal _, t => decide (t = .field)
  | .var x, t => decide (Γ.lookup x = some t)
  | .tuple xs, t =>
    (match t with
     | .tuple ts => tcCheckList sigs enums Γ xs ts
     | _ => false)
  | .array xs, t =>
    (match t with
     | .array te n => decide (xs.length = n) && tcCheckList sigs enums Γ xs (List.replicate n te)
     | _ => false)
  | .repeat x n, t =>
    (match t with
     | .array te m => decide (n = m) && tcCheck sigs enums Γ x te
     | _ => false)
  | .index x _, t =>
    (match tcInfer sigs enums Γ x with
     | some (.array te _) => decide (te = t)
     | _ => false)
  | .project x i, t =>
    (match tcInfer sigs enums Γ x with
     | some (.tuple ts) => decide (ts[i]? = some t)
     | _ => false)
  | .slice x _ _, t =>
    (match t with
     | .array te _ =>
       (match tcInfer sigs enums Γ x with
        | some (.array te' _) => decide (te' = te ∧ te ≠ u8Ty)
        | _ => false)
     | _ => false)
  | .construct en targs ctor xs, t =>
    if targs = some [] ∧ t = .named en [] ∧ en ≠ "UInt32::U32" ∧ en ≠ "UInt32::Compact" ∧
        en ≠ "UInt8::U8" ∧ en ≠ "UInt64::U64" then
      (match findCtorFields enums en ctor with
       | some fts => tcCheckList sigs enums Γ xs fts
       | none => false)
    else false
  | .builtin _ xs, t =>
    (match tcInferList sigs enums Γ xs with
     | some _ => decide (t = .tuple [])
     | none => false)
  | .store x, t =>
    (match t with
     | .ptr te => tcCheck sigs enums Γ x te
     | _ => false)
  | .load x, t => tcCheck sigs enums Γ x (.ptr t)
  | .hint ty x _, t =>
    (match tcInfer sigs enums Γ x with
     | some _ => decide (ty = t) && isFieldOnlyTy t
     | none => false)
  | .neg x, t => decide (t = .field) && tcCheck sigs enums Γ x .field
  | .binary _ l r, t =>
    decide (t = .field) && (tcCheck sigs enums Γ l .field && tcCheck sigs enums Γ r .field)
  | .call nm targs xs, t =>
    if targs = some [] then
      (match sigs (qualifyName nm) with
       | some (ptys, rty) => decide (rty = t) && tcCheckList sigs enums Γ xs ptys
       | none => false)
    else false
  | .letValue p x b, t =>
    (match tcInfer sigs enums Γ x with
     | some tx =>
       (match tcPat enums p tx with
        | some Δ => tcCheck sigs enums (Δ ++ Γ) b t
        | none => false)
     | none => false)
  | .matchValue s arms, t =>
    (match tcInfer sigs enums Γ s with
     | some ts => tcCheckArms sigs enums Γ ts arms t
     | none => false)
  | .global .., _ | .constructAs .., _ | .record .., _ | .member .., _ | .update .., _
  | .control .., _ => false

/-- Infer the types of a list of expressions. -/
def tcInferList (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) (Γ : TyEnv) :
    List Expr → Option (List Lower.Ty)
  | [] => some []
  | x :: xs =>
    (match tcInfer sigs enums Γ x with
     | some t =>
       (match tcInferList sigs enums Γ xs with
        | some ts => some (t :: ts)
        | none => none)
     | none => none)

/-- Check a list of expressions against a list of types. -/
def tcCheckList (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) (Γ : TyEnv) :
    List Expr → List Lower.Ty → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, t :: ts => tcCheck sigs enums Γ x t && tcCheckList sigs enums Γ xs ts

/-- Check match arms on a scrutinee of type `ts` against the result type `tb`. -/
def tcCheckArms (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) (Γ : TyEnv)
    (ts : Lower.Ty) : List (Pat × Expr) → Lower.Ty → Bool
  | [], _ => true
  | (p, b) :: rest, tb =>
    (match tcPat enums p ts with
     | some Δ => tcCheck sigs enums (Δ ++ Γ) b tb && tcCheckArms sigs enums Γ ts rest tb
     | none => false)

/-- Infer the result type of match arms from the first arm, then check the rest. -/
def tcInferArms (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) (Γ : TyEnv)
    (ts : Lower.Ty) : List (Pat × Expr) → Option Lower.Ty
  | [] => none
  | (p, b) :: rest =>
    (match tcPat enums p ts with
     | some Δ =>
       (match tcInfer sigs enums (Δ ++ Γ) b with
        | some tb => if tcCheckArms sigs enums Γ ts rest tb then some tb else none
        | none => none)
     | none => none)

end

mutual

theorem tcInfer_sound {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ (Γ : TyEnv) (e : Expr) (t : Lower.Ty),
      tcInfer sigs enums Γ e = some t → HasTy sigs enums Γ e t
  | _, .literal _, _, h => by
    simp only [tcInfer] at h
    cases h
    exact .literal
  | _, .var _, _, h => by
    simp only [tcInfer] at h
    exact .var h
  | _, .tuple _, _, h => by
    simp only [tcInfer] at h
    split at h
    · cases h
      exact .tuple (tcInferList_sound _ _ _ ‹_›)
    · cases h
  | Γ, .array xs, _, h => by
    simp only [tcInfer] at h
    split at h
    · obtain ⟨te, rfl, hrep⟩ := arrayOfTys_sound h
      have hl := tcInferList_sound Γ xs _ ‹_›
      have hlen := hl.length_eq
      rw [hrep] at hl
      exact .array hlen hl
    · cases h
  | _, .repeat _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · cases h
      exact .repeat (tcInfer_sound _ _ _ ‹_›)
    · cases h
  | _, .index _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · cases h
      exact .index (tcInfer_sound _ _ _ ‹_›)
    · cases h
  | _, .project _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · exact .project (tcInfer_sound _ _ _ ‹_›) h
    · cases h
  | _, .slice _ _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · split at h
      · cases h
      · rename_i hne
        cases h
        exact .slice hne (tcInfer_sound _ _ _ ‹_›)
    · cases h
  | _, .construct _ _ _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, h1, h2, h3, h4⟩ := hc
      split at h
      · split at h
        · cases h
          exact .construct h1 h2 h3 h4 ‹_› (tcCheckList_sound _ _ _ ‹_›)
        · cases h
      · cases h
    · cases h
  | _, .builtin _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · cases h
      exact .builtin (tcInferList_sound _ _ _ ‹_›)
    · cases h
  | _, .store _, _, h => by
    simp only [tcInfer] at h
    split at h
    · cases h
      exact .store (tcInfer_sound _ _ _ ‹_›)
    · cases h
  | _, .load _, _, h => by
    simp only [tcInfer] at h
    split at h
    · cases h
      exact .load (tcInfer_sound _ _ _ ‹_›)
    · cases h
  | _, .hint _ _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · rename_i hfo
      split at h
      · cases h
        exact .hint hfo (tcInfer_sound _ _ _ ‹_›)
      · cases h
    · cases h
  | _, .neg _, _, h => by
    simp only [tcInfer] at h
    split at h
    · rename_i hx
      cases h
      exact .neg (tcCheck_sound _ _ _ hx)
    · cases h
  | _, .binary _ _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · rename_i hl
      split at h
      · rename_i hr
        cases h
        exact .binary (tcCheck_sound _ _ _ hl) (tcCheck_sound _ _ _ hr)
      · cases h
    · cases h
  | _, .call _ _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · rename_i ht
      subst ht
      split at h
      · split at h
        · cases h
          exact .call ‹_› (tcCheckList_sound _ _ _ ‹_›)
        · cases h
      · cases h
    · cases h
  | _, .letValue _ _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · split at h
      · exact .letValue (tcInfer_sound _ _ _ ‹_›) (tcPat_sound _ _ _ ‹_›) (tcInfer_sound _ _ _ h)
      · cases h
    · cases h
  | _, .matchValue _ _, _, h => by
    simp only [tcInfer] at h
    split at h
    · exact .matchValue (tcInfer_sound _ _ _ ‹_›) (tcInferArms_sound _ _ _ _ h)
    · cases h
  | _, .global .., _, h | _, .constructAs .., _, h | _, .record .., _, h | _, .member .., _, h
  | _, .update .., _, h | _, .control .., _, h => by
    simp [tcInfer] at h
termination_by _ e _ _ => sizeOf e

theorem tcCheck_sound {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ (Γ : TyEnv) (e : Expr) (t : Lower.Ty),
      tcCheck sigs enums Γ e t = true → HasTy sigs enums Γ e t
  | _, .literal _, _, h => by
    simp only [tcCheck, decide_eq_true_eq] at h
    subst h
    exact .literal
  | _, .var _, _, h => by
    simp only [tcCheck, decide_eq_true_eq] at h
    exact .var h
  | _, .tuple _, _, h => by
    simp only [tcCheck] at h
    split at h
    · exact .tuple (tcCheckList_sound _ _ _ h)
    · cases h
  | _, .array _, _, h => by
    simp only [tcCheck] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact .array h.1 (tcCheckList_sound _ _ _ h.2)
    · cases h
  | _, .repeat _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hx⟩ := h
      exact .repeat (tcCheck_sound _ _ _ hx)
    · cases h
  | _, .index _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · simp only [decide_eq_true_eq] at h
      subst h
      exact .index (tcInfer_sound _ _ _ ‹_›)
    · cases h
  | _, .project _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · simp only [decide_eq_true_eq] at h
      exact .project (tcInfer_sound _ _ _ ‹_›) h
    · cases h
  | _, .slice _ _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · split at h
      · simp only [decide_eq_true_eq] at h
        obtain ⟨rfl, hne⟩ := h
        exact .slice hne (tcInfer_sound _ _ _ ‹_›)
      · cases h
    · cases h
  | _, .construct _ _ _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, h1, h2, h3, h4⟩ := hc
      split at h
      · exact .construct h1 h2 h3 h4 ‹_› (tcCheckList_sound _ _ _ h)
      · cases h
    · cases h
  | _, .builtin _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · simp only [decide_eq_true_eq] at h
      subst h
      exact .builtin (tcInferList_sound _ _ _ ‹_›)
    · cases h
  | _, .store _, _, h => by
    simp only [tcCheck] at h
    split at h
    · exact .store (tcCheck_sound _ _ _ h)
    · cases h
  | _, .load _, _, h => by
    simp only [tcCheck] at h
    exact .load (tcCheck_sound _ _ _ h)
  | _, .hint _ _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hfo⟩ := h
      exact .hint hfo (tcInfer_sound _ _ _ ‹_›)
    · cases h
  | _, .neg _, _, h => by
    simp only [tcCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hx⟩ := h
    exact .neg (tcCheck_sound _ _ _ hx)
  | _, .binary _ _ _, _, h => by
    simp only [tcCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hl, hr⟩ := h
    exact .binary (tcCheck_sound _ _ _ hl) (tcCheck_sound _ _ _ hr)
  | _, .call _ _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · rename_i ht
      subst ht
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, hl⟩ := h
        exact .call ‹_› (tcCheckList_sound _ _ _ hl)
      · cases h
    · cases h
  | _, .letValue _ _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · split at h
      · exact .letValue (tcInfer_sound _ _ _ ‹_›) (tcPat_sound _ _ _ ‹_›) (tcCheck_sound _ _ _ h)
      · cases h
    · cases h
  | _, .matchValue _ _, _, h => by
    simp only [tcCheck] at h
    split at h
    · exact .matchValue (tcInfer_sound _ _ _ ‹_›) (tcCheckArms_sound _ _ _ _ h)
    · cases h
  | _, .global .., _, h | _, .constructAs .., _, h | _, .record .., _, h | _, .member .., _, h
  | _, .update .., _, h | _, .control .., _, h => by
    simp [tcCheck] at h
termination_by _ e _ _ => sizeOf e

theorem tcInferList_sound {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ (Γ : TyEnv) (xs : List Expr) (ts : List Lower.Ty),
      tcInferList sigs enums Γ xs = some ts → HasTyList sigs enums Γ xs ts
  | _, [], _, h => by
    simp only [tcInferList] at h
    cases h
    exact .nil
  | _, _ :: _, _, h => by
    simp only [tcInferList] at h
    split at h
    · split at h
      · cases h
        exact .cons (tcInfer_sound _ _ _ ‹_›) (tcInferList_sound _ _ _ ‹_›)
      · cases h
    · cases h
termination_by _ xs _ _ => sizeOf xs

theorem tcCheckList_sound {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ (Γ : TyEnv) (xs : List Expr) (ts : List Lower.Ty),
      tcCheckList sigs enums Γ xs ts = true → HasTyList sigs enums Γ xs ts
  | _, [], [], _ => .nil
  | _, [], _ :: _, h => by simp [tcCheckList] at h
  | _, _ :: _, [], h => by simp [tcCheckList] at h
  | _, _ :: _, _ :: _, h => by
    simp only [tcCheckList, Bool.and_eq_true] at h
    exact .cons (tcCheck_sound _ _ _ h.1) (tcCheckList_sound _ _ _ h.2)
termination_by _ xs _ _ => sizeOf xs

theorem tcCheckArms_sound {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ (Γ : TyEnv) (ts : Lower.Ty) (arms : List (Pat × Expr)) (tb : Lower.Ty),
      tcCheckArms sigs enums Γ ts arms tb = true → HasTyArms sigs enums Γ ts arms tb
  | _, _, [], _, _ => .nil
  | _, _, (_, _) :: _, _, h => by
    simp only [tcCheckArms] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact .cons (tcPat_sound _ _ _ ‹_›) (tcCheck_sound _ _ _ h.1) (tcCheckArms_sound _ _ _ _ h.2)
    · cases h
termination_by _ _ arms _ _ => sizeOf arms

theorem tcInferArms_sound {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ (Γ : TyEnv) (ts : Lower.Ty) (arms : List (Pat × Expr)) (tb : Lower.Ty),
      tcInferArms sigs enums Γ ts arms = some tb → HasTyArms sigs enums Γ ts arms tb
  | _, _, [], _, h => by simp [tcInferArms] at h
  | _, _, (_, _) :: _, _, h => by
    simp only [tcInferArms] at h
    split at h
    · split at h
      · split at h
        · cases h
          exact .cons (tcPat_sound _ _ _ ‹_›) (tcInfer_sound _ _ _ ‹_›)
            (tcCheckArms_sound _ _ _ _ ‹_›)
        · cases h
      · cases h
    · cases h
termination_by _ _ arms _ _ => sizeOf arms

end

end TypeCheck

/-! ## Bound and occurring variable names -/

section Names

mutual

/-- Every name bound by a `let` or `match` pattern inside `e` (mirrors `hasBoundVar`). -/
def boundVarsOf : Expr → List String
  | .letValue p x b => patBoundVars p ++ (boundVarsOf x ++ boundVarsOf b)
  | .matchValue x arms => boundVarsOf x ++ boundVarsOfArms arms
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => boundVarsOfList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => boundVarsOf x
  | .binary _ x y => boundVarsOf x ++ boundVarsOf y
  | .literal _ | .var _ | .global _ _ | .control _ _ => []

def boundVarsOfList : List Expr → List String
  | [] => []
  | x :: xs => boundVarsOf x ++ boundVarsOfList xs

def boundVarsOfArms : List (Pat × Expr) → List String
  | [] => []
  | (p, b) :: rest => patBoundVars p ++ (boundVarsOf b ++ boundVarsOfArms rest)

end

mutual

/-- Every name occurring as a variable inside `e`, free or not (covers `hasFreeVar`). -/
def varOccs : Expr → List String
  | .var x => [x]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => varOccsList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => varOccs x
  | .binary _ x y => varOccs x ++ varOccs y
  | .letValue _ x b => varOccs x ++ varOccs b
  | .matchValue x arms => varOccs x ++ varOccsArms arms
  | .literal _ | .global _ _ | .control _ _ => []

def varOccsList : List Expr → List String
  | [] => []
  | x :: xs => varOccs x ++ varOccsList xs

def varOccsArms : List (Pat × Expr) → List String
  | [] => []
  | (_, b) :: rest => varOccs b ++ varOccsArms rest

end

mutual

theorem mem_boundVarsOf {v : String} : ∀ {e : Expr}, hasBoundVar v e = true → v ∈ boundVarsOf e
  | .letValue _ _ _, h => by
    simp only [hasBoundVar, Bool.or_eq_true] at h
    simp only [boundVarsOf, List.mem_append]
    rcases h with (hp | hx) | hb
    · exact Or.inl (List.contains_iff_mem.mp hp)
    · exact Or.inr (Or.inl (mem_boundVarsOf hx))
    · exact Or.inr (Or.inr (mem_boundVarsOf hb))
  | .matchValue _ _, h => by
    simp only [hasBoundVar, Bool.or_eq_true] at h
    simp only [boundVarsOf, List.mem_append]
    rcases h with hx | ha
    · exact Or.inl (mem_boundVarsOf hx)
    · exact Or.inr (mem_boundVarsOfArms ha)
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h | .call _ _ _, h => by
    simp only [hasBoundVar] at h
    simp only [boundVarsOf]
    exact mem_boundVarsOfList h
  | .repeat _ _, h | .index _ _, h | .slice _ _ _, h | .member _ _, h | .project _ _, h
  | .store _, h | .load _, h | .hint _ _ _, h | .neg _, h => by
    simp only [hasBoundVar] at h
    simp only [boundVarsOf]
    exact mem_boundVarsOf h
  | .binary _ _ _, h => by
    simp only [hasBoundVar, Bool.or_eq_true] at h
    simp only [boundVarsOf, List.mem_append]
    rcases h with hx | hy
    · exact Or.inl (mem_boundVarsOf hx)
    · exact Or.inr (mem_boundVarsOf hy)
  | .literal _, h | .var _, h | .global _ _, h | .control _ _, h => by
    simp [hasBoundVar] at h
termination_by e _ => sizeOf e

theorem mem_boundVarsOfList {v : String} :
    ∀ {xs : List Expr}, hasBoundVarList v xs = true → v ∈ boundVarsOfList xs
  | [], h => by simp [hasBoundVarList] at h
  | _ :: _, h => by
    simp only [hasBoundVarList, Bool.or_eq_true] at h
    simp only [boundVarsOfList, List.mem_append]
    rcases h with hx | hxs
    · exact Or.inl (mem_boundVarsOf hx)
    · exact Or.inr (mem_boundVarsOfList hxs)
termination_by xs _ => sizeOf xs

theorem mem_boundVarsOfArms {v : String} :
    ∀ {arms : List (Pat × Expr)}, hasBoundVarArms v arms = true → v ∈ boundVarsOfArms arms
  | [], h => by simp [hasBoundVarArms] at h
  | (_, _) :: _, h => by
    simp only [hasBoundVarArms, Bool.or_eq_true] at h
    simp only [boundVarsOfArms, List.mem_append]
    rcases h with (hp | hb) | hr
    · exact Or.inl (List.contains_iff_mem.mp hp)
    · exact Or.inr (Or.inl (mem_boundVarsOf hb))
    · exact Or.inr (Or.inr (mem_boundVarsOfArms hr))
termination_by arms _ => sizeOf arms

end

mutual

theorem mem_varOccs {v : String} : ∀ {e : Expr}, hasFreeVar v e = true → v ∈ varOccs e
  | .var _, h => by
    simp only [hasFreeVar, beq_iff_eq] at h
    simp only [varOccs, List.mem_singleton]
    exact h.symm
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h | .call _ _ _, h => by
    simp only [hasFreeVar] at h
    simp only [varOccs]
    exact mem_varOccsList h
  | .repeat _ _, h | .index _ _, h | .slice _ _ _, h | .member _ _, h | .project _ _, h
  | .store _, h | .load _, h | .hint _ _ _, h | .neg _, h => by
    simp only [hasFreeVar] at h
    simp only [varOccs]
    exact mem_varOccs h
  | .binary _ _ _, h => by
    simp only [hasFreeVar, Bool.or_eq_true] at h
    simp only [varOccs, List.mem_append]
    rcases h with hx | hy
    · exact Or.inl (mem_varOccs hx)
    · exact Or.inr (mem_varOccs hy)
  | .letValue _ _ _, h => by
    simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [varOccs, List.mem_append]
    rcases h with hx | ⟨_, hb⟩
    · exact Or.inl (mem_varOccs hx)
    · exact Or.inr (mem_varOccs hb)
  | .matchValue _ _, h => by
    simp only [hasFreeVar, Bool.or_eq_true] at h
    simp only [varOccs, List.mem_append]
    rcases h with hx | ha
    · exact Or.inl (mem_varOccs hx)
    · exact Or.inr (mem_varOccsArms ha)
  | .literal _, h | .global _ _, h | .control _ _, h => by
    simp [hasFreeVar] at h
termination_by e _ => sizeOf e

theorem mem_varOccsList {v : String} :
    ∀ {xs : List Expr}, hasFreeVarList v xs = true → v ∈ varOccsList xs
  | [], h => by simp [hasFreeVarList] at h
  | _ :: _, h => by
    simp only [hasFreeVarList, Bool.or_eq_true] at h
    simp only [varOccsList, List.mem_append]
    rcases h with hx | hxs
    · exact Or.inl (mem_varOccs hx)
    · exact Or.inr (mem_varOccsList hxs)
termination_by xs _ => sizeOf xs

theorem mem_varOccsArms {v : String} :
    ∀ {arms : List (Pat × Expr)}, hasFreeVarArms v arms = true → v ∈ varOccsArms arms
  | [], h => by simp [hasFreeVarArms] at h
  | (_, _) :: _, h => by
    simp only [hasFreeVarArms, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [varOccsArms, List.mem_append]
    rcases h with ⟨_, hb⟩ | hr
    · exact Or.inl (mem_varOccs hb)
    · exact Or.inr (mem_varOccsArms hr)
termination_by arms _ => sizeOf arms

end

end Names

/-! ## No shadowing -/

section NoShadow

mutual

/-- Boolean mirror of `NoLetShadow`, quantifying over the bound names `boundVarsOf`. -/
def noLetShadowB (scope : List String) : Expr → Bool
  | .literal _ | .var _ | .global _ _ | .control _ _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => noLetShadowListB scope xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => noLetShadowB scope x
  | .binary _ l r =>
    decide (∀ v ∈ boundVarsOf l, hasBoundVar v r = false) &&
      (noLetShadowB scope l && noLetShadowB scope r)
  | .letValue p x b =>
    decide (∀ v ∈ patBoundVars p, v ∉ scope) &&
      (decide (∀ v ∈ boundVarsOf x, v ∉ patBoundVars p ∧ hasBoundVar v b = false) &&
        (noLetShadowB scope x && noLetShadowB (patBoundVars p ++ scope) b))
  | .matchValue s arms => noLetShadowB scope s && noLetShadowArmsB scope arms

def noLetShadowListB (scope : List String) : List Expr → Bool
  | [] => true
  | x :: xs =>
    decide (∀ v ∈ boundVarsOf x, hasBoundVarList v xs = false) &&
      (noLetShadowB scope x && noLetShadowListB scope xs)

def noLetShadowArmsB (scope : List String) : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest =>
    decide (∀ v ∈ patBoundVars p, v ∉ scope) &&
      (noLetShadowB (patBoundVars p ++ scope) b && noLetShadowArmsB scope rest)

end

mutual

theorem noLetShadowB_sound :
    ∀ {scope : List String} {e : Expr}, noLetShadowB scope e = true → NoLetShadow scope e
  | _, .literal _, _ | _, .var _, _ | _, .global _ _, _ | _, .control _ _, _ => trivial
  | _, .tuple _, h | _, .array _, h | _, .construct _ _ _ _, h | _, .constructAs _ _ _ _, h
  | _, .record _ _, h | _, .update _ _, h | _, .builtin _ _, h | _, .call _ _ _, h => by
    simp only [noLetShadowB] at h
    have hxs := noLetShadowListB_sound h
    exact hxs
  | _, .repeat _ _, h | _, .index _ _, h | _, .slice _ _ _, h | _, .member _ _, h
  | _, .project _ _, h | _, .store _, h | _, .load _, h | _, .hint _ _ _, h | _, .neg _, h => by
    simp only [noLetShadowB] at h
    have hx := noLetShadowB_sound h
    exact hx
  | _, .binary _ _ _, h => by
    simp only [noLetShadowB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hl, hr⟩ := h
    exact ⟨fun v hv => hd v (mem_boundVarsOf hv), noLetShadowB_sound hl, noLetShadowB_sound hr⟩
  | _, .letValue _ _ _, h => by
    simp only [noLetShadowB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hd, hx, hb⟩ := h
    exact ⟨hp, fun v hv => hd v (mem_boundVarsOf hv), noLetShadowB_sound hx,
      noLetShadowB_sound hb⟩
  | _, .matchValue _ _, h => by
    simp only [noLetShadowB, Bool.and_eq_true] at h
    exact ⟨noLetShadowB_sound h.1, noLetShadowArmsB_sound h.2⟩
termination_by _ e _ => sizeOf e

theorem noLetShadowListB_sound :
    ∀ {scope : List String} {xs : List Expr}, noLetShadowListB scope xs = true →
      NoLetShadowList scope xs
  | _, [], _ => trivial
  | _, _ :: _, h => by
    simp only [noLetShadowListB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, hx, hxs⟩ := h
    exact ⟨fun v hv => hd v (mem_boundVarsOf hv), noLetShadowB_sound hx,
      noLetShadowListB_sound hxs⟩
termination_by _ xs _ => sizeOf xs

theorem noLetShadowArmsB_sound :
    ∀ {scope : List String} {arms : List (Pat × Expr)}, noLetShadowArmsB scope arms = true →
      NoLetShadowArms scope arms
  | _, [], _ => trivial
  | _, (_, _) :: _, h => by
    simp only [noLetShadowArmsB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hb, hrest⟩ := h
    exact ⟨hp, noLetShadowB_sound hb, noLetShadowArmsB_sound hrest⟩
termination_by _ arms _ => sizeOf arms

end

end NoShadow

/-! ## Fresh inline prefixes -/

section Prefix

/-- Whether a character list starts with `_i`. -/
def startsInlL : List Char → Bool
  | c1 :: c2 :: _ => c1 == '_' && c2 == 'i'
  | _ => false

/-- Whether a name starts with `_i`, as every `inlinePfx k ++ rest` does. -/
def startsInl (s : String) : Bool := startsInlL s.toList

theorem startsInlL_inl (l : List Char) : startsInlL ('_' :: 'i' :: l) = true := by
  simp [startsInlL]

theorem inlinePfx_append_toList (k : Nat) (rest : String) :
    (inlinePfx k ++ rest).toList = '_' :: 'i' :: ((Nat.repr k).toList ++ '_' :: rest.toList) := by
  have hpfx : inlinePfx k = "_i" ++ Nat.repr k ++ "_" := rfl
  rw [hpfx]
  simp [String.toList_append]

/-- A name that does not start with `_i` carries no inline prefix at all. -/
theorem noPrefixGe_of_startsInl {s : String} (h : startsInl s = false) (c : Nat) :
    NoPrefixGe c s := by
  intro k _ rest heq
  subst heq
  have h2 : startsInl (inlinePfx k ++ rest) = true :=
    (congrArg startsInlL (inlinePfx_append_toList k rest)).trans (startsInlL_inl _)
  exact absurd (h2.symm.trans h) (by decide)

end Prefix

/-! ## Helper signatures -/

section HelperSigs

/-- An optional signature, if present, equals `(ptys0, rty0)`. -/
def sigOkB : Option (List Lower.Ty × Lower.Ty) → List Lower.Ty → Lower.Ty → Bool
  | some (ptys, rty), ptys0, rty0 => decide (ptys = ptys0 ∧ rty = rty0)
  | none, _, _ => true

theorem sigOkB_sound {o : Option (List Lower.Ty × Lower.Ty)} {ptys0 : List Lower.Ty}
    {rty0 : Lower.Ty} (h : sigOkB o ptys0 rty0 = true) :
    ∀ ptys rty, o = some (ptys, rty) → ptys = ptys0 ∧ rty = rty0 := by
  intro ptys rty ho
  subst ho
  simp only [sigOkB, decide_eq_true_eq] at h
  exact h

/-- Boolean check of `HasU32HelperSigs`. -/
def u32SigsOkB (fns : List Fn) : Bool :=
  sigOkB (fnSigsOf fns (qualified "u32_of_field")) [.field] u32Ty &&
    (sigOkB (fnSigsOf fns (qualified "u32_shr")) [u32Ty, u32Ty] u32Ty &&
      (sigOkB (fnSigsOf fns (qualified "u32_shl")) [u32Ty, u32Ty] u32Ty &&
        sigOkB (fnSigsOf fns (qualified "u32_mul")) [u32Ty, u32Ty] u32Ty))

theorem u32SigsOkB_sound {fns : List Fn} (h : u32SigsOkB fns = true) : HasU32HelperSigs fns := by
  simp only [u32SigsOkB, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨sigOkB_sound h1, sigOkB_sound h2, sigOkB_sound h3, sigOkB_sound h4⟩

end HelperSigs

/-! ## The side condition -/

section SideCond

/-- Per-function part of the side condition. -/
def fnSideCondOk (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) (f : Fn) : Bool :=
  tcCheck sigs enums f.params f.body f.result &&
    (noLetShadowB (f.params.map Prod.fst) f.body &&
      (decide (∀ v ∈ f.params.map Prod.fst, startsInl v = false) &&
        (decide (∀ v ∈ varOccs f.body ++ boundVarsOf f.body, startsInl v = false) &&
          (literalsBounded f.body && noInlinableInBoundedCalls f.body))))

theorem fnSideCondOk_sound {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {f : Fn}
    (h : fnSideCondOk sigs enums f = true) :
    HasTy sigs enums f.params f.body f.result ∧
      NoLetShadow (f.params.map Prod.fst) f.body ∧
      ((∀ p ∈ f.params.map Prod.fst, NoPrefixGe 0 p) ∧ ExprNoPrefixGe 0 f.body) ∧
      literalsBounded f.body = true ∧ noInlinableInBoundedCalls f.body = true := by
  simp only [fnSideCondOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hty, hns, hps, hvs, hlb, hnib⟩ := h
  refine ⟨tcCheck_sound _ _ _ hty, noLetShadowB_sound hns,
    ⟨fun q hq => noPrefixGe_of_startsInl (hps q hq) 0, ?_, ?_⟩, hlb, hnib⟩
  · intro v hv
    exact noPrefixGe_of_startsInl (hvs v (List.mem_append_left _ (mem_varOccs hv))) 0
  · intro v hv
    exact noPrefixGe_of_startsInl (hvs v (List.mem_append_right _ (mem_boundVarsOf hv))) 0

/-- Decidable check of `ProgInlineFuseOk enums fns 0`, the side condition of
`inlineFuse_backward`. -/
def checkInlineFuseSideCond (enums : List Aiur.Generic.EnumDecl) (fns : List Fn) : Bool :=
  decide ((fns.map (·.name)).Nodup) &&
    (u32SigsOkB fns && fns.all (fnSideCondOk (fnSigsOf fns) enums))

/-- **Soundness of `checkInlineFuseSideCond`.** -/
theorem checkInlineFuseSideCond_sound {enums : List Aiur.Generic.EnumDecl} {fns : List Fn}
    (h : checkInlineFuseSideCond enums fns = true) : ProgInlineFuseOk enums fns 0 := by
  simp only [checkInlineFuseSideCond, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hnd, hsig, hall⟩ := h
  have hf : ∀ f ∈ fns, fnSideCondOk (fnSigsOf fns) enums f = true :=
    fun f hf => List.all_eq_true.mp hall f hf
  exact
    { nodup := hnd
      wellTyped := fun f hf' => (fnSideCondOk_sound (hf f hf')).1
      u32Sigs := u32SigsOkB_sound hsig
      noShadow := fun f hf' => (fnSideCondOk_sound (hf f hf')).2.1
      noPrefix := fun f hf' => (fnSideCondOk_sound (hf f hf')).2.2.1
      litBounded := fun f hf' => (fnSideCondOk_sound (hf f hf')).2.2.2.1
      noInlBounded := fun f hf' => (fnSideCondOk_sound (hf f hf')).2.2.2.2 }

end SideCond

/-! ## Backward simulation with the checked side condition -/

section Checked

variable {F : Type} [Field F] [DecidableEq F]

/-- `inlineFuse_backward` with the invariant `ProgInlineFuseOk enums fns 0` discharged by
the Boolean check `checkInlineFuseSideCond enums fns = true`. -/
theorem inlineFuse_backward_checked {wPruned wOrig : World F}
    {enums : List Aiur.Generic.EnumDecl} {roots : List String} {fns : List Fn}
    (hchk : checkInlineFuseSideCond enums fns = true)
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots (optimizeFns fns)))
    (hOnlyPruned : ∀ f ∈ optimizeFns fns, f ∉ pruneUnreachable roots (optimizeFns fns) →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wPruned.prepare m a = wOrig.prepare m a)
    (hLib : LibSelfContained wOrig) (hHelp : HelpersSelfContained wOrig fns)
    (spec0 : U32WorldSpec wOrig)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOf fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFn wPruned qnm args h r h') :
    EvalFn wOrig qnm args h r h' ∧ ValOk enums h' h'.length rty r :=
  inlineFuse_backward (checkInlineFuseSideCond_sound hchk) haux hPrunedHas hOnlyPruned
    hOrigHas hOrigProv hNonProg hLib hHelp spec0 hsig hargs ev

end Checked

/-! ## Examples -/

section Examples

/-- `f0(x : Field) -> Field = x + 1`. -/
def exampleIncr : Fn :=
  { name := "f0", params := [("x", .field)], result := .field,
    body := .binary .add (.var "x") (.literal 1) }

/-- `f1(x : Field) -> (Field, Field) = let y = x * x; (y, x)`. -/
def exampleLet : Fn :=
  { name := "f1", params := [("x", .field)], result := .tuple [.field, .field],
    body := .letValue (.bind "y") (.binary .mul (.var "x") (.var "x"))
      (.tuple [.var "y", .var "x"]) }

/-- `f2(a : Field) -> Field = f0(a)`. -/
def exampleCall : Fn :=
  { name := "f2", params := [("a", .field)], result := .field,
    body := .call "f0" (some []) [.var "a"] }

/-- `f3(a : [Field; 4]) -> [Field; 2] = let s = a[1..3]; s` (slice length inferred). -/
def exampleSlice : Fn :=
  { name := "f3", params := [("a", .array .field 4)], result := .array .field 2,
    body := .letValue (.bind "s") (.slice (.var "a") 1 (some 3)) (.var "s") }

/-- `f4(p : (Field, Field)) -> Field = match p { (u, w) => u + w }`. -/
def exampleMatch : Fn :=
  { name := "f4", params := [("p", .tuple [.field, .field])], result := .field,
    body := .matchValue (.var "p")
      [(.tuple [.bind "u", .bind "w"], .binary .add (.var "u") (.var "w"))] }

/-- Shadows its parameter: `g0(x : Field) -> Field = let x = 0; x`. -/
def exampleShadow : Fn :=
  { name := "g0", params := [("x", .field)], result := .field,
    body := .letValue (.bind "x") (.literal 0) (.var "x") }

/-- Uses a name carrying an inline prefix. -/
def examplePrefixed : Fn :=
  { name := "g1", params := [("_i0_x", .field)], result := .field, body := .var "_i0_x" }

/-- Ill-typed: a `Field` literal returned as `()`. -/
def exampleIllTyped : Fn :=
  { name := "g2", params := [], result := .tuple [], body := .literal 3 }

/-- A `u32_mul` helper with a non-standard signature. -/
def exampleBadHelper : Fn :=
  { name := "u32_mul", params := [("a", .field)], result := .field, body := .var "a" }

#guard checkInlineFuseSideCond [] [exampleIncr, exampleLet, exampleCall, exampleSlice, exampleMatch]
#guard !checkInlineFuseSideCond [] [exampleIncr, exampleIncr]
#guard !checkInlineFuseSideCond [] [exampleShadow]
#guard !checkInlineFuseSideCond [] [examplePrefixed]
#guard !checkInlineFuseSideCond [] [exampleIllTyped]
#guard !checkInlineFuseSideCond [] [exampleBadHelper]
#guard !checkInlineFuseSideCond [] [exampleCall]
#guard tcInfer (fnSigsOf []) [] [("a", .array .field 4)] (.slice (.var "a") 1 (some 3)) =
  some (.array .field 2)
#guard tcCheck (fnSigsOf []) [] [("a", .array .field 4)] (.slice (.var "a") 0 none) (.array .field 7)
#guard tcCheck (fnSigsOf []) [] [] (.array []) (.array .field 0)
#guard tcInfer (fnSigsOf []) [] [] (.array []) = none

end Examples

/--
info: 'IxCC.AiurBackend.InlineFuseProof.checkInlineFuseSideCond_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms checkInlineFuseSideCond_sound

/--
info: 'IxCC.AiurBackend.InlineFuseProof.inlineFuse_backward_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_backward_checked

end IxCC.AiurBackend.InlineFuseProof
