import IxVM_A_Refinement.Decl.DeclInvM

/-! # Pure `TmExact` helpers (`TmExact.noLet`, `TmExact.of_depth_zero`) -/

namespace IxVM.Refinement.Decl

open Aiur (Heap SourceValue)
open IxVM_A (F)
open IxVM.Refinement.Core

theorem TmExact.noLet {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {E : KExpr} {p : SourceValue F}
    (hΓ : ∀ j, j < d → noLetExpr (Γ j) = true)
    (rep : TmExact κ d Γ h k E p) :
    noLetExpr E = true := by
  induction rep with
  | bvarLocal => rfl
  | @bvarFree k₀ _ i _ _ hk hd =>
    exact hΓ (fvIdx d k₀ (ZMod.val i)) (by unfold fvIdx; omega)
  | sort | const | litNat | litStr => rfl
  | app _ _ _ ihf iha => simp only [noLetExpr, ihf, iha]; rfl
  | lam _ _ _ _ iht ihb => simp only [noLetExpr, iht, ihb]; rfl
  | forallE _ _ _ _ iht ihb => simp only [noLetExpr, iht, ihb]; rfl
  | letE _ _ _ _ _ ihv ihb => exact noLetExpr_instShift ihv 0 ihb
  | proj _ _ _ ihe => exact ihe

theorem TmCExact.noLet {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr} {p : SourceValue F}
    (rep : TmCExact κ h E p) : noLetExpr E = true :=
  (rep 0 (fun _ => .sort .zero)).noLet (fun _ hlt => absurd hlt (Nat.not_lt_zero _))

theorem TmExact.of_depth_zero {κ : _root_.Address → KKey} {Γ Γ' : Nat → KExpr} {h : Heap F}
    {k : Nat} {E : KExpr} {p : SourceValue F} (rep : TmExact κ 0 Γ h k E p) :
    ∀ d, TmExact κ d Γ' h k E p := by
  induction rep with
  | bvarLocal cell hs hi => exact fun _ => .bvarLocal cell hs hi
  | bvarFree _ _ _ hd => exact nomatch hd
  | sort cell rl => exact fun _ => .sort cell rl
  | const cell ra rls => exact fun _ => .const cell ra rls
  | app cell _ _ ihf iha => exact fun d => .app cell (ihf d) (iha d)
  | lam cell _ _ rl iht ihb => exact fun d => .lam cell (iht d) (ihb d) rl
  | forallE cell _ _ rl iht ihb => exact fun d => .forallE cell (iht d) (ihb d) rl
  | letE cell _ _ _ iht ihv ihb => exact fun d => .letE cell (iht d) (ihv d) (ihb d)
  | litNat cell rl hnz => exact fun _ => .litNat cell rl hnz
  | litStr cell rb hs => exact fun _ => .litStr cell rb hs
  | proj cell ra _ ihe => exact fun d => .proj cell ra (ihe d)

end IxVM.Refinement.Decl
