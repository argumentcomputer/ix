module

import IxCK.Kernel.Verify.InferLeaves
public import IxCK.Kernel.Verify.Inductives.RecCheckRun
public import IxCK.Kernel.Model.Inductives.TargetRecRead
import IxCK.Kernel.Model.Inductives.TargetNodeRead
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Verify.Inductives.RecCheckScope
import IxCK.Kernel.Verify.Rules.Bridge

public section

/-!
# The `ih` slots of the residue's context

The residue of a target-checked rule is typed in a context whose last
`ihs.size` slots are the `ih` variables, at their `ih` types
`∀ a⃗ : A⃗, c x⃗ e⃗ (f a⃗)` (`targetIhTy`).  The model reads that context at
the rule's frame extended by the `ih` VALUES — the readings of the calls'
λs (`targetCallE`), at the callees' values — so each slot owes two facts:

* its type's reading is GRADED at every valuation of the frame, and
* the call's value LIES in it.

Both are the kernel's (`targetCallOk`, K1 + K3): the `ih` type was
inferred at the frame (`TargetCallRun.hihTy`: `InferClaim` grades its
reading), the call's λ was inferred one slot deeper, the callee a variable
of its stored type (`hcall`: the value lies in the inferred type), and the
two types were compared (`hcallEq`: `DefEqClaim` equates their readings).
No field classification and no syntactic computation of the λ's type.

`targetCall_ihSlot` states them at a frame whose context is a `WalkCtx`;
`walkCtx_consLifted` is the one-slot step of the residue context's entry
(`targetRuleBodyEq`'s `hW`).
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantVal CheckMode)

universe uv

variable {V : Type uv} [SetTheory V] {μ : CheckMode}

/-! ## The residue's context, slot by slot -/

/-- A leaf of a frame-listed term lies below the frame. -/
theorem leaf_lt_of_mem {B : Nat} {L : List (Expr md)} (hL : FvarList B L) {ty : (Expr md)}
    (hlT : ∀ l ∈ ty.fvarLeaves, Expr.fvar l.1 l.2 ∈ L) : ∀ l ∈ ty.fvarLeaves, l.1 < B := by
  intro l hl
  have h := hL.2.2 _ (hlT l hl)
  simp only [Expr.WScoped] at h
  exact h.1

/-- **One slot on top of `n` earlier ones**: a type whose leaves are the
frame's, read at the frame to a reading graded under the frame's context,
opens a slot at depth `B + n` whose domain is that reading lifted past the
`n` earlier slots, and a value of the frame-level reading fills it. -/
theorem walkCtx_consLifted {envT : (Env md)} {mT : EnvModel V envT} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (m k : Nat), (mT.acval n ψ).liftN m k = mT.acval n ψ)
    {B n : Nat} {Li L : List (Expr md)} (hL : FvarList B L) {Δi Δ : List AnnotTerm} {vs : List V}
    {ρ : Nat → V}
    (hW : WalkCtx V mT φ (B + n) (consList vs ρ) (Δi ++ Δ) (Li ++ L))
    (hn : Δi.length = n) (hvs : vs.length = n)
    {ty : (Expr md)} (hlT : ∀ l ∈ ty.fvarLeaves, Expr.fvar l.1 l.2 ∈ L)
    (hbT : ty.looseBVarsBounded 0 = true) (hcbT : ConstsBound envT ty)
    {T : AnnotTerm} (hT : denoteMeta mT.acval envT φ B ty = some T)
    (hGT : ∀ σ : Nat → V, Sat V Δ σ → WellDenotedV V σ T)
    {v : V} (hv : v ∈ˢ interp V ρ T) :
    WalkCtx V mT φ (B + n + 1) (cons v (consList vs ρ)) (T.liftN n 0 :: (Δi ++ Δ))
      (Expr.fvar (B + n) ty :: (Li ++ L)) := by
  have hta : denoteMeta mT.acval envT φ (B + n) ty = some (T.liftN n 0) := by
    have hd := denoteMeta_open_deepen (acval := mT.acval) (env := envT) (φ := φ) hacl n B
      ty 0 [] [] (leaf_lt_of_mem hL hlT) (LocList.nil B) (LocList.nil (B + n))
    simp only [Ix.Kernel.Expr.instantiateList_nil, Nat.add_zero] at hd
    rw [hd, hT]; rfl
  refine hW.cons hta hbT hcbT (fun l hl => List.mem_append_right _ (hlT l hl)) ?_ ?_
  · intro σ hσ
    rw [WellDenotedV_liftN, shiftE_zero]
    have h := Sat_drop hσ n
    rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append] at h
    exact hGT _ h
  · rw [← hvs, interp_liftN_consList]
    exact hv

/-- The `ih` slots' domains: entry `r`'s frame-level reading, lifted past
the `r` slots before it. -/
@[expose] def ihDomsLifted (Ts : List AnnotTerm) : List AnnotTerm :=
  (List.range Ts.length).map fun r => (Ts.getD r default).liftN r 0

/-- The `ih` variables: entry `r` at `B + r`. -/
@[expose] def ihFvarsAt (B : Nat) (tys : List (Expr md)) : List (Expr md) :=
  (List.range tys.length).map fun r => Expr.fvar (B + r) (tys.getD r default)

/-- **The residue's context at the rule's entry**: the frame's context
with every `ih` slot on top — each `ih` type read at the frame, graded
there, and filled by its value. -/
theorem walkCtx_ihs {envT : (Env md)} {mT : EnvModel V envT} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (m k : Nat), (mT.acval n ψ).liftN m k = mT.acval n ψ)
    {B : Nat} {L : List (Expr md)} (hL : FvarList B L) {Δ : List AnnotTerm} {ρ : Nat → V}
    (hW : WalkCtx V mT φ B ρ Δ L)
    (tys : List (Expr md)) (Ts : List AnnotTerm) (vals : List V)
    (hlen1 : tys.length = Ts.length) (hlen2 : vals.length = Ts.length)
    (hslot : ∀ r, r < Ts.length →
      (∀ l ∈ (tys.getD r default).fvarLeaves, Expr.fvar l.1 l.2 ∈ L) ∧
      (tys.getD r default).looseBVarsBounded 0 = true ∧
      ConstsBound envT (tys.getD r default) ∧
      denoteMeta mT.acval envT φ B (tys.getD r default) = some (Ts.getD r default) ∧
      (∀ σ : Nat → V, Sat V Δ σ → WellDenotedV V σ (Ts.getD r default)) ∧
      vals.getD r pt ∈ˢ interp V ρ (Ts.getD r default)) :
    WalkCtx V mT φ (B + Ts.length) (consList vals ρ) ((ihDomsLifted Ts).reverse ++ Δ)
      ((ihFvarsAt B tys).reverse ++ L) := by
  suffices key : ∀ n, n ≤ Ts.length →
      WalkCtx V mT φ (B + n) (consList (vals.take n) ρ)
        (((List.range n).map fun r => (Ts.getD r default).liftN r 0).reverse ++ Δ)
        (((List.range n).map fun r => Expr.fvar (B + r) (tys.getD r default)).reverse ++ L) by
    have h := key Ts.length (Nat.le_refl _)
    rwa [List.take_of_length_le (by omega), show (List.range Ts.length).map
      (fun r => Expr.fvar (B + r) (tys.getD r default)) = ihFvarsAt B tys by
        rw [ihFvarsAt, hlen1]] at h
  intro n
  induction n with
  | zero => intro _; simpa using hW
  | succ n ih =>
    intro hn
    have hW' := ih (by omega)
    obtain ⟨hlT, hbT, hcbT, hT, hGT, hv⟩ := hslot n (by omega)
    have hlenΔ : ((List.range n).map fun r => (Ts.getD r default).liftN r 0).reverse.length = n := by
      simp
    have hlenV : (vals.take n).length = n := by rw [List.length_take]; omega
    have h := walkCtx_consLifted hacl hL hW' hlenΔ hlenV hlT hbT hcbT hT hGT hv
    have hvals : vals.take (n + 1) = vals.take n ++ [vals.getD n pt] := by
      rw [List.take_add_one, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show n < vals.length by omega)]
      rfl
    rw [hvals, consList_append]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append] at h ⊢
    rw [show B + (n + 1) = B + n + 1 from by omega]
    exact h

/-! ## The residue's context at a target rule's entry -/

/-! ## The `ih` types' and the calls' scoping, from the run -/

/-- An opened sub-term's constants are the term's. -/
theorem constsBound_of_instantiate1 {env₀ : (Env md)} {v : (Expr md)} :
    ∀ (e : (Expr md)) (k : Nat), ConstsBound env₀ (e.instantiate1 v k) → ConstsBound env₀ e := by
  intro e
  induction e with
  | bvar i => intro _ _; simp
  | fvar i ty _ => intro k h; simpa [Expr.instantiate1] using h
  | sort u => intro _ _; simp
  | lit l => intro _ _; simp
  | const n us => intro k h; simpa [Expr.instantiate1] using h
  | app f a ihf iha =>
    intro k h; simp only [Expr.instantiate1, constsBound_app] at h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam ty b m iht ihb =>
    intro k h; simp only [Expr.instantiate1, constsBound_lam] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE ty b m iht ihb =>
    intro k h; simp only [Expr.instantiate1, constsBound_forallE] at h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE ty v' b _ iht ihv ihb =>
    intro k h; simp only [Expr.instantiate1, constsBound_letE] at h ⊢
    exact ⟨iht k h.1, ihv k h.2.1, ihb (k + 1) h.2.2⟩
  | proj s i x ih =>
    intro k h; simp only [Expr.instantiate1, constsBound_proj] at h ⊢
    exact ih k h

end Ix.Kernel.Model
