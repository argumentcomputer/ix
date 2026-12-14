import Ix.Cert.ProgramBridge.OuterTiling2Link
import Ix.Cert.ProgramBridge.Tiling2Check.PolyHom

set_option autoImplicit false

/-! # The polynomial of every node of a key graph

`keyPolys W nodes` is one pass over the node vector of a key circuit, in the order of
`CertiFri.Stark.Model.sweep`: node `i` gets the normal form (`PolyHom.lean`) of its value as a
polynomial in the row, built from the normal forms already computed for its operands. Sharing
costs nothing: a node is normalized once, however many nodes read it.

Both sides of the comparison use one variable space: main column `j` is variable `j`, fixed
column `j` is variable `W + j`, with `W` the main width (`rowVar`). The key's constants are
`Goldilocks` words, read in `Fp` by `Goldilocks.toZMod`; the circuit's are `Fp`.

A node outside the row-local fragment (a public value, a row selector, a next-row or lookup-trace
column, a main column at or beyond `W`), a node that reads such a node, and a node that refers
to itself or to a later node get no polynomial (`none`). The sweep is still defined on them; the
checker just claims nothing about them.

`keyPolys_sound`: a polynomial computed for node `z` evaluates, in every commutative ring and on
every row, to `keyNodeVal` of `z`. `tilingExprVal_eq_exprVal` is the same statement for the
circuit side.
-/

namespace Ix.Cert.ProgramBridge.Tiling2Check

open CertiFri CertiFri.P3 CertiFri.Stark
open CertiFri.Stark.Model (sweep nodeVal varVal)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge (keyNodeVal)
open Aiur.Scalar.Circuit (ArithExpr)

/-- The tiling variable of a key column: main column `j < W` is variable `j`, fixed column `j` is
variable `W + j`; no variable for a next-row column, a lookup-trace column or a main column at or
beyond `W`. -/
def colVar (W : ℕ) (c : ColRef) : Option ℕ :=
  match c.source, c.next with
  | .main, false => if c.index < W then some c.index else none
  | .preprocessed, false => some (W + c.index)
  | _, _ => none

/-- The polynomial of one key node from the polynomials of the nodes before it. -/
def nodePoly (W : ℕ) (buf : Array (Option (Aiur.Tiling.Poly Fp))) :
    Node Goldilocks → Option (Aiur.Tiling.Poly Fp)
  | .const c => some (pconst (Ix.Cert.MultiStark.baseToFp c))
  | .var col => (colVar W col).map pvar
  | .pub _ => none
  | .isFirstRow => none
  | .isLastRow => none
  | .isTransition => none
  | .add x y =>
    match buf.getD x none, buf.getD y none with
    | some p, some q => some (padd p q)
    | _, _ => none
  | .sub x y =>
    match buf.getD x none, buf.getD y none with
    | some p, some q => some (psub p q)
    | _, _ => none
  | .mul x y =>
    match buf.getD x none, buf.getD y none with
    | some p, some q => some (pmul p q)
    | _, _ => none
  | .neg x => (buf.getD x none).map pneg

/-- **The polynomials of all nodes of a key graph**, first to last. -/
def keyPolys (W : ℕ) (nodes : Array (Node Goldilocks)) : Array (Option (Aiur.Tiling.Poly Fp)) :=
  nodes.foldl (fun buf n => buf.push (nodePoly W buf n)) #[]

section Sound

variable {R : Type} [CommRing R]

/-- The value of tiling variable `x` on a key row: main column `x` below `W`, fixed column
`x - W` from `W` on (zero outside the row, as in `tilingExprVal`). -/
def rowVar (W : ℕ) (v : RowValues R) (x : ℕ) : R :=
  if x < W then v.main.getD x 0 else v.preprocessed.getD (x - W) 0

/-- `tilingExprVal` is the generic expression value on `rowVar`. -/
theorem tilingExprVal_eq_exprVal (φ : Fp →+* R) (W : ℕ) (v : RowValues R)
    (e : ArithExpr Fp) : tilingExprVal φ W v e = exprVal φ (rowVar W v) e := by
  induction e with
  | const c => rfl
  | var x => rfl
  | add l r hl hr => simp only [tilingExprVal, exprVal, hl, hr]
  | sub l r hl hr => simp only [tilingExprVal, exprVal, hl, hr]
  | mul l r hl hr => simp only [tilingExprVal, exprVal, hl, hr]

/-- **The normal form of a circuit expression has the expression's `tilingExprVal`.** -/
theorem evalH_exprPoly_tiling (φ : Fp →+* R) (W : ℕ) (v : RowValues R) (e : ArithExpr Fp) :
    evalH φ (rowVar W v) (exprPoly e) = tilingExprVal φ W v e := by
  rw [evalH_exprPoly, tilingExprVal_eq_exprVal]

theorem colVar_sound {W : ℕ} {c : ColRef} {x : ℕ} (v : RowValues R)
    (h : colVar W c = some x) : varVal v c = rowVar W v x := by
  obtain ⟨source, next, index⟩ := c
  cases source <;> cases next
  · simp only [colVar, Option.some.injEq] at h
    subst h
    show v.preprocessed.getD index 0 = rowVar W v (W + index)
    have hnl : ¬ (W + index < W) := by omega
    simp only [rowVar, hnl, ↓reduceIte, Nat.add_sub_cancel_left]
  · simp [colVar] at h
  · simp only [colVar] at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq] at h
      subst h
      show v.main.getD index 0 = rowVar W v index
      simp only [rowVar, hlt, ↓reduceIte]
    · cases h
  · simp [colVar] at h
  · simp [colVar] at h
  · simp [colVar] at h

/-- One step of the pass: the polynomial of a node has the node's value, given that of the
nodes before it. -/
theorem nodePoly_sound (φ : Fp →+* R) (W : ℕ) (v : RowValues R)
    {pb : Array (Option (Aiur.Tiling.Poly Fp))} {vb : Array R}
    (hinv : ∀ i p, pb.getD i none = some p → evalH φ (rowVar W v) p = vb.getD i 0)
    {n : Node Goldilocks} {p : Aiur.Tiling.Poly Fp} (h : nodePoly W pb n = some p) :
    evalH φ (rowVar W v) p = nodeVal (fun x => φ (Goldilocks.toZMod x)) v vb n := by
  cases n with
  | const c =>
    simp only [nodePoly, Option.some.injEq] at h
    subst h
    exact evalH_pconst φ _ _
  | var col =>
    simp only [nodePoly, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [evalH_pvar]
    exact (colVar_sound v hx).symm
  | pub i => simp [nodePoly] at h
  | isFirstRow => simp [nodePoly] at h
  | isLastRow => simp [nodePoly] at h
  | isTransition => simp [nodePoly] at h
  | add x y =>
    simp only [nodePoly] at h
    cases hx : pb.getD x none with
    | none => simp [hx] at h
    | some px =>
      cases hy : pb.getD y none with
      | none => simp [hx, hy] at h
      | some py =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        rw [evalH_padd, hinv x px hx, hinv y py hy]
        rfl
  | sub x y =>
    simp only [nodePoly] at h
    cases hx : pb.getD x none with
    | none => simp [hx] at h
    | some px =>
      cases hy : pb.getD y none with
      | none => simp [hx, hy] at h
      | some py =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        rw [evalH_psub, hinv x px hx, hinv y py hy]
        rfl
  | mul x y =>
    simp only [nodePoly] at h
    cases hx : pb.getD x none with
    | none => simp [hx] at h
    | some px =>
      cases hy : pb.getD y none with
      | none => simp [hx, hy] at h
      | some py =>
        simp only [hx, hy, Option.some.injEq] at h
        subst h
        rw [evalH_pmul, hinv x px hx, hinv y py hy]
        rfl
  | neg x =>
    simp only [nodePoly, Option.map_eq_some_iff] at h
    obtain ⟨px, hx, rfl⟩ := h
    rw [evalH_pneg, hinv x px hx]
    rfl

/-- A read of a buffer after a push. -/
private theorem getD_push {α : Type} (buf : Array α) (x d : α) (i : ℕ) :
    (buf.push x).getD i d = if i = buf.size then x else buf.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- The invariant of the two passes run side by side, from any pair of buffers of one size. -/
private theorem foldl_polys_sound (φ : Fp →+* R) (W : ℕ) (v : RowValues R)
    (l : List (Node Goldilocks)) :
    ∀ (pb : Array (Option (Aiur.Tiling.Poly Fp))) (vb : Array R), pb.size = vb.size →
      (∀ i p, pb.getD i none = some p → evalH φ (rowVar W v) p = vb.getD i 0) →
      ∀ i p, (l.foldl (fun buf n => buf.push (nodePoly W buf n)) pb).getD i none = some p →
        evalH φ (rowVar W v) p =
          (l.foldl (fun buf n =>
            buf.push (nodeVal (fun x => φ (Goldilocks.toZMod x)) v buf n)) vb).getD i 0 := by
  induction l with
  | nil =>
    intro pb vb _ hinv
    exact hinv
  | cons n l ih =>
    intro pb vb hsize hinv
    rw [List.foldl_cons, List.foldl_cons]
    refine ih _ _ ?_ ?_
    · rw [Array.size_push, Array.size_push, hsize]
    · intro i p hp
      rw [getD_push] at hp ⊢
      by_cases hi : i = pb.size
      · subst hi
        simp only [↓reduceIte] at hp
        simp only [hsize, ↓reduceIte]
        exact nodePoly_sound φ W v hinv hp
      · have hi' : ¬ i = vb.size := fun h => hi (h.trans hsize.symm)
        simp only [hi, ↓reduceIte] at hp
        simp only [hi', ↓reduceIte]
        exact hinv i p hp

/-- **A polynomial computed for a key node has the node's value**, for every commutative ring
`R`, every `φ : Fp →+* R` and every row. -/
theorem keyPolys_sound (φ : Fp →+* R) (W : ℕ) (kc : CertiFri.Stark.Circuit Goldilocks)
    (v : RowValues R) {z : ℕ} {p : Aiur.Tiling.Poly Fp}
    (h : (keyPolys W kc.graph.nodes).getD z none = some p) :
    evalH φ (rowVar W v) p = keyNodeVal φ kc v z := by
  unfold keyPolys at h
  rw [← Array.foldl_toList] at h
  unfold keyNodeVal sweep
  rw [← Array.foldl_toList]
  exact foldl_polys_sound φ W v kc.graph.nodes.toList #[] #[] rfl
    (fun i p hp => by simp at hp) z p h

end Sound

end Ix.Cert.ProgramBridge.Tiling2Check
