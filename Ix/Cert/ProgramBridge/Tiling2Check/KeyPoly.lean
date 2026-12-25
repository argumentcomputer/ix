import Ix.Cert.ProgramBridge.OuterTiling2Link
import Ix.Cert.ProgramBridge.Tiling2Check.PolyHom

set_option autoImplicit false

/-! # The polynomial of every node of a key graph

`keyPolys cap fuel W nodes` is one pass over the node vector of a key circuit, in the order of
`Cryptix.CertiFRI.Stark.Model.sweep`: node `i` gets the normal form (`PolyHom.lean`) of its value as a
polynomial in the row, built from the normal forms already computed for its operands. Sharing
costs nothing: a node is normalized once, however many nodes read it.

The pass works within a budget. Each node costs `nodeCost` size units (`psize`): the sizes of the
operands for a sum, their product for a product. A node that would cost more than `cap`, or more
than the fuel left of `fuel`, ends the pass: it and every later node get no polynomial, and no
further work is done. So the pass does at most `fuel` units of work and builds no intermediate
polynomial of more than `cap` units, whatever the graph (a product of sums, or a monomial squared
repeatedly, cannot make it run on).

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

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (sweep nodeVal varVal)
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

/-- The work of computing the polynomial of a node, in size units (`psize`): the sizes of the
operands for a sum, their product for a product, and one unit for the node itself. -/
def nodeCost (buf : Array (Option (Aiur.Tiling.Poly Fp))) : Node Goldilocks → ℕ
  | .add x y =>
    match buf.getD x none, buf.getD y none with
    | some p, some q => psize p + psize q + 1
    | _, _ => 1
  | .sub x y =>
    match buf.getD x none, buf.getD y none with
    | some p, some q => psize p + psize q + 1
    | _, _ => 1
  | .mul x y =>
    match buf.getD x none, buf.getD y none with
    | some p, some q => psize p * psize q + 1
    | _, _ => 1
  | .neg x =>
    match buf.getD x none with
    | some p => psize p + 1
    | none => 1
  | _ => 1

/-- One step of the pass with fuel. The state is the polynomials so far and the fuel left, `none`
once it has run out; from then on every node gets no polynomial and no work is done. -/
def polyStep (cap W : ℕ) (st : Array (Option (Aiur.Tiling.Poly Fp)) × Option ℕ)
    (n : Node Goldilocks) : Array (Option (Aiur.Tiling.Poly Fp)) × Option ℕ :=
  match st.2 with
  | none => (st.1.push none, none)
  | some f =>
    match payFuel cap (nodeCost st.1 n) f with
    | some f' => (st.1.push (nodePoly W st.1 n), some f')
    | none => (st.1.push none, none)

/-- The pass over a key graph with its final fuel: `none` if the budget ran out. -/
def keyPolysRun (cap fuel W : ℕ) (nodes : Array (Node Goldilocks)) :
    Array (Option (Aiur.Tiling.Poly Fp)) × Option ℕ :=
  nodes.foldl (polyStep cap W) (#[], some fuel)

/-- **The polynomials of all nodes of a key graph**, first to last, within a budget: no operation
over `cap` size units, at most `fuel` in all. -/
def keyPolys (cap fuel W : ℕ) (nodes : Array (Node Goldilocks)) :
    Array (Option (Aiur.Tiling.Poly Fp)) :=
  (keyPolysRun cap fuel W nodes).1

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

/-- A step of the pass with fuel pushes the polynomial of the node, or nothing. -/
theorem polyStep_fst (cap W : ℕ) (st : Array (Option (Aiur.Tiling.Poly Fp)) × Option ℕ)
    (n : Node Goldilocks) :
    (polyStep cap W st n).1 = st.1.push (nodePoly W st.1 n) ∨
      (polyStep cap W st n).1 = st.1.push none := by
  unfold polyStep
  split
  · exact Or.inr rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The invariant of the two passes run side by side, from any pair of buffers of one size, for
any pass on the polynomial side that pushes, for each node, the polynomial `nodePoly` gives or
nothing. -/
private theorem foldl_polys_sound {σ : Type} (φ : Fp →+* R) (W : ℕ) (v : RowValues R)
    (buf : σ → Array (Option (Aiur.Tiling.Poly Fp))) (g : σ → Node Goldilocks → σ)
    (hg : ∀ s n, buf (g s n) = (buf s).push (nodePoly W (buf s) n) ∨
      buf (g s n) = (buf s).push none)
    (l : List (Node Goldilocks)) :
    ∀ (s : σ) (vb : Array R), (buf s).size = vb.size →
      (∀ i p, (buf s).getD i none = some p → evalH φ (rowVar W v) p = vb.getD i 0) →
      ∀ i p, (buf (l.foldl g s)).getD i none = some p →
        evalH φ (rowVar W v) p =
          (l.foldl (fun b n =>
            b.push (nodeVal (fun x => φ (Goldilocks.toZMod x)) v b n)) vb).getD i 0 := by
  induction l with
  | nil =>
    intro s vb _ hinv
    exact hinv
  | cons n l ih =>
    intro s vb hsize hinv
    rw [List.foldl_cons, List.foldl_cons]
    refine ih _ _ ?_ ?_
    · rcases hg s n with h | h
      · rw [h, Array.size_push, Array.size_push, hsize]
      · rw [h, Array.size_push, Array.size_push, hsize]
    · intro i p hp
      rw [getD_push]
      by_cases hi : i = (buf s).size
      · subst hi
        simp only [hsize, ↓reduceIte]
        rcases hg s n with h | h
        · rw [h, getD_push] at hp
          simp only [↓reduceIte] at hp
          exact nodePoly_sound φ W v hinv hp
        · rw [h, getD_push] at hp
          simp only [↓reduceIte] at hp
          cases hp
      · have hi' : ¬ i = vb.size := fun h => hi (h.trans hsize.symm)
        simp only [hi', ↓reduceIte]
        refine hinv i p ?_
        rcases hg s n with h | h
        · rw [h, getD_push] at hp
          simp only [hi, ↓reduceIte] at hp
          exact hp
        · rw [h, getD_push] at hp
          simp only [hi, ↓reduceIte] at hp
          exact hp

/-- **A polynomial computed for a key node has the node's value**, for every commutative ring
`R`, every `φ : Fp →+* R` and every row. -/
theorem keyPolys_sound (φ : Fp →+* R) (cap fuel W : ℕ)
    (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks) (v : RowValues R) {z : ℕ}
    {p : Aiur.Tiling.Poly Fp}
    (h : (keyPolys cap fuel W kc.graph.nodes).getD z none = some p) :
    evalH φ (rowVar W v) p = keyNodeVal φ kc v z := by
  unfold keyPolys keyPolysRun at h
  rw [← Array.foldl_toList] at h
  unfold keyNodeVal sweep
  rw [← Array.foldl_toList]
  exact foldl_polys_sound φ W v Prod.fst (polyStep cap W) (polyStep_fst cap W)
    kc.graph.nodes.toList (#[], some fuel) #[] rfl (fun i p hp => by simp at hp) z p h

end Sound

end Ix.Cert.ProgramBridge.Tiling2Check
