import Ix.Cert.ProgramBridge.OuterTiling2Link
import Ix.Cert.MultiStark.KeyGraphSem
import Ix.Cert.MultiStark.FormalKey

set_option autoImplicit false

/-! # Finding the key node of a circuit expression by replaying the key compiler

The key of a tiling2 hop is built by multi-stark's graph compiler from the expressions of the
circuit (`multi-stark/src/graph.rs`, ported as `Ix.Cert.MultiStark.KeyGraph.compileExpr`): the
node vector is hash-consed, constants are folded, the operands of sums and products are sorted
by position, `0 - b` is `neg b`, lookups are compiled before constraints. So a key graph is not
the exporter's graph node for node, and unfolding a shared node of it to a tree is exponential in
the worst case.

`resolve` runs that same compiler on one circuit expression, against a compiler state that
already holds every node of the key (`seed`). Where the key was produced by this compiler from
this expression, every interning step hits an existing node and the result is the position of
the node of the key that stands for the expression: time linear in the size of the expression,
no expansion of anything. The result is accepted only if it is a position of the key's own
vector.

Soundness does not depend on how the key was produced. It is `compileExpr_sound`
(`KeyGraphSem.lean`) from the one fact the compiler needs of its starting state: every operand of
a node precedes it (`topoB`, checked on the key), which makes each node's swept value the node's
operation on the swept values of its operands (`inv_of_topo`).

* `resolve_sound`: a resolved position sweeps to the expression's `tilingExprVal`.
* `den_keyNodesFp`: the sweep of the `Fp`-mapped node vector is `keyNodeVal`.
-/

namespace Ix.Cert.ProgramBridge.Tiling2Check

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.Stark.Model (sweep nodeVal)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.KeyGraph
open Ix.Cert.IxVMBridge (keyNodeVal)
open Aiur.MultiStarkSpec (AirExpr)
open Aiur.Scalar.Circuit (ArithExpr)

/-! ## A node vector in topological order satisfies the compiler invariant -/

section Topo

variable {G : Type} [CommRing G] {R : Type} [CommRing R] (embed : G →+* R) (v : RowValues R)

/-- The compiler invariant of a list of nodes each of whose operands precedes it. -/
theorem inv_of_list : ∀ l : List (Node G),
    (∀ i (h : i < l.length), ChildrenLt l[i] i) → Inv embed v l.toArray := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _
    exact inv_empty embed v
  | append_singleton l n ih =>
    intro h
    have hl : Inv embed v l.toArray := ih fun i hi => by
      have hi' : i < (l ++ [n]).length := by
        rw [List.length_append]
        exact Nat.lt_add_right _ hi
      have := h i hi'
      rwa [List.getElem_append_left hi] at this
    have hn : ChildrenLt n l.toArray.size := by
      have hlen : l.length < (l ++ [n]).length := by
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _
      have := h l.length hlen
      rw [List.getElem_concat_length rfl] at this
      exact this
    rw [← List.push_toArray]
    exact inv_push embed v hl hn

/-- **A node vector in topological order satisfies the compiler invariant.** -/
theorem inv_of_topo {nodes : Array (Node G)} (h : Topo nodes) : Inv embed v nodes := by
  have := inv_of_list embed v nodes.toList fun i hi => by
    have hi' : i < nodes.size := by simpa using hi
    have := h i hi'
    simpa using this
  simpa using this

end Topo

/-- Boolean form of `ChildrenLt`. -/
def childrenLtB : Node Fp → ℕ → Bool
  | .add x y, i | .sub x y, i | .mul x y, i => decide (x < i) && decide (y < i)
  | .neg x, i => decide (x < i)
  | _, _ => true

theorem childrenLt_of_B {n : Node Fp} {i : ℕ} (h : childrenLtB n i = true) : ChildrenLt n i := by
  cases n with
  | add x y => simpa [childrenLtB, ChildrenLt] using h
  | sub x y => simpa [childrenLtB, ChildrenLt] using h
  | mul x y => simpa [childrenLtB, ChildrenLt] using h
  | neg x => simpa [childrenLtB, ChildrenLt] using h
  | _ => exact True.intro

/-- Every operand of a node precedes it. -/
def topoB (nodes : Array (Node Fp)) : Bool :=
  (List.range nodes.size).all fun i => childrenLtB (nodes.getD i default) i

theorem topo_of_topoB {nodes : Array (Node Fp)} (h : topoB nodes = true) : Topo nodes := by
  intro i hi
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at this
  exact childrenLt_of_B this

/-! ## The replay -/

/-- A tiling expression as a lowered AIR expression of a circuit with `W` main columns. -/
def toAir (W : ℕ) : ArithExpr Fp → AirExpr Fp
  | .const c => .const c
  | .var x => if x < W then .main x else .preprocessed (x - W)
  | .add l r => .add (toAir W l) (toAir W r)
  | .sub l r => .sub (toAir W l) (toAir W r)
  | .mul l r => .mul (toAir W l) (toAir W r)

theorem evalA_toAir {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R) (W : ℕ)
    (e : ArithExpr Fp) : evalA φ v (toAir W e) = tilingExprVal φ W v e := by
  induction e with
  | const c => rfl
  | var x =>
    by_cases hx : x < W <;> simp only [toAir, tilingExprVal, hx, ↓reduceIte] <;> rfl
  | add l r hl hr =>
    show evalA φ v (toAir W l) + evalA φ v (toAir W r) = _
    rw [hl, hr]
    rfl
  | sub l r hl hr =>
    show evalA φ v (toAir W l) - evalA φ v (toAir W r) = _
    rw [hl, hr]
    rfl
  | mul l r hl hr =>
    show evalA φ v (toAir W l) * evalA φ v (toAir W r) = _
    rw [hl, hr]
    rfl

/-- The key's nodes with their constants read in `Fp`. -/
def keyNodesFp (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks) : Array (Node Fp) :=
  kc.graph.nodes.map (mapNode Ix.Cert.MultiStark.baseToFp)

/-- The sweep of the `Fp`-mapped node vector under `φ` is `keyNodeVal`. -/
theorem den_keyNodesFp {R : Type} [CommRing R] (φ : Fp →+* R)
    (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks) (v : RowValues R) (z : ℕ) :
    den φ v (keyNodesFp kc) z = keyNodeVal φ kc v z := by
  show (sweep (⇑φ) (kc.graph.nodes.map (mapNode Ix.Cert.MultiStark.baseToFp)) v).getD z 0 =
    (sweep (fun x => φ (Goldilocks.toZMod x)) kc.graph.nodes v).getD z 0
  rw [sweep_map_mapNode]
  rfl

/-- A compiler state holding exactly `nodes`, with an index from each node to its first
position. The index is only a cache: `Interner.intern` reads the vector back. -/
def seed (nodes : Array (Node Fp)) : Interner Fp where
  nodes := nodes
  degrees := #[]
  index := (nodes.foldl (fun (acc : Std.HashMap (Node Fp) ℕ × ℕ) n =>
    (acc.1.insertIfNew n acc.2, acc.2 + 1)) ({}, 0)).1

/-- **The position, in the state's node vector, of the node that stands for the expression `e`**:
the key compiler run on `e` from `s`, accepted when its result is a position of `s`. -/
def resolve (s : Interner Fp) (W FW : ℕ) (e : ArithExpr Fp) : Option ℕ :=
  match compileExpr W FW Context.base (toAir W e).ofOps s with
  | .ok (_, id) => if id < s.nodes.size then some id else none
  | .error _ => none

/-- **A resolved position sweeps to the expression's value.** -/
theorem resolve_sound {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)
    {s : Interner Fp} {W FW : ℕ} {e : ArithExpr Fp} {id : ℕ}
    (hinv : Inv φ v s.nodes) (h : resolve s W FW e = some id) :
    id < s.nodes.size ∧ den φ v s.nodes id = tilingExprVal φ W v e := by
  unfold resolve at h
  cases hc : compileExpr W FW Context.base (toAir W e).ofOps s with
  | error msg =>
    rw [hc] at h
    cases h
  | ok r =>
    obtain ⟨s', id'⟩ := r
    rw [hc] at h
    simp only at h
    split at h
    · rename_i hlt
      cases h
      have hS := compileExpr_sound φ v W FW Context.base _ s hinv hc
      refine ⟨hlt, ?_⟩
      rw [← den_prefix φ v hS.pre hlt, hS.val, evalA_ofOps, evalA_toAir]
    · cases h

end Ix.Cert.ProgramBridge.Tiling2Check
