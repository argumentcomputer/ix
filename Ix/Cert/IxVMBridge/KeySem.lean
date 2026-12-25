import Ix.Cert.IxVMBridge.Defs

set_option autoImplicit false

/-! # The semantic link between a verifying key and a lowered Aiur system

A CertiFRI verifying key (`Cryptix.CertiFRI.Stark.System Goldilocks Digest`) describes each circuit by a
constraint graph: an array of nodes, the nodes that must vanish on every row (`zeros`), and the
lookups, each a multiplicity node and a list of argument nodes. The Aiur lowering
(`Aiur.MultiStarkSpec.lowerFullSystem`) describes each circuit by `AirExpr` constraints and
lookups. The key is not a syntactic image of the lowering: it is produced by a separate compiler
that shares and normalizes nodes. This file states, as two named hypotheses on static objects
(the key, the lowered system, the fixed traces), the semantic agreement the soundness argument
needs.

* `keyNodeVal`: the value of a node of a key circuit on a row, over a ring `R`, the constants of
  the graph read through `φ ∘ Goldilocks.toZMod`.
* `loweredExprVal`: the value of a lowered `AirExpr Fp` on the same row, its constants read
  through `φ`, a column read outside the row being zero.
* `KeyGraphSem`: circuit by circuit, wherever the zeros of the key vanish the lowered
  constraints vanish, and the lookups of the key evaluate to the lowered lookups up to order.
* `fixedRowFp`, `FixedTableSem`: every lowered fixed table with a non-empty fixed trace has a
  fixed trace in the key, and on every trace whose fixed columns are the rows of `T` its lookup
  tuples are encoded map claims of the source.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark
open Aiur Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (encode)
open Ix.Cert.MultiStark (Fp)

/-- The value of node `z` of the key circuit `kc` on the row `v` over the ring `R`, the constants
of the graph read through `φ ∘ Goldilocks.toZMod`; zero for a node outside the graph. -/
def keyNodeVal {R : Type} [CommRing R] (φ : Fp →+* R) (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks)
    (v : RowValues R) (z : ℕ) : R :=
  (Cryptix.CertiFRI.Stark.Model.sweep (fun x => φ (Goldilocks.toZMod x)) kc.graph.nodes v).getD z 0

/-- The value of the lowered expression `e` on the row `v` over the ring `R`: main column `j`,
its next-row value and fixed column `j` are entry `j` of `v.main`, `v.mainNext` and
`v.preprocessed` (zero beyond their sizes), the selectors are those of `v`, and the constants are
read through `φ`. -/
def loweredExprVal {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R) (e : AirExpr Fp) :
    R :=
  (e.map φ).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
    (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition

/-- **The key computes the lowered system.** The key has one circuit per lowered circuit, and for
every lowered circuit `c = lowered[ci]` with key circuit `kc = sys.circuits[ci]`, every
commutative ring `R`, every ring hom `φ : Fp →+* R` and every row `v : RowValues R`:

* if every zero of `kc` vanishes on `v`, then every constraint of `c` vanishes on `v`
  (`keyNodeVal`, `loweredExprVal`);
* the lookups of `kc`, each evaluated on `v` to a pair (multiplicity, arguments), are a
  permutation of the lookups of `c` evaluated on `v`.

Both clauses are identities of the two descriptions as functions of the row; they say nothing
about any trace of a proof. -/
def KeyGraphSem (sys : System Goldilocks Digest) (lowered : List (CompiledCircuit Fp)) : Prop :=
  sys.circuits.size = lowered.length ∧
  ∀ (ci : ℕ) (hci : ci < lowered.length) {R : Type} [CommRing R] (φ : Fp →+* R)
    (v : RowValues R),
    ((∀ z ∈ (sys.circuits.getD ci default).graph.zeros,
        keyNodeVal φ (sys.circuits.getD ci default) v z = 0) →
      ∀ e ∈ (lowered[ci]'hci).constraints, loweredExprVal φ v e = 0) ∧
    ((sys.circuits.getD ci default).graph.lookups.toList.map fun lk =>
        (keyNodeVal φ (sys.circuits.getD ci default) v lk.multiplicity,
          lk.args.toList.map (keyNodeVal φ (sys.circuits.getD ci default) v))).Perm
      ((lowered[ci]'hci).lookups.map fun l =>
        (loweredExprVal φ v l.multiplicity, l.args.map (loweredExprVal φ v)))

section KeyGraphSemApi

variable {sys : System Goldilocks Digest} {lowered : List (CompiledCircuit Fp)}

theorem KeyGraphSem.size_eq (h : KeyGraphSem sys lowered) :
    sys.circuits.size = lowered.length := by
  unfold KeyGraphSem at h
  exact h.1

theorem KeyGraphSem.constraints (h : KeyGraphSem sys lowered) (ci : ℕ)
    (hci : ci < lowered.length) {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)
    (hz : ∀ z ∈ (sys.circuits.getD ci default).graph.zeros,
      keyNodeVal φ (sys.circuits.getD ci default) v z = 0) :
    ∀ e ∈ (lowered[ci]'hci).constraints, loweredExprVal φ v e = 0 := by
  unfold KeyGraphSem at h
  exact (h.2 ci hci φ v).1 hz

theorem KeyGraphSem.lookups (h : KeyGraphSem sys lowered) (ci : ℕ)
    (hci : ci < lowered.length) {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R) :
    ((sys.circuits.getD ci default).graph.lookups.toList.map fun lk =>
        (keyNodeVal φ (sys.circuits.getD ci default) v lk.multiplicity,
          lk.args.toList.map (keyNodeVal φ (sys.circuits.getD ci default) v))).Perm
      ((lowered[ci]'hci).lookups.map fun l =>
        (loweredExprVal φ v l.multiplicity, l.args.map (loweredExprVal φ v))) := by
  unfold KeyGraphSem at h
  exact (h.2 ci hci φ v).2

/-- `loweredExprVal` with the main, next-main and fixed reads replaced by functions agreeing
with them. -/
theorem loweredExprVal_eq {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R)
    (e : AirExpr Fp) (m n p : ℕ → R) (hm : ∀ j, v.main.getD j 0 = m j)
    (hn : ∀ j, v.mainNext.getD j 0 = n j) (hp : ∀ j, v.preprocessed.getD j 0 = p j) :
    loweredExprVal φ v e =
      (e.map φ).eval m n p v.isFirstRow v.isLastRow v.isTransition := by
  have h1 : (fun j => v.main.getD j 0) = m := funext hm
  have h2 : (fun j => v.mainNext.getD j 0) = n := funext hn
  have h3 : (fun j => v.preprocessed.getD j 0) = p := funext hp
  unfold loweredExprVal
  rw [h1, h2, h3]

end KeyGraphSemApi

/-- Row `r` of the fixed trace of circuit `ci` in `T`, read in `Fp`: column `j` is entry `j` of
row `r` of `fixedRows T ci` below the fixed width of the key circuit, and zero beyond it. -/
def fixedRowFp (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) (ci r : ℕ) :
    ℕ → Fp :=
  fun j => if j < (sys.circuits.getD ci default).preprocessedWidth then
    Ix.Cert.MultiStark.baseToFp (((fixedRows T ci).getD r #[]).getD j 0) else 0

/-- **The fixed tables of the key are the lowered fixed tables of the source.** For the lowered
fixed tables `tbls`, laid out in the key after `nFn` function circuits, every table `i` with a
non-empty fixed shape has, at circuit index `ci = nFn + i` of the key:

* a fixed trace (`sys.preprocessedIndices[ci]` is set) of positive height
  `kc.preprocessedHeight`;
* for every trace `tr` of that height whose fixed row `r` is row `r` of `T` (`fixedRowFp`), on
  every row and for every lookup of table `i`, the evaluated arguments are the encoding of a map
  claim of `source`.

The statement is about `T`, the key and the lowering only: the main columns of `tr` are
arbitrary. -/
def FixedTableSem (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (source : Aiur.Circuit.System Fp) (callableId : String → Nat) (nFn : ℕ)
    (tbls : List (CircuitInput Fp)) : Prop :=
  ∀ (i : ℕ) (hi : i < tbls.length), 0 < (tbls[i]'hi).preprocessed.height →
    (sys.preprocessedIndices.getD (nFn + i) none).isSome ∧
    0 < (sys.circuits.getD (nFn + i) default).preprocessedHeight ∧
    ∀ tr : CircuitTrace Fp, tr.height = (sys.circuits.getD (nFn + i) default).preprocessedHeight →
      (∀ r < tr.height, tr.prepRow r = fixedRowFp sys T (nFn + i) r) →
      ∀ r < tr.height, ∀ l ∈ (tbls[i]'hi).lookups,
        l.args.map (tr.evalExpr r) ∈ source.mapClaims.map (encode callableId)

end Ix.Cert.IxVMBridge
