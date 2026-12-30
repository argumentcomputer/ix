import Ix.Cert.MultiStark.FormalKeySem

/-! # The key-graph semantics on the pinned system of a key

`KeyGraphRefinesLowering key lowered` stated on the system a key describes
(`Key.toPinnedSystem`), with the key's constants read through `Goldilocks.toZMod` followed by
a ring homomorphism `φ : Fp →+* R`: for every circuit, all graph roots vanishing implies all
lowered constraints vanish, and the graph's lookups evaluate to a permutation (here: exactly the
list) of the lowered lookups (`keyGraphSem_of_refines`).
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur.MultiStarkSpec
open Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The value of node `z` of a circuit's graph, constants read through `toZMod` then `φ`. -/
def keyNodeVal {R : Type} [CommRing R] (φ : Fp →+* R) (kc : Cryptix.CertiFRI.Stark.Circuit Goldilocks)
    (v : RowValues R) (z : ℕ) : R :=
  (sweep (fun x => φ (Goldilocks.toZMod x)) kc.graph.nodes v).getD z 0

/-- The value of a lowered expression under `φ`. -/
def loweredExprVal {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R) (e : AirExpr Fp) : R :=
  (e.map φ).eval (fun j => v.main.getD j 0) (fun j => v.mainNext.getD j 0)
    (fun j => v.preprocessed.getD j 0) v.isFirstRow v.isLastRow v.isTransition

/-- The circuits of a key's pinned system are the key's circuit records. -/
theorem toPinnedSystem_circuits {k : Key} {sys : System Goldilocks Digest}
    (h : k.toPinnedSystem = some sys) : sys.circuits = k.circuits.map KeyCircuit.toCircuit := by
  unfold Key.toPinnedSystem Key.buildSystem at h
  split at h
  · split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl
  · cases h

/-- **The key-graph semantics on the pinned system of a refining key.** -/
theorem keyGraphSem_of_refines {key : Key} {lowered : List (CompiledCircuit Fp)}
    {sys : System Goldilocks Digest} (href : KeyGraphRefinesLowering key lowered)
    (hsys : key.toPinnedSystem = some sys) :
    sys.circuits.size = lowered.length ∧
    ∀ (ci : ℕ) (hci : ci < lowered.length) {R : Type} [CommRing R] (φ : Fp →+* R) (v : RowValues R),
      ((∀ z ∈ (sys.circuits.getD ci default).graph.zeros,
          keyNodeVal φ (sys.circuits.getD ci default) v z = 0) →
        ∀ e ∈ (lowered[ci]'hci).constraints, loweredExprVal φ v e = 0) ∧
      ((sys.circuits.getD ci default).graph.lookups.toList.map fun lk =>
          (keyNodeVal φ (sys.circuits.getD ci default) v lk.multiplicity,
            lk.args.toList.map (keyNodeVal φ (sys.circuits.getD ci default) v))).Perm
        ((lowered[ci]'hci).lookups.map fun l =>
          (loweredExprVal φ v l.multiplicity, l.args.map (loweredExprVal φ v))) := by
  have hc := toPinnedSystem_circuits hsys
  have hlen : key.circuits.toList.length = lowered.length := href.length_eq
  refine ⟨by rw [hc, Array.size_map, ← Array.length_toList, hlen], ?_⟩
  intro ci hci R _ φ v
  have hciK : ci < key.circuits.size := by rw [← Array.length_toList, hlen]; exact hci
  have hR : CircuitRefines key.circuits[ci] lowered[ci] := by
    have := (List.forall₂_iff_get.mp href).2 ci (by rw [Array.length_toList]; exact hciK) hci
    simpa using this
  have hget : sys.circuits.getD ci default = key.circuits[ci].toCircuit := by
    rw [hc, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hciK]
    rfl
  have hι : ∀ x : Fp, (fun x => φ (Goldilocks.toZMod x)) (toFelt x) = φ x := fun x => by
    simp only [toZMod_toFelt]
  rw [hget]
  refine ⟨fun hz => (hR.zeros (fun x => φ (Goldilocks.toZMod x)) φ hι v).mp hz, ?_⟩
  have hl := hR.lookups (fun x => φ (Goldilocks.toZMod x)) φ hι v
  unfold keyNodeVal loweredExprVal
  exact (List.Perm.of_eq hl)

end Ix.Cert.MultiStark.FormalKey
