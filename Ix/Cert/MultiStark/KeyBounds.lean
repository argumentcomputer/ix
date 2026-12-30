import Ix.Cert.MultiStark.KeyBoundsCore
import CryptixProofs.CertiFRI.Exec.Stark.PinnedLink
import CryptixProofs.CertiFRI.Exec.Stark.PcsSoundTensor
import CryptixProofs.CertiFRI.Exec.Stark.AdmissibleSound
import CryptixProofs.CertiFRI.Exec.Stark.Shard

/-! # Per-key bounds that replace per-proof runnable checks (`Ix.Cert.MultiStark.KeyBounds`)

Two of the runnable checks the bridge from the in-circuit verifier to CertiFRI's pinned verifier
takes (`docs/deployed-verifier-gaps.md`) depend on a proof only through numbers the key bounds:

* **The tensor cap** `Fri.tensorCapOk params shape` asks for at most `32` tensor challenges and a
  first domain of at most `2^32` points. For the pinned opening claims of a shard that passes
  CertiFRI's shape check, the widest matrix is at most the key's `maxWidthBound`, a shard has at
  most `9` opening points per circuit (main and fixed traces at three points, the lookup trace at
  two, the quotient at one), and the first domain is at most `maxLogDegree + logBlowup`
  (`tensorCapOk_of_keyOk`). So `tensorKeyOk`, a check on the system alone, implies the cap for
  every shard.
* **The claim length** of CertiFRI's claims bound is at most `max 3 (maxLookupLen k)`. The
  consumers fix the length of the one claim they accept; `claimLenOk k len` is the comparison of
  that length with the key.

`quotientDomainOk S h` is the quotient-domain conjunct of `Stark.shapeOk`
(`k + log₂ qd ≤ maxLogDegree`) for every circuit at every log trace height up to `h`: on a key
that passes it, every shard of at most `2^h` rows satisfies the conjunct.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.KeyBounds

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark

/-! ## The checks -/

theorem claimLenOk_spec {k : Cryptix.CertiFRI.P3.Wire.Key} {len : Nat} (h : claimLenOk k len = true) :
    len ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen k) :=
  of_decide_eq_true h

theorem quotientDomainOk_spec {F D : Type} {sys : System F D} {h : Nat}
    (hq : quotientDomainOk sys h = true) {ci k : Nat} (hci : ci < sys.circuits.size)
    (hk : k ≤ h) :
    k + Nat.log2 (sys.circuits.getD ci default).quotientDegree ≤ sys.maxLogDegree := by
  unfold quotientDomainOk at hq
  rw [Array.all_eq_true] at hq
  have := of_decide_eq_true (hq ci hci)
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci, Option.getD_some]
  omega

/-! ## Lists -/

theorem le_foldr_max {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem foldr_max_le {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## The pinned shape -/

section Pinned

variable {F D : Type}

/-- The widest matrix of the pinned shape is at most the system's width bound. -/
theorem maxWidth_starkShapePinned_le (sys : System F D) (d : Nat) {active : Array Bool}
    (hact : active.size ≤ sys.circuits.size) (logDegrees : Array Nat) :
    maxWidth (starkShapePinned sys d active logDegrees) ≤ Admissible.maxWidthBound sys d := by
  rw [Admissible.maxWidthBound_eq]
  refine (foldr_max_le fun w hw => ?_).trans (maxWidth_starkShape_le sys d hact logDegrees)
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hw
  obtain ⟨m', hm', -, hw'⟩ := exists_mem_starkShape_of_mem_pinned hm
  rw [← hw']
  exact le_foldr_max (List.mem_map_of_mem hm')

theorem maxOpeningsPerHeight_le_length (lb : Nat) (shape : ClaimShape) :
    maxOpeningsPerHeight lb shape ≤ (pointRefs lb shape).length := by
  unfold maxOpeningsPerHeight
  refine foldr_max_le fun len hlen => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hlen
  exact List.length_filter_le _ _

theorem sum_numPoints_traceShapes (act : List Nat) (logDegrees : Array Nat) (w : Nat → Nat)
    (np : Nat) :
    ((traceShapes act logDegrees w np).map (·.numPoints)).sum = act.length * np := by
  unfold traceShapes
  rw [List.map_map]
  have hconst : (act.zipIdx.map
      ((fun x : MatrixShape => x.numPoints) ∘ fun p => ⟨logDegrees.getD p.2 0, w p.1, np⟩)) =
      List.replicate act.length np := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  rw [hconst, List.sum_replicate, smul_eq_mul]

theorem sum_numPoints_fixedShapesPinned [Inhabited D] (sys : System F D) (act : List Nat)
    (logDegrees : Array Nat) :
    ((fixedShapesPinned sys act logDegrees).map (·.numPoints)).sum ≤ 3 * sys.circuits.size := by
  unfold fixedShapesPinned
  have hle : ∀ (l : List Nat),
      ((l.filterMap fun ci =>
        if (sys.preprocessedIndices.getD ci none).isNone then none
        else match act.idxOf? ci with
          | some pos => some (MatrixShape.mk (logDegrees.getD pos 0)
              (sys.circuits.getD ci default).preprocessedWidth 3)
          | none => some (MatrixShape.mk
              (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight)
              (sys.circuits.getD ci default).preprocessedWidth 1)).map (·.numPoints)).sum ≤
      3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons ci l ih =>
      rw [List.filterMap_cons]
      by_cases hn : (sys.preprocessedIndices.getD ci none).isNone
      · rw [ite_eq_left hn]
        dsimp only
        rw [List.length_cons]
        omega
      · rw [ite_eq_right hn]
        cases act.idxOf? ci <;>
          simp only [List.map_cons, List.sum_cons, List.length_cons] <;> omega
  have h := hle (List.range sys.circuits.size)
  rwa [List.length_range] at h

/-- A shard has at most nine opening points per circuit at any height of the pinned shape. -/
theorem maxOpeningsPerHeight_starkShapePinned_le [Inhabited D] (sys : System F D) (d lb : Nat)
    {active : Array Bool} (hact : active.size ≤ sys.circuits.size) (logDegrees : Array Nat) :
    maxOpeningsPerHeight lb (starkShapePinned sys d active logDegrees) ≤
      9 * sys.circuits.size := by
  refine (maxOpeningsPerHeight_le_length _ _).trans ?_
  rw [length_pointRefs_eq]
  have hact_le : (activeIndices active).length ≤ sys.circuits.size := by
    calc (activeIndices active).length ≤ (List.range active.size).length :=
          List.length_filter_le _ _
      _ = active.size := List.length_range
      _ ≤ sys.circuits.size := hact
  have hfix := sum_numPoints_fixedShapesPinned sys (activeIndices active) logDegrees
  rw [starkShapePinned, List.flatten_append, List.map_append, List.sum_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
    List.sum_append, sum_numPoints_traceShapes]
  cases sys.preprocessedCommit
  · simp only [List.flatten_nil, List.map_nil, List.sum_nil]; omega
  · simp only [List.flatten_singleton]; omega

end Pinned

/-! ## The tensor cap from the key -/

section Cap

variable {F EF D IP CP : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
  [Inhabited D]

/-- **The tensor cap of every shard from the system's tensor bound.** For a proof that passes
CertiFRI's shape check with any quotient-domain bound `qlog`, with claimed values at `z₀` of the
layout of its bitmap, under a system whose fixed traces are well formed and no taller than its
largest trace, the pinned opening claims pass `tensorCapOk` when the system passes
`tensorKeyOk`. -/
theorem tensorCapOk_of_keyOk {qlog : Circuit F → Nat} (sys : System F D)
    (proof : Proof F EF D IP CP)
    (hkey : tensorKeyOk sys (ExtensionOps.degree (F := F) (EF := EF)) = true)
    (h : shapeOkWith qlog sys proof = true) (hfixed : sys.FixedOk) (hheight : sys.HeightOk)
    (ζ z0 : EF)
    (pins : Array (Array EF)) (hpins : shardPinsOk sys proof.active pins = true) :
    tensorCapOk sys.fri (claimShape (openingClaimsPinned sys proof ζ z0 pins)) = true := by
  rw [claimShape_openingClaimsPinnedWith sys proof h hfixed ζ z0 pins hpins]
  have hact : proof.active.size ≤ sys.circuits.size :=
    Nat.le_of_eq (sizes_of_shapeOkWith h).1
  simp only [tensorKeyOk, Bool.and_eq_true, decide_eq_true_eq] at hkey
  obtain ⟨hcap, hdom⟩ := hkey
  simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · rw [logMaxHeight_starkShapePinned]
    exact (logMaxHeight_starkShape_leWith hheight h _).trans hdom
  · exact (Nat.add_le_add
      (tensorNumChallenges_mono (maxWidth_starkShapePinned_le sys _ hact proof.logDegrees))
      (tensorNumChallenges_mono
        (maxOpeningsPerHeight_starkShapePinned_le sys _ _ hact proof.logDegrees))).trans hcap

end Cap

end Ix.Cert.MultiStark.KeyBounds
