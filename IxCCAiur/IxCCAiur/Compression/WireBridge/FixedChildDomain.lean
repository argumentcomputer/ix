import IxCCAiur.Compression.WireBridge.StrictDerived
import Ix.Cert.MultiStark.BatchLogDeg23

/-! # Quotient-domain check for the fixed child verifier

The weak and shipped shape checks differ only in the quotient-domain
inequality for each active circuit. Check that inequality on the decoded
proof, or derive it from the decoded key and the proof's degree cap.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.BatchLogDeg23

/-- Only the extra quotient-domain inequality. Active circuit indices
are paired with positions in the compact array of trace heights. -/
def shardQuotientDomainOk (S : System Goldilocks Digest) (P : Wire.ShardProof) : Bool :=
  (activeIndices P.active).zipIdx.all fun (ci, pos) =>
    decide (P.logDegrees.getD pos 0 + quotientLog (S.circuits.getD ci default) ≤ S.maxLogDegree)

/-- Check exactly the proof bytes used by the weak runnable checks. -/
def batchQuotientDomainOk (k : Key) (pb : ByteArray) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S => a.batch.proofs.all (shardQuotientDomainOk S)
  | _, _ => false

private theorem shardCoreBQ_strong {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {a : PinnedBatch} {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (h : shardCoreBQ (fun _ => 0) k m S a i p P = true)
    (hq : shardQuotientDomainOk S P = true) :
    shardCoreBQ quotientLog k m S a i p P = true := by
  simp only [shardCoreBQ, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hweak⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  simp only [shapeOkWith, shardQuotientDomainOk, Bool.and_eq_true, List.all_eq_true] at hweak hq ⊢
  refine ⟨hweak.1, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨ht, -⟩, he⟩, hm⟩, hn⟩, ho⟩, hp⟩ := hweak.2 x hx
  exact ⟨⟨⟨⟨⟨⟨ht, hq x hx⟩, he⟩, hm⟩, hn⟩, ho⟩, hp⟩

/-- Upgrade the weak checks on these bytes by checking the missing domain
inequality. No verifier result or additional shape check is required. -/
theorem restDerivedBQ_strong_of_domain {kb pb : ByteArray} {k : Key}
    (hweak : restDerivedBQ (fun _ => 0) kb pb k = true)
    (hdom : batchQuotientDomainOk k pb = true) :
    restDerivedBQ quotientLog kb pb k = true := by
  unfold restDerivedBQ at hweak ⊢
  unfold batchQuotientDomainOk at hdom
  split at hweak
  · rename_i a S ha hS
    simp only [ha, hS, restDerivedAtBQ, Bool.and_eq_true, List.all_eq_true,
      Array.all_eq_true'] at hweak hdom ⊢
    refine ⟨hweak.1, fun i hi => ?_⟩
    have hcore := hweak.2 i hi
    split at hcore
    · rename_i p P hp hP
      exact shardCoreBQ_strong hcore (hdom P (Array.mem_of_getElem? hP))
    · contradiction
  · contradiction

private theorem quotientLog_le {kb : ByteArray} {k : Key} {S : System Goldilocks Digest}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S) (ci : Nat) :
    quotientLog (S.circuits.getD ci default) ≤ k.params.logBlowup := by
  have hchk := decodeKey_check hk
  unfold Key.check at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨-, hm⟩ := hchk
  rw [pinnedSystem_circuits hS, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases hc : k.circuits[ci]? with
  | none =>
    have hz : quotientLog (default : Circuit Goldilocks) = 0 := by with_unfolding_all decide
    simp only [Option.map_none, Option.getD_none, hz, Nat.zero_le]
  | some c =>
    change Nat.log2 c.quotientDegree ≤ k.params.logBlowup
    cases hv : k.circuits.mapM (KeyCircuit.validate k.params.logBlowup) with
    | none => rw [hv] at hm; cases hm
    | some us =>
      obtain ⟨u, hu⟩ := mem_of_mapM_some hv c (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hc))
      have hq := (validate_facts hu).2.2
      by_cases hz : c.quotientDegree = 0
      · simp [hz, Nat.log2]
      have hpos : 0 < 2 ^ k.params.logBlowup := Nat.pow_pos (by decide)
      exact Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr (by rw [Nat.pow_succ]; omega))

/-- The log-degree guard already supplies the extra inequality when
`cap + 2 * logBlowup ≤ 32`. Validation reserves at most one blowup for
quotient chunks, and the pinned system reserves one for the extension. -/
theorem batchQuotientDomainOk_of_logCap {kb pb : ByteArray} {k : Key} {cap : Nat}
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hcap : cap + 2 * k.params.logBlowup ≤ 32)
    (hdeg : batchLogDegLeB cap pb = true) : batchQuotientDomainOk k pb = true := by
  obtain ⟨_, _, S, hS, _⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨a, ha, _, _, hall⟩ := batchLogDegLeB_spec hdeg
  simp only [batchQuotientDomainOk, ha, hS, shardQuotientDomainOk, Array.all_eq_true',
    List.all_eq_true, decide_eq_true_eq]
  intro P hP x _
  have hlog := logDegreesLeB_getD_le ((logDegreesLeB_iff cap P.logDegrees).mpr (hall P hP)) x.2
  have hq := quotientLog_le hk hS x.1
  rw [pinnedSystem_maxLogDegree hS]
  omega

/-- The optional log-degree guard at 23 leaves space for both factors for every key
passing the existing security floor, which caps `logBlowup` at four. -/
theorem restDerivedBQ_strong_of_log23 {kb pb : ByteArray} {k : Key}
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hdeg : batchLogDegLeB 23 pb = true)
    (hweak : restDerivedBQ (fun _ => 0) kb pb k = true) :
    restDerivedBQ quotientLog kb pb k = true := by
  have hb := logBlowup_le_of_keyOk hkey
  exact restDerivedBQ_strong_of_domain hweak
    (batchQuotientDomainOk_of_logCap hk hkey (by omega) hdeg)

/-- info: 'WireBridge.restDerivedBQ_strong_of_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.restDerivedBQ_strong_of_domain

/-- info: 'WireBridge.batchQuotientDomainOk_of_logCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.batchQuotientDomainOk_of_logCap

/-- info: 'WireBridge.restDerivedBQ_strong_of_log23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.restDerivedBQ_strong_of_log23

end WireBridge
